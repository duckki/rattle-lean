-- Local: Discharge Rattle safety and dispatch resources for checked reference operations.
module

public import Rust.Logic.Typing.Function
public import Rust.Proofs.Compatibility.References.Arm
public import Rust.Proofs.Compatibility.Function
public import Rust.Proofs.Typing.References.Contracts

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rattle.Ownership Rattle.Checker
open Rattle.Typing (Setting activation hypotheses)
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility Rust.Proofs Rust.Transfers

variable {C : Type} {D : Declarations} {S : Setting (space C)}
  {src : Source} {f : Language.Function} {g : Graph Step} {s : Checker.State}
  {around : Around} {pc count : Nat} {P : Local → Value → Pred C} {args : RegisterTypes}
  {arms : Arms} {offsets : Nat → Locations → Prop}

theorem written_entry (src : Source) (f : Language.Function)
    : Storage.written (Borrow.Flow.entry src f) = parameters f := by
  funext j
  simp [Storage.written,Borrow.Flow.entry,atEntry,parameters]
  split <;> simp_all

variable {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)} {laws : HolderLaws Z}
  {goal : Ends → Models → Prop}

-- The user supplies no annotated graph in the type judgment. At each
-- visit, recover the source row and its route table from the borrow witness.
theorem source_row {j : Nat} {point : Point} {xs next}
    (matched : Matches src f g) (here : Arrives g (Borrow.Flow.entry src f) j point)
    (row : g j = some (xs,next))
    : src.accesses f j = some (xs.flatMap Step.source,next)
      ∧ src.routes j = some (routing xs 0)
      ∧ ∃ prior, Reaches (src.accesses f) j prior := by
  obtain ⟨live,start,closed⟩ := matched
  have reach : live j ∧ ∃ prior, Reaches (src.accesses f) j prior := by
    clear row
    induction here with
    | entry => exact ⟨start,[],.entry⟩
    | edge _ prior mem ih =>
        obtain ⟨current,priorEvents,visited⟩ := ih
        obtain ⟨_,_,eq,events,edges,_⟩ := closed _ current
        cases Option.some.inj (eq.symm.trans prior)
        exact ⟨edges _ mem,_,.edge visited events mem⟩
  obtain ⟨_,_,eq,events,_,_,_,routes,_⟩ := closed _ reach.1
  cases Option.some.inj (eq.symm.trans row)
  exact ⟨events,routes,reach.2⟩

private theorem start_views {l : Locals} {base : Local → Pointer}
    (arg : ReferenceParameters Z.typing.frame src f args)
    (value : ∀ i ∈ args.roots, l i = some (.ptr (base i)))
    : Views src (Borrow.Flow.initial src f) args.cap base initialLocations l := by
  apply Views.initial arg.referencesOnly
  intro i m bound ty
  have mem := arg.complete i bound (by simp [ty])
  exact ⟨value i mem,Option.some.inj (ty.symm.trans (arg.parameter i mem).2.2)⟩

theorem _root_.Rust.ReferenceParameters.single {F : Frame D} {i : Local} {cap : Bool}
    {fields : List (Nat × Concrete)} (param : i < f.parameters.length)
    (slot : local_type F i = some (.scalar .non_null))
    (root : src.reference i = some cap)
    (unique : ∀ j, j < f.parameters.length → (src.reference j).isSome → j = i)
    (plain : src.addressBindings = [])
    : ReferenceParameters F src f (.one i cap fields) := by
  refine ⟨rfl,by simp [RegisterTypes.one],?_,?_,plain⟩
  · simpa [RegisterTypes.one] using And.intro param (And.intro slot root)
  simpa [RegisterTypes.one] using unique

theorem _root_.Rust.ValidInputs.reference {i : Local} {cap : Bool} {fields} {B}
    (input : ReferenceInput Z s around f i B cap fields)
    : ValidInputs laws s around goal f (.reference i cap fields) := by
  refine .registers (P := fun _ => B) ⟨⟨input.frame,?_,?_,rfl,by simp [NestedCells,RegisterTypes.one]⟩,?_⟩
  · simpa [RegisterTypes.one] using input.holder
  · simpa [RegisterTypes.one] using input.own
  intro base w ty
  simpa [RegisterTypes.one,bundle,sep_emp] using input.result (.ptr (base i)) w ty

theorem _root_.Rust.SoundCalls.reference {i : Local} {cap : Bool} {fields}
    : SoundCalls Z (.reference i cap fields) :=
  ⟨fun _ _ _ h => False.elim h, (fun _ h => nomatch h), .empty rfl (fun _ => rfl)⟩

/-- A checked straight-line function needs no per-instruction ownership
    witnesses. The source graph also supplies the result's initialization. -/
theorem RegisterInput.safe {xs : List Borrow.Places.Event} {table}
    (input : RegisterInput Z s around f args P) (calls : SoundCalls Z (.registers args))
    (arg : ReferenceParameters Z.typing.frame src f args)
    (checked : Checks src f g) (row : src.accesses f 0 = some (xs,[]))
    (plain : src.routes 0 = some table)
    (ops
      : Operations Z.typing.frame f src args (fun _ _ _ => False) initialLocations
          (actions 0 xs table) f.body)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W hw _ ended _ l knows _
  obtain ⟨base,value,typed,beginRun⟩ :=
    prepare_registers input.frame arg.distinct
      (fun i h => ⟨(arg.parameter i h).1,(arg.parameter i h).2.1⟩) input.holder hw knows ended
  apply beginRun
  refine bind_triple (Q := post_of (activation (Stored.setting interpret D claims contracts) Z.typing) .in_function) ?_ (fun _ => Triple.ret (entails_refl _))
  obtain ⟨ys,next,get,valid⟩ := checked.valid_at .entry
  obtain ⟨actual,routes,_⟩ := source_row checked.1.1 .entry get
  cases Option.some.inj (actual.symm.trans row)
  cases Option.some.inj (routes.symm.trans plain)
  apply ops.run (m := claims) (s := (Borrow.Flow.entry src f).after ys) rfl input.own typed calls.1
  · refine ⟨_,_,valid,(actions_of_steps _ 0).symm,rfl,
      start_views arg value,?_⟩
    rw [written_entry]; exact at_entry input.frame hw knows
  · exact fun w ty view bank h => ⟨ty,input.result _ w ty view bank h⟩
  exact fun _ _ _ _ h => False.elim h

private theorem delayed {L : Logic (space C)} {claim : Claim} {A initial : Pred C}
    {t : Code Flow} {Q : Flow → Pred C}
    (openHolder : ∀ (t : Code Flow) Q, Triple L claim A t Q → Triple L claim initial t Q)
    (run : Triple L claim A t Q)
    : Triple L claim (someA fun fresh : Bool => if fresh then initial else A) t Q := by
  apply unpack
  intro fresh
  cases fresh
  · exact run
  exact openHolder _ _ run

-- Lift a rank on source labels to the actual program-counter register.
-- The partial alternative frames the input bytes around the empty ledger.
theorem progress_of_edges
    (body
      : Storage.dispatchBody f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip))
    (progress : DispatchProgress Z src f) (matched : Matches src f g) (count : Nat)
    : let S := Stored.setting interpret D claims contracts
      ∃ mode : Progress (activation S Z.typing).claim,
        ∀ (B : Pred C) j point xs next k q,
          Arrives g (Borrow.Flow.entry src f) j point
          → g j = some (xs,next)
          → Destination src.arm g count next (point.after xs) k q
          → ∀ l l',
              Selected pc l (src.arm j)
              → Selected pc l' (src.arm k)
              → Entails (B ∗ Z.typing.carried)
                  (mode.again S.logic l l' (B ∗ Z.typing.carried)) := by
  intro S
  rcases progress pc arms body with ⟨rank,decrease⟩ | ⟨partialClaim,rest,ledger⟩
  · let height := fun l : Locals => rank (((l pc).bind as_bits).getD 0)
    have smaller {j point xs next k q}
        (here : Arrives g (Borrow.Flow.entry src f) j point)
        (row : g j = some (xs,next))
        (dest : Destination src.arm g count next (point.after xs) k q)
        : rank (src.arm k) < rank (src.arm j) := by
      generalize eq : point.after xs = stop at dest
      induction dest generalizing j point xs with
      | direct mem _ =>
          obtain ⟨events,_,prior,visited⟩ := source_row matched here row
          exact decrease _ _ _ _ visited events _ mem
      | via mem _ get _ ih =>
          subst_vars
          obtain ⟨events,_,prior,visited⟩ := source_row matched here row
          exact Nat.lt_trans (ih (.edge here row mem) get rfl)
            (decrease _ _ _ _ visited events _ mem)
    refine ⟨.decreasing _ (measure height).wf,?_⟩
    rintro B j point xs next k q reach row mem l l' ⟨v,get,bits⟩ ⟨v',get',bits'⟩ view bank h
    refine ⟨?_,h⟩
    change height l' < height l
    simpa [height,get,get',bits,bits'] using smaller reach row mem
  · refine ⟨.partialClaim partialClaim,?_⟩
    intro B _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [ledger,show B ∗ (S.logic.obligations Z.typing.thread.id [] ∗ rest) =
      S.logic.obligations Z.typing.thread.id [] ∗ (B ∗ rest) by ac_rfl]
    exact empty_obligations _ _ _

/-- Derive the complete resource premise for a register dispatch. Ghost
    opening is delayed until the first arm. Later visits, even back edges
    to entry, carry the same product of cells without reopening the holder. -/
theorem RegisterInput.resources
    (input : RegisterInput Z s around f args P) (calls : SoundCalls Z (.registers args))
    (arg : ReferenceParameters Z.typing.frame src f args)
    (body : f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip))
    (first : 0 < count ∧ src.arm 0 = 0) (zero : offsets 0 initialLocations)
    (slot : local_type Z.typing.frame pc = some (.scalar (.int .u32)))
    (plain : src.reference pc = none)
    (ops
      : ∀ j prior xs next starts,
          src.arm j < count
          → Reaches (src.accesses f) j prior
          → src.accesses f j = some (xs,next)
          → offsets j starts
          → ∃ table,
              src.routes j = some table
              ∧ Arm Z.typing.frame f src args count pc offsets next
                  starts (actions 0 xs table) (blockAt (src.arm j) arms))
    (control : DispatchProgress Z src f) (checked : Checks src f g)
    : ResourcesFor laws s around goal src f count g := by
  have matched := checked.1.1
  obtain ⟨mode,progress⟩ := progress_of_edges (pc := pc) (arms := arms) (by rw [body]; rfl) control matched count
  intro W hw _ ended _ l knows
  obtain ⟨p,val,typed,openHolder⟩ :=
    prepare_registers input.frame arg.distinct
      (fun i h => ⟨(arg.parameter i h).1,(arg.parameter i h).2.1⟩) input.holder hw knows ended
  let initial := held (hypotheses Z.typing (Checker.context_of Z s around W []) ended)
  let A := bundle P p args.roots ∗ Z.typing.carried
  let own : OwnershipAt C := fun j point regs =>
    given ((∃ starts, offsets j starts ∧ Views src point.env args.cap p starts regs) ∧
      Transfers.Ready Z.typing.frame (Storage.written point) regs)
      (someA fun fresh : Bool => if fresh then initial else A)
  rw [body]
  refine .start mode own first slot ?_ ?_
  · intro view bank h
    refine ⟨⟨?_,?_⟩,true,h⟩
    · exact ⟨_,zero,(start_views arg val).overwrite plain⟩
    · rw [written_entry]
      exact scratch_ready slot (block_number (F := Z.typing.frame) (n := 0) (by decide)).2
        (at_entry input.frame hw knows)
  intro j point bound here xs next row valid regs chosen
  obtain ⟨events,routes,prior,visited⟩ := source_row matched here row
  apply with_fact
  rintro ⟨⟨starts,allowed,views⟩,ready⟩
  obtain ⟨_,table,typedRow⟩ := ops j prior _ _ starts bound visited events allowed
  cases Option.some.inj (routes.symm.trans table)
  apply delayed openHolder
  have resume : ∀ {targets stop},
      (∀ k ∈ targets, src.arm k < count →
        Destination src.arm g count next (point.after xs) k stop) →
      Continue Z.typing.frame src args.cap p (edgeTo src count pc offsets targets)
        stop A (fun r => Sum.elim (fun l' => mode.again (Stored.setting interpret D claims contracts).logic regs l'
          (resumeAt src.arm g count pc own next (point.after xs) l'))
          (post_of (activation (Stored.setting interpret D claims contracts) Z.typing) .in_function)
          (after_iteration r)) := by
    rintro targets stop path starts reg n regs' ⟨eq,k,mem,label,lt,offset⟩ selected kept ready'
    subst reg n
    have enter : Entails A
        (resumeAt src.arm g count pc own next (point.after xs) regs') :=
      fun _ _ h => ⟨k,_,⟨path k mem lt,selected⟩,⟨⟨_,offset,kept⟩,ready'⟩,false,h⟩
    exact (progress (bundle P p args.roots) j point xs next k _ here row (path k mem lt)
            regs regs' chosen selected).then' (again_mono mode enter)
  apply typedRow.run (m := claims) (s := point.after xs) rfl input.own typed calls.1
    ⟨_,_,valid,(actions_of_steps _ 0).symm,rfl,views,ready⟩
  · exact fun w ty v r h => ⟨ty,input.result _ w ty v r h⟩
  · exact resume (fun _ mem lt => .direct mem lt)
  rintro ys targets ⟨k,mem,hidden,raw,table,access,tableEq,rfl⟩ kept regs'
  have reached := Arrives.edge here row mem
  obtain ⟨steps,edges,get,valid'⟩ := checked.valid_at reached
  obtain ⟨actual,route,_⟩ := source_row matched reached get
  cases Option.some.inj (actual.symm.trans access)
  cases Option.some.inj (route.symm.trans tableEq)
  exact ⟨_,⟨_,_,valid',(actions_of_steps _ 0).symm,rfl,kept,regs'⟩,
    resume (fun _ direct lt => .via mem hidden get (.direct direct lt))⟩

end Rust.References
