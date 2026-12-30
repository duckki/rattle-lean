-- Local: Derive dispatch and storage resources for a typed frame of Rust stack homes.
module

public import Rust.Proofs.Compatibility.Storage.Control

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.References Rust.Transfers Rust.Proofs
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility
open Rattle.Checker Rattle.Ownership Rattle.Typing

variable {C : Type} {D : Declarations} {f : Language.Function} {src : Source}
  {interpret : C → Pred C} {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  {g : Graph Step} {count : Nat} {homes : Homes} {init : Local → Bool}
  {body : Body} {l : Locals} {slots : Slots C} {post : Flow → Pred C}

/-- A common special case keeps the same origins at every block boundary. -/
theorem Rows.fixed {initial : Sources} {F : Frame D} {args : RegisterTypes} {pc : Local}
    {arms : Arms}
    (check
      : ∀ j prior events next,
          src.arm j < count
          → Reaches (src.accesses f) j prior
          → src.accesses f j = some (events,next)
          → StackOps F args homes pc
              (fun via n out =>
                successor src f count next via n ∧ out = initial)
              f.parameters.length initial events (blockAt (src.arm j) arms))
    : Rows F args f src count homes pc arms initial := by
  refine ⟨fun _ t => t = initial,rfl,?_⟩
  rintro j prior events next bound visit row _ rfl
  exact check j prior events next bound visit row

private theorem StackProgram.setup {initial : Sources} {args : RegisterTypes}
    {base : Local → Pointer}
    (typed : StackProgram Z.typing.frame args f src count initial homes init body)
    (locals : Z.typing.frame.locals = local_types f)
    (calls : SoundCalls Z (.registers args)) (checked : Checks src f g)
    (control : DispatchProgress Z src f) (core : dispatchBody f.body = dispatchBody body)
    (ready : Transfers.Ready Z.typing.frame (parameters f) l)
    (refs
      : ∀ i c v,
          i < f.parameters.length
          → local_type Z.typing.frame i = some c
          → Storable D c
          → l i = some v
          → Stores D c (initial i) ∧ (initial i).Holds base v)
    (cells : Cells D args base slots Z.typing.carried)
    (inv : Installed D base homes slots l) (constant : LocalTo homes slots)
    (exit
      : ∀ t u v,
          HasType D Z.typing.frame.result v → Entails (slots t u) (post (.returning v)))
    : let S := Stored.setting interpret D claims contracts
      Setup S.logic Z.typing.frame (activation S Z.typing).claim src f g count body l
        (slots initial init) post := by
  intro S
  induction typed generalizing l slots post with
  | @stack homes init i a ty c body fresh keep bound dest typeOf layout empty _ ih =>
      refine .stack dest typeOf layout ?_
      intro p hp
      let more := extend D base slots i c p
      have start : more initial init = StorageFor C D c p ∗ allocation C .stack p
          (layout_for D c).size ∗ slots initial init := by simp [more,extend,contents,empty]
      dsimp only
      rw [← start]
      refine ih (slots := more) core ?_ ?_ ?_ (inv.stack (List.Subset.refl _) constant fresh keep hp) ?_ ?_
      · intro j t get param
        have lt : j < f.parameters.length := of_decide_eq_true param
        simpa [Denotation.update,eqb,show j ≠ a by omega] using ready j t get param
      · intro j c v lt ty store read
        have ne := Nat.ne_of_lt (Nat.lt_of_lt_of_le lt bound)
        exact refs j c v lt ty store (by simpa [Denotation.update,eqb,ne] using read)
      · intro t u
        obtain ⟨P,rest,own,eq⟩ := cells t u
        refine ⟨P,contents C D base (t i) c p (u i) ∗ allocation C .stack p
          (layout_for D c).size ∗ rest,own,?_⟩
        unfold more
        rw [extend,eq]
        ac_rfl
      · intro t t' u v same
        have tail := constant t t' u v (fun j b d h => same j b d (.tail _ h))
        simp only [more,extend,tail,(same i a c (.head _)).1,(same i a c (.head _)).2]
      intro t u v hv
      exact Assertions.frame release_contents
        (Assertions.frame (entails_refl _) (exit t u v hv))
  | @spill homes init i a ty c body member bound slot typeOf layout storable _ ih =>
      obtain ⟨_,addr,_,home⟩ := inv _ _ _ member
      obtain ⟨v,read,hv⟩ := ready _ _ slot (decide_eq_true bound)
      obtain ⟨store,same⟩ := refs i c v bound slot storable read
      exact Rust.Storage.spill (m := claims) rfl home addr typeOf layout store read hv same
        (ih core ready refs cells inv constant exit)
  | @dispatch homes init pc arms countPos zero reg keep same rows =>
      have loop : dispatchBody f.body = (toBlock pc 0 ⨾ .loop (Transfers.dispatch pc arms) ⨾ .skip) := core
      obtain ⟨mode,progress⟩ := progress_of_edges loop control checked.1.1 count
      obtain ⟨incoming,start,rows⟩ := rows
      let own : OwnershipAt C := fun j point regs =>
        someA fun t => given (incoming (src.arm j) t ∧ Installed D base homes slots regs)
          (slots t (written point))
      refine .start mode own ⟨countPos,zero⟩ reg ?_ ?_
      · rintro view bank h
        refine ⟨initial,⟨by rw [zero]; exact start,inv.preserve keep⟩,?_⟩
        rw [written_entry,
          ←
            constant initial initial init (parameters f)
              (fun i a c h => ⟨rfl,same i a c h⟩)]
        exact h
      intro j point bound here xs next row valid regs chosen
      obtain ⟨events,_,prior,visit⟩ := source_row checked.1.1 here row
      apply Rust.Proofs.unpack
      intro t
      apply Rust.Proofs.with_fact
      rintro ⟨entry,installed⟩
      have ops := rows j prior _ _ bound visit events t entry
      refine ops.run (L := S.logic) (m := claims) rfl cells ?_ reg keep installed
        (checked_reads locals valid) ?_ ?_
      · intro _ u
        exact invocations calls.1 calls.2.1 cells
      · have resume {k stop out} (ok : incoming (src.arm k) out) (dest : Destination src.arm g count next (point.after xs) k stop) :
            Jump D base homes slots pc
              (fun r => Sum.elim
                (fun regs' => mode.again S.logic regs regs'
                  (resumeAt src.arm g count pc own next (point.after xs) regs'))
                post (after_iteration r)) out (written stop) (src.arm k) := by
          intro regs' selected kept
          have enter : Entails (slots out (written stop))
              (resumeAt src.arm g count pc own next (point.after xs) regs') :=
            fun _ _ h => ⟨k,_,⟨dest,selected⟩,out,⟨ok,kept⟩,h⟩
          obtain ⟨B,parts⟩ := cells.carried (sources := out) (written stop)
          rw [parts] at enter ⊢
          exact (progress B _ _ _ _ _ _ here row dest _ _ chosen selected).then'
            (again_mono mode enter)
        rw [← written_after]
        constructor
        · rintro n out ⟨⟨k,mem,rfl,lt⟩,ok⟩
          exact resume ok (.direct mem lt)
        · rintro ys n out ⟨⟨mid,mem,hidden,targets,access,k,edge,rfl,lt⟩,ok⟩
          have reached := Arrives.edge here row mem
          obtain ⟨steps,edges,get,valid'⟩ := checked.valid_at reached
          obtain ⟨actual,_⟩ := source_row checked.1.1 reached get
          cases Option.some.inj (access.symm.trans actual)
          refine ⟨checked_reads locals valid',?_⟩
          rw [← written_after]
          exact resume ok (.via mem hidden get (.direct edge lt))
      · exact exit

theorem StackProgram.resources {laws : HolderLaws Z} {s : Checker.State} {around : Around}
    {goal : Ends → Models → Prop}
    (typed
      : StackProgram Z.typing.frame RegisterTypes.empty f src count
          (entrySources RegisterTypes.empty) [] (fun _ => false) f.body)
    (entry : Entry laws s around goal f)
    (checked : Checks src f g) (control : DispatchProgress Z src f)
    : ResourcesFor laws s around goal src f count g := by
  intro W hw hg ended _ l knows
  let initial := held (hypotheses Z.typing (Checker.context_of Z s around W []) ended)
  apply typed.setup
    (base := fun _ => ⟨0,.no_provenance⟩)
    (slots := fun _ _ => initial)
    entry.locals ⟨fun _ _ _ h => False.elim h, (fun _ h => nomatch h),.empty rfl (fun _ => rfl)⟩ checked control rfl
    (at_entry entry.toFrameMatches hw knows)
    (fun _ _ _ _ _ store _ => ⟨store,trivial⟩)
    (by
      intro _ u
      have h : ∃ rest, initial = rest ∗ Z.typing.carried := by
        simp only [initial,hypotheses,besides_variables,held]
        rw [sep_comm Z.typing.carried]
        simp only [← sep_assoc]
        exact ⟨_,rfl⟩
      obtain ⟨rest,eq⟩ := h
      exact ⟨
        fun _ _ => emp,
        rest,
        by simp [RegisterTypes.empty],
        by simp only [eq,RegisterTypes.empty,bundle,emp_sep]
      ⟩)
    (by simp [Installed])
    (fun _ _ _ _ _ => rfl)
  intro t u v hv view bank h
  exact ⟨hv,entry.post W hw hg ended v hv view bank h⟩

private theorem StackProgram.fromBundle {args : RegisterTypes} {initial : Sources}
    {P : Local → Value → Pred C} {base : Local → Pointer}
    (typed
      : StackProgram Z.typing.frame args f src count initial [] (fun _ => false) f.body)
    (locals : Z.typing.frame.locals = local_types f)
    (ready : Transfers.Ready Z.typing.frame (parameters f) l)
    (refs
      : ∀ i c v,
          i < f.parameters.length
          → local_type Z.typing.frame i = some c
          → Storable D c
          → l i = some v
          → Stores D c (initial i) ∧ (initial i).Holds base v)
    (own : ∀ i ∈ args.roots, Footprint D (P i) (args.cap i) (args.fields i))
    (result
      : ∀ w,
          HasType D Z.typing.frame.result w
          → Entails (bundle P base args.roots ∗ Z.typing.carried)
              ((activation (Stored.setting interpret D claims contracts) Z.typing).post
                w))
    (calls : SoundCalls Z (.registers args))
    (checked : Checks src f g) (control : DispatchProgress Z src f)
    : let S := Stored.setting interpret D claims contracts
      let X := activation S Z.typing
      Triple S.logic X.claim (bundle P base args.roots ∗ Z.typing.carried)
        (run_body (context_for Z.typing.frame) Z.typing.frame.locals f.body l)
        (post_of X .in_function) := by
  intro S X
  apply setup_safe (claims := claims) rfl rfl checked (count := count)
  refine typed.setup (base := base)
    (slots := fun _ _ => bundle P base args.roots ∗ Z.typing.carried) locals calls checked
    control rfl ready refs ?_ (by simp [Installed]) (fun _ _ _ _ _ => rfl) ?_
  · exact fun _ _ => ⟨P,emp,own,(emp_sep _).symm⟩
  intro _ _ v hv view bank h
  exact ⟨hv,result v hv view bank h⟩

/-- Extract the argument holders once. Calls can use the selected fields
    and must restore them before the caller releases its stack homes. -/
theorem StackProgram.safe {laws : HolderLaws Z} {s : Checker.State} {around : Around}
    {goal : Ends → Models → Prop} {args : RegisterTypes} {P : Local → Value → Pred C}
    (typed
      : StackProgram Z.typing.frame args f src count (entrySources args) []
          (fun _ => false) f.body)
    (params : HolderParameters Z.typing.frame src f args)
    (input : RegisterInput Z s around f args P)
    (calls : SoundCalls Z (.registers args))
    (checked : Checks src f g) (control : DispatchProgress Z src f)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W hw _ ended _ l knows _
  obtain ⟨base,values,_,start⟩ :=
    prepare_registers input.frame params.distinct
      (fun i h => ⟨(params.parameter i h).1,(params.parameter i h).2.1⟩) input.holder hw knows ended
  apply start
  let S := Stored.setting interpret D claims contracts
  let Q := post_of (activation S Z.typing) .in_function
  refine bind_triple (Q := Q) ?_ (fun _ => Triple.ret (entails_refl _))
  refine typed.fromBundle input.frame.locals (at_entry input.frame hw knows) ?_
    input.own (input.result base) calls checked control
  intro i c v _ ty store read
  unfold entrySources
  split
  · rename_i member
    exact ⟨Option.some.inj (ty.symm.trans (params.parameter i member).2.1),
      Option.some.inj (read.symm.trans (values i member))⟩
  · exact ⟨store,trivial⟩

/-- The same entry can have different footprints and origins depending
    on the actual arguments. Every case must type the same body against
    the same source graph. The holders are opened just once. -/
theorem structured_cases {laws : HolderLaws Z} {s : Checker.State}
    {around : Around} {goal : Ends → Models → Prop}
    {I : Type} [Nonempty I] {params : I → Parameters} {taken : List Local}
    {Q : Local → Value → Pred C} {P : I → (Local → Value) → Local → Value → Pred C}
    (typed : ∀ a, WellTyped Z.typing.frame src f (.structured (params a)))
    (input : ParameterFamily Z s around f taken params Q P)
    (calls : ∀ a, SoundCalls Z (.structured (params a)))
    (checked : Checks src f g) (control : DispatchProgress Z src f)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  have matchesAll (a : I) : (params a).Matches Z.typing.frame src f := by
    exact (typed a).entry
  obtain ⟨a⟩ := ‹Nonempty I›
  have distinct := (matchesAll a).distinct
  have bound := (matchesAll a).bound
  rw [input.fixed] at distinct bound
  apply safe_iff.mpr
  intro W hw _ ended _ l knows _
  obtain ⟨values,present,start⟩ := prepare_values input.frame distinct bound input.holder hw knows ended
  apply start
  let S := Stored.setting interpret D claims contracts
  let post := post_of (activation S Z.typing) .in_function
  refine bind_triple (Q := post) ?_ (fun _ => Triple.ret (entails_refl _))
  have split : Entails (supplied Q values taken ∗ Z.typing.carried)
      (someA fun j => someA fun base => someA fun R =>
        given ((params j).Opened Z.typing.frame values base (P j values) R Z.typing.carried)
          (((params j).inputFields C D base (bundle R base (params j).args.roots ∗ Z.typing.carried) ∗
            bundle R base (params j).args.roots) ∗ Z.typing.carried)) := by
    rintro view bank ⟨left,right,join,holders,carry⟩
    obtain ⟨j,base,R,facts,bundle⟩ := input.split values view left holders
    exact ⟨j,base,R,facts,left,right,join,bundle,carry⟩
  apply consequence split _ (fun _ => entails_refl _)
  apply Rust.Proofs.unpack
  intro j
  apply Rust.Proofs.unpack
  intro base
  apply Rust.Proofs.unpack
  intro R
  apply Rust.Proofs.with_fact
  intro opened
  have paramsOk := matchesAll j
  cases (typed j).program with
  | linear kind _ _ => cases kind
  | dispatcher kind program =>
      cases kind with
      | components entry =>
          have stable := opened.supplies
          have result := input.result j values base
          rw [opened.split,sep_assoc] at result
          rw [sep_assoc]
          refine Linear.Dispatcher.fromComponents program paramsOk entry
            (at_entry input.frame hw knows) ?_ opened.bounds stable.own stable.nested
            stable.views ?_ result (calls j)
            checked control
          · intro i mem
            have take : i ∈ taken := input.fixed j ▸ mem
            exact ⟨present i take,opened.origins i mem⟩
          · intro i mem r member
            have take : i ∈ taken := input.fixed j ▸ mem
            rw [present i take]
            exact stable.indexed i mem r member
  | stack _ program =>
      simp only [Inputs.args,Inputs.sources] at program
      have restore : Entails ((params j).inputFields C D base (bundle R base (params j).args.roots ∗ Z.typing.carried) ∗
            bundle R base (params j).args.roots)
          (bundle (P j values) base (params j).args.roots) := by
        rw [opened.split]
        apply Assertions.frame _ (entails_refl _)
        exact variantFields_weaken fun _ _ => ⟨id,fun _ _ _ => trivial⟩
      apply consequence (Assertions.frame restore (entails_refl _)) _ (fun _ => entails_refl _)
      refine program.fromBundle input.frame.locals (at_entry input.frame hw knows) ?_
        opened.own (input.result j values base) (calls j) checked control
      intro i c v _ ty store read
      by_cases mem : i ∈ (params j).taken
      · have take : i ∈ taken := input.fixed j ▸ mem
        have eq := Option.some.inj (read.symm.trans (present i take))
        subst v
        exact ⟨paramsOk.spill i mem c ty,opened.origins i mem⟩
      · rw [paramsOk.plain i mem]
        exact ⟨store,trivial⟩

/-- The prologue can spill a product of references from a single holder.
    The product split is applied at the actual parameter values. -/
theorem StackProgram.structured {laws : HolderLaws Z} {s : Checker.State}
    {around : Around} {goal : Ends → Models → Prop} {p : Parameters}
    {Q : Local → Value → Pred C} {P : (Local → Value) → Local → Value → Pred C}
    (typed
      : StackProgram Z.typing.frame p.args f src count p.sources [] (fun _ => false)
          f.body)
    (params : p.Matches Z.typing.frame src f) (input : ParameterInput Z s around f p Q P)
    (calls : SoundCalls Z (.structured p)) (checked : Checks src f g)
    (control : DispatchProgress Z src f)
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  exact structured_cases (fun _ => .stack params typed) input (fun _ => calls) checked control

end Rust.Storage
