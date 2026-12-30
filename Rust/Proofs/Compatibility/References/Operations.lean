-- Local: Derive Rattle triples for register-based reference operations from checked rows.
module

public import Rust.Proofs.Compatibility.References.Routes
public import Rust.Proofs.Compatibility.Control.Calls
public import Rust.Proofs.Typing.References.Operations

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Triples
open Rattle.Triples.State Rattle.Sep.Statements Rust.Proofs Rust.Transfers
open Rust.Borrow.Places Rust.Borrow.Flow Rust.Compatibility
open Rust.Storage (written)

variable {C : Type} {D : Declarations} {F : Frame D} {f : Language.Function}
  {src : Source} {args : RegisterTypes} {starts : Locations}
  {xs : List Action} {body : Body} {s : Point} {i j : Local} {path : Path}
  {l : Locals} {base : Local → Pointer} {cap : Local → Bool} {P : Local → Value → Pred C}

/-- Expose the stored pointer and its resources together, or reassemble
    the argument after replacing both. The frame remains separate. -/
theorem NestedReference.frame (inner : Value → Pred C) (slot : Pointer) (rest : Pred C)
    : NestedReference D inner (.ptr slot) ∗ rest
      = someA fun p => ReferenceCell C D slot p ∗ inner (.ptr p) ∗ rest := by
  simp only [NestedReference,← sep_assoc]
  apply assertion_eq
  · rintro _ _ ⟨a,b,j,⟨p,h⟩,r⟩
    exact ⟨p,a,b,j,h,r⟩
  · rintro _ _ ⟨p,a,b,j,h,r⟩
    exact ⟨a,b,j,⟨p,h⟩,r⟩

theorem TypedOperand.read {c : Concrete} {arg : Operand} {reads}
    (input : TypedOperand F f c arg reads)
    (pending : Pending F src f cap base s starts l (reads.map Sum.inl ++ xs))
    : ∃ v,
        Denotation.read (context_for F) l arg = some v
        ∧ HasType D c v
        ∧ Pending F src f cap base s starts l xs := by
  cases input with
  | constant value typed => exact ⟨_,value,typed,pending⟩
  | register bound ty => exact pending.register bound ty

theorem Arguments.read {cs operands reads}
    (inputs : Arguments F f cs operands reads)
    (pending : Pending F src f cap base s starts l (reads.map Sum.inl ++ xs))
    : ∃ vs,
        Language.traverse (Denotation.read (context_for F) l) operands = some vs
        ∧ ArgumentTypes D cs vs
        ∧ Pending F src f cap base s starts l xs := by
  induction inputs with
  | nil => exact ⟨[],rfl,.nil,pending⟩
  | cons input _ ih =>
      rw [List.map_append,List.append_assoc] at pending
      obtain ⟨v,read,hv,tail⟩ := input.read pending
      obtain ⟨vs,more,typed,done⟩ := ih tail
      exact ⟨
        v :: vs,
        by simp [Language.traverse,read,more,Language.bind],
        .cons hv typed,
        done
      ⟩

variable {L : Logic (space C)} {m : RunClaims} {claim : Claim} {carry : Pred C}
  {post : Flow → Pred C} {edge : Locations → Local → Nat → Prop}

/-- A dispatch edge transports the entire checked state, including all
    outstanding loans and the write history of the destination registers. -/
def Continue (F : Frame D) (src : Source) (cap : Local → Bool) (base : Local → Pointer)
    (edge : Locations → Local → Nat → Prop) (s : Point) (pre : Pred C)
    (post : Flow → Pred C) :=
  ∀ starts pc n l,
    edge starts pc n
    → Selected pc l n
    → Views src s.env cap base starts l
    → Transfers.Ready F (written s) l
    → Entails pre (post (.normally l))

theorem cell_member {off : Nat} {c : Concrete} (h : (off,c) ∈ args.cellsAt i)
    : i ∈ args.roots ∧ (off,c) ∈ args.fields i := by
  unfold RegisterTypes.cellsAt at h
  split at h
  · exact ⟨by assumption,h⟩
  contradiction

theorem bundle_erase {roots : List Local} (root : i ∈ roots)
    : bundle P base roots = P i (.ptr (base i)) ∗ bundle P base (roots.erase i) := by
  induction roots with
  | nil => contradiction
  | cons j roots ih =>
      by_cases eq : j = i
      · subst j; rw [List.erase_cons_head]; rfl
      rw [List.erase_cons_tail (by simpa using eq),bundle,bundle,
        ih ((List.mem_cons.mp root).resolve_left (Ne.symm eq))]
      ac_rfl

theorem bundle_part {off : Nat} {c : Concrete} {fields : List (Nat × Concrete)}
    {roots : List Local} {mutable : Bool} (own : Footprint D (P i) mutable fields)
    (root : i ∈ roots) (member : (off,c) ∈ fields)
    : ∃ rest,
        bundle P base roots
        = Referent C D c mutable (.ptr (offset_by (base i) off)) ∗ rest := by
  have split := bundle_erase (P := P) (base := base) root
  obtain ⟨rest,eq⟩ := own.part member (base i)
  exact ⟨rest ∗ bundle P base (roots.erase i),by rw [split,eq,sep_assoc]⟩

private theorem bundle_fits {off : Nat} {c : Concrete} {fields : List (Nat × Concrete)}
    {roots : List Local} {mutable : Bool} (own : Footprint D (P i) mutable fields)
    (root : i ∈ roots) (member : (off,c) ∈ fields)
    (typed : ∀ i ∈ roots, HasType D (.scalar .non_null) (.ptr (base i)))
    : Entails (bundle P base roots)
        (given (HasType D (.scalar .non_null) (.ptr (offset_by (base i) off))) emp) := by
  have eq := bundle_erase (P := P) (base := base) root
  rw [eq]
  exact discard.then' (own.fits _ _ member _ (typed i root))

/-- Frame the caller's other resources around one particular invocation. -/
theorem TransferAt.frame {A B : Pred C} {after : Value → Pred C} {rule callee vs result}
    (call : TransferAt D L claim rule A callee vs result after)
    : TransferAt D L claim rule (B ∗ A) callee vs result (fun w => B ∗ after w) := by
  obtain ⟨z,rest,can,pre,ledger,post⟩ := call
  refine ⟨z,B ∗ rest,can,?_,?_,?_⟩
  · apply (Assertions.frame (entails_refl _) pre).then'
    rw [← sep_assoc,sep_comm B,sep_assoc]
    exact entails_refl _
  · intro unmeasured
    apply (Assertions.frame (entails_refl _) (ledger unmeasured)).then'
    unfold free
    rw [← sep_assoc,sep_comm B,sep_assoc]
    apply Assertions.frame (entails_refl _)
    rintro v r ⟨b,a,j,hb,ha⟩ w grow s t together empty
    obtain ⟨x,ax,whole⟩ := (space C).assoc j together
    exact ⟨b,x,whole,B.mono grow ((space C).right_unit _) hb,ha w grow s x ax empty⟩
  · intro w
    rw [← sep_assoc,sep_comm _ B,sep_assoc]
    apply (Assertions.frame (entails_refl _) (post w)).then'
    rintro v r ⟨b,a,j,hb,fact,ha⟩
    exact ⟨fact,b,a,j,hb,ha⟩

theorem TransferAt.frame_report {A B bad : Pred C} {good : Value → Pred C}
    {payload callee vs result}
    (call : TransferAt D L claim (.report payload) A callee vs result (onReport good bad))
    : TransferAt D L claim (.report payload) (B ∗ A) callee vs result
        (onReport (fun w => B ∗ good w) (B ∗ bad)) := by
  obtain ⟨z,rest,can,pre,ledger,post⟩ := call.frame (B := B)
  refine ⟨z,rest,can,pre,ledger,?_⟩
  intro w view bank h
  obtain ⟨fact,own⟩ := post w view bank h
  refine ⟨fact,?_⟩
  obtain ⟨r,rfl,_⟩ := fact.2
  cases r <;> exact own

theorem CallAt.frame {A B : Pred C} {rule callee vs result}
    (call : CallAt D L claim rule A callee vs result)
    : CallAt D L claim rule (B ∗ A) callee vs result :=
  TransferAt.frame call

theorem CallContracts.frame {A B reserve : Pred C} (calls : CallContracts D L claim args A reserve)
    : CallContracts D L claim args (B ∗ A) reserve := by
  intro callee params result declared vs typed
  have eq : (fun w => (args.returns callee).resources C D w ∗ B ∗ A) =
      fun w => B ∗ (args.returns callee).resources C D w ∗ A := by
    funext w
    ac_rfl
  rw [eq]
  exact (calls callee params result declared vs typed).frame

theorem TransferAt.release {A : Pred C} {extra : Value → Pred C} {rule callee vs result}
    (call : TransferAt D L claim rule A callee vs result (fun v => extra v ∗ A)) :
    CallAt D L claim rule A callee vs result := by
  obtain ⟨z,rest,measure,pre,ledger,post⟩ := call
  refine ⟨z,rest,measure,pre,ledger,?_⟩
  intro v view bank h
  obtain ⟨ok,more⟩ := post v view bank h
  change (extra v ∗ A).holds view bank at more
  rw [sep_comm] at more
  exact ⟨ok,discard view bank more⟩

/-- Backing a call with concrete resources preserves its value contract. -/
theorem ResultRule.of_backed {rule : ResultRule} {reserve : Pred C} {c vs v}
    (result : (rule.backed D reserve).Holds D c vs v) : rule.Holds D c vs v := by
  cases rule <;> try exact result
  case indexed => trivial
  case guarded =>
    intro matchesTags
    obtain ⟨p,eq,_⟩ := result matchesTags
    exact ⟨p,eq⟩
  case readable =>
    obtain ⟨p,_,eq,_⟩ := result
    exact ⟨p,eq⟩
  case views =>
    intro path t cap mem w hit
    obtain ⟨p,_,eq,_⟩ := result path t cap mem w hit
    exact ⟨p,eq⟩
  case indirect =>
    intro w hit
    obtain ⟨p,_,eq,_⟩ := result w hit
    exact ⟨p,eq⟩
  case graph =>
    intro w hit
    obtain ⟨_,closed,reachable,_⟩ := result w hit
    obtain ⟨_,_,p,_,_,eq,_⟩ := closed _ _ reachable
    exact ⟨p,eq⟩
  case pointer =>
    intro w hit
    obtain ⟨p,_,eq,_⟩ := (result w hit).1
    exact ⟨p,eq⟩
  case slots | alternatives =>
    intro w hit
    obtain ⟨p,eq,_⟩ := result w hit
    exact ⟨p,eq⟩

/-- Code that only uses the ordinary return rule may forget the
    additional read permission. -/
theorem CallAt.forget {A reserve : Pred C} {rule callee vs result}
    (call : CallAt D L claim (ResultRule.backed D reserve rule) A callee vs result) :
    CallAt D L claim rule A callee vs result := by
  obtain ⟨z,rest,measure,pre,ledger,post⟩ := call
  refine ⟨z,rest,measure,pre,ledger,?_⟩
  intro v view bank h
  obtain ⟨⟨ty,held⟩,kept⟩ := post v view bank h
  exact ⟨⟨ty,ResultRule.of_backed held⟩,kept⟩

theorem invoke_transfer {after : Value → Pred C} {callee name res operands vs dst tail}
    (call : TransferAt D L claim (args.returns callee) carry callee vs res after)
    (early : if_late name = none) (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (read : Language.traverse (Denotation.read (context_for F) l) operands = some vs)
    (dest : local_type F dst = some res)
    (done
      : ∀ v,
          HasType D res v
          → (args.returns callee).Holds D res vs v
          → Triple L claim (after v)
              (run_body (context_for F) F.locals tail (Denotation.update l dst v)) post)
    : Triple L claim carry
        (run_body (context_for F) F.locals (.call dst name operands ⨾ tail) l) post := by
  obtain ⟨z,rest,can,pre,ledger,returned⟩ := call
  rw [run_body]
  have early' : late_method (.call dst name operands) = none := early
  simp only [early',is_some,reserving]
  let Q := fun r => someA fun v => given (HasType D res v ∧ (args.returns callee).Holds D res vs v
      ∧ r = Flow.normally (Denotation.update l dst v)) (after v)
  apply bind_triple (call_statement (T := Q) depth resolve read dest z can pre ledger ?_)
  · intro flow
    apply Rust.Proofs.unpack
    intro v
    apply with_fact
    rintro ⟨hv,rule,rfl⟩
    exact done v hv rule
  · intro v view bank h
    obtain ⟨⟨hv,rule⟩,kept⟩ := returned v view bank h
    exact ⟨hv,v,⟨hv,rule,rfl⟩,kept⟩

theorem invoke_at {callee name res operands vs dst tail}
    (call : CallAt D L claim (args.returns callee) carry callee vs res)
    (early : if_late name = none) (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (read : Language.traverse (Denotation.read (context_for F) l) operands = some vs)
    (dest : local_type F dst = some res)
    (done
      : ∀ v,
          HasType D res v
          → (args.returns callee).Holds D res vs v
          → Triple L claim carry
              (run_body (context_for F) F.locals tail (Denotation.update l dst v)) post)
    : Triple L claim carry
        (run_body (context_for F) F.locals (.call dst name operands ⨾ tail) l) post :=
  invoke_transfer (args := args) (after := fun _ => carry)
    call early depth resolve read dest done

theorem invoke_declared {reserve : Pred C} {callee name params res operands vs dst tail}
    (calls : CallContracts D L claim args carry reserve)
    (early : if_late name = none) (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (declared : args.calls callee params res)
    (read : Language.traverse (Denotation.read (context_for F) l) operands = some vs)
    (typed : ArgumentTypes D params vs) (dest : local_type F dst = some res)
    (done
      : ∀ v,
          HasType D res v
          → (args.returns callee).Holds D res vs v
          → Triple L claim carry
              (run_body (context_for F) F.locals tail (Denotation.update l dst v)) post)
    : Triple L claim carry
        (run_body (context_for F) F.locals (.call dst name operands ⨾ tail) l) post := by
  exact invoke_at (args := args) (calls _ _ _ declared _ typed).release.forget early depth resolve read dest done

/-- Check ownership once at entry. Every access gets its address from a live
    origin and its separation frame from the product, including repeated
    visits to the same field through different reborrows. -/
theorem Operations.run (ops : Operations F f src args edge starts xs body)
    (machine : L.machine_state = machine_state C m)
    (own : ∀ i ∈ args.roots, Footprint D (P i) (args.cap i) (args.fields i))
    (typed : ∀ i ∈ args.roots, HasType D (.scalar .non_null) (.ptr (base i)))
    (calls : CallContracts D L claim args carry)
    (pending : Pending F src f args.cap base s starts l xs)
    (result
      : ∀ w,
          HasType D F.result w
          → Entails (bundle P base args.roots ∗ carry) (post (.returning w)))
    (jump : Continue F src args.cap base edge s (bundle P base args.roots ∗ carry) post)
    : Triple L claim (bundle P base args.roots ∗ carry)
        (run_body (context_for F) F.locals body l) post := by
  induction ops generalizing l with
  | @borrow i j k path mode place c off starts xs tail proj _ member child dest _ ih =>
      obtain ⟨ptr,next⟩ := pending.borrow (off := off) child
      obtain ⟨root,field⟩ := cell_member member
      apply with_owned_fact (bundle_fits (own _ root) root field typed)
      intro fits
      have run := borrow_statement (proj.relative ptr) fits dest
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return run,and_then]
      exact ih (next dest fits)
  | activate separate tail ih => exact ih (pending.activate separate tail)
  | @compute j c rv operands params reads starts xs tail shape inputs total dest plain _ ih =>
      obtain ⟨vs,read,typed,write⟩ := inputs.read pending
      obtain ⟨v,hv,value⟩ := total l vs read typed
      have early : late_method (.assign j rv) = none := by
        cases rv <;> first | rfl | contradiction
      have assign := assign_value dest hv value (run_pure shape v)
      rw [run_body]
      simp only [early,is_some,reserving,bind_return assign,and_then]
      exact ih (write.assign plain dest hv)
  | @call dst name callee params res operands reads starts xs tail early depth resolve declared inputs dest plain _ ih
    =>
      obtain ⟨vs,read,typed,write⟩ := inputs.read pending
      exact invoke_declared calls.frame early (depth l) (resolve l) declared read typed dest
        (fun _ hv _ => ih (write.assign plain dest hv))
  | @routedCall dst name callee params res operands inputs links req starts next xs tail early depth resolve declared signature dest binds _ ih
    =>
      obtain ⟨vs,read,typed,write⟩ := pending.route signature dest binds
      exact invoke_declared calls.frame early (depth l) (resolve l) declared read typed dest
        (fun v hv rule => ih (write v hv rule))
  | diverge early depth resolve declared inputs dest never _ =>
      obtain ⟨vs,read,typed⟩ := pending.routeReads inputs
      apply invoke_declared calls.frame early (depth l) (resolve l) declared read typed dest
      intro _ _ returns
      rw [never] at returns
      exact False.elim returns
  | @forward i j m move starts xs tail bound ty dest input child _ ih =>
      obtain ⟨vs,read,typed,write⟩ := pending.route
        (.cons (.register (move := move) bound ty) .nil) dest
        (.alias (n := 0) rfl input child)
      cases typed with
      | @cons _ v _ _ hv rest =>
          cases rest
          have get : l i = some v := by
            cases h : l i <;> simp [Language.traverse,Denotation.read,h,Language.bind] at read
            exact congrArg some read
          have assign := assign_value (l := l) (rv := .operand (.copy i)) dest hv
            (by simp [evaluate,Denotation.read,get]) (fun _ => rfl)
          rw [run_body]
          simp only [late_method,is_some,reserving,bind_return assign,and_then]
          exact ih (write v hv rfl)
  | branch test _ _ yes no =>
      obtain ⟨v,read,typed,rest⟩ := test.read pending
      obtain ⟨bit,rfl⟩ : ∃ bit, v = .bool bit := by
        obtain ⟨_,_,enc⟩ := typed
        cases v <;> first | exact ⟨_,rfl⟩ | contradiction
      apply trailing_skip rfl
      simp only [run_statement,read,Language.bind,as_bool]
      rw [bind_return (a := bit) rfl]
      cases bit
      · exact no rest
      · exact yes rest
  | @load i j t path place c off starts xs tail proj _ member layout tmp dest plain out _ ih
    =>
      obtain ⟨ptr,write⟩ := pending.load
      obtain ⟨root,field⟩ := cell_member member
      obtain ⟨rest,split⟩ := bundle_part (base := base) (own _ root) root field
      rw [run_body,split,sep_assoc]
      apply bind_when (Read.load_statement machine (proj.relative ptr) layout tmp)
      rintro _ ⟨v,hv,rfl⟩
      let l' := Denotation.update l t v
      have copy := assign_value (l := l') (rv := .operand (.copy t)) dest hv
        (by simp [evaluate,Denotation.read,l',Denotation.update,eqb]) (fun _ => rfl)
      change Triple _ _ _ (run_body _ _ (.assign j (.operand (.copy t)) ⨾ _) l') _
      rw [← sep_assoc,← split,run_body]
      simp only [late_method,is_some,reserving,bind_return copy,and_then]
      exact ih ((write.scratch plain tmp hv).assign out dest hv)
  | @store i t path place c off arg reads starts xs tail proj _ member layout storable input tmp plain _ ih
    =>
      obtain ⟨v,value,hv,write⟩ := input.read pending
      have assign := assign_value (l := l) (rv := .operand arg) tmp hv
        (by simp [evaluate,value]) (fun _ => rfl)
      rw [run_body]
      simp only [late_method,is_some,reserving,bind_return assign,and_then]
      obtain ⟨ptr,mutable,next⟩ := (write.scratch plain tmp hv).store
      obtain ⟨root,field⟩ := cell_member member
      obtain ⟨rest,split⟩ := bundle_part (base := base) (own _ root) root field
      have get : Denotation.read (context_for F) (Denotation.update l t v) (.copy t) = some v := by
        simp [Denotation.read,Denotation.update,eqb]
      rw [mutable] at split
      rw [run_body,split,sep_assoc]
      apply bind_when
        (Write.store_statement machine (proj.relative ptr) layout storable get hv)
      rintro _ rfl
      rw [← sep_assoc,← split]
      exact ih next
  | returnOperand input =>
      obtain ⟨v,get,hv,_⟩ := input.read (xs := []) (by simpa using pending)
      apply Triple.of_ret (a := Flow.returning v) _ (result v hv)
      cases input <;>
        simp only [run_body,run_statement,late_method,is_some,reserving,get] <;> rfl
  | @jump pc n starts slot plain bound allowed =>
      obtain ⟨views,ready⟩ := pending.done
      apply trailing_skip rfl
      apply Triple.of_ret (run_toBlock slot bound)
      apply jump starts pc n _ allowed
      · refine ⟨.int .u32 (.pos n),by simp [Denotation.update,eqb],?_⟩
        exact congrArg some (Nat.mod_eq_of_lt bound)
      · exact views.overwrite plain
      exact scratch_ready slot (block_number (F := F) bound).2 ready

end Rust.References
