-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.References.Store

@[expose] public section
namespace Rust.References
open Rust.Coverage (Traces)
open Rattle Rattle.Language Rattle.Triples Rattle.Triples.State Rattle.Assertions
open Rattle.Denotation (Locals Flow run_statement run_body and_then offset_by)
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements
open Rust.Borrow.Places (Use fromEntry release)
open Rust.Transfers

variable {C : Type} {D : Declarations} {S : Setting (space C)} {Z : Scene D S}
  {F : Frame D} {init : Local → Bool} {l : Locals} {v : Value}
  {i j : Local} {xs : Traces} {b : Body} {c : Concrete}

private def AtOffsets (p : Pointer) (init : Local → Bool) (l : Locals)
    (refs : List (Local × Nat)) :=
  ∀ i off, (i,off) ∈ refs → init i = true ∧ l i = some (.ptr (offset_by p off))

private theorem overwrite_local {p : Pointer} {aliases : List (Local × Nat)}
    (h : AtOffsets p init l aliases) {w : Value}
    : AtOffsets p (set init j) (Denotation.update l j w) (forget aliases j) := by
  intro i off hi
  obtain ⟨member,ne⟩ := List.mem_filter.mp hi
  have diff : i ≠ j := by simpa using ne
  simpa [Transfers.set,Denotation.update,eqb,diff] using h i off member

theorem after_access {u : Use}
    (h : Initialized F init (before (some (i,u)) xs))
    (ok : init i = true ∨ ∃ k, u = release k)
    : Initialized F init xs := by
  intro j hj
  specialize h j hj
  by_cases eq : j = i
  · subst j
    rcases ok with ready | ⟨k,rfl⟩
    · simp [fromEntry,ready]
    · cases e : init i
      · simpa [before,fromEntry,e,release,Borrow.Places.afterInitialization] using h
      · simp [fromEntry]
  simpa [before,eq] using h

theorem borrow_statement {place : Place} {p : Pointer}
    (loc : Located F l place p c) (typed : HasType D (.scalar .non_null) (.ptr p))
    (dest : local_type F j = some (.scalar .non_null))
    : (run_statement (context_for F) F.locals (.assign j (.address_of place)) l).raw.out.1
      = .ret (.normally (Denotation.update l j (.ptr p))) := by
  have eq : Denotation.evaluate (context_for F) l (.address_of place) =
      Denotation.gives (.ptr p) := by
    rw [Denotation.evaluate,loc.resolve]
  rw [run_statement,eq,Proofs.bind_return (a := Value.ptr p) rfl]
  simp only [Denotation.finish_with,write_ok dest typed,Language.bind]
  rfl

theorem with_owned_fact {L : Logic (space C)} {claim : Claim} {P carry : Pred C}
    {t : Code Flow} {Q : Flow → Pred C} {fact : Prop}
    (known : Entails P (given fact emp))
    (run : fact → Triple L claim (P ∗ carry) t Q)
    : Triple L claim (P ∗ carry) t Q := by
  constructor
  apply Leads.by_cases (PLift fact) (fun _ => at_tree t (P ∗ carry))
  · rintro _ v r ⟨rfl,own⟩
    exact ⟨⟨(known v r (discard _ _ own)).1⟩,rfl,own⟩
  intro h
  exact (run h.down).leads

private theorem follow {p : Pointer} {aliases : List (Local × Nat)} {P : Value → Pred C}
    {m : RunClaims} {L : Logic (space C)} {claim : Claim} {carry : Pred C}
    {Q : Flow → Pred C} {done : Value → Value → Prop}
    (machine : L.machine_state = machine_state C m) (body : Chain F P done aliases b xs)
    (typed : HasType D (.scalar .non_null) (.ptr p)) (same : AtOffsets p init l aliases)
    (ready : Ready F init l) (ok : Initialized F init xs)
    (finish
      : ∀ w,
          HasType D F.result w
          → done (.ptr p) w
          → Entails (P (.ptr p) ∗ carry) (Q (.returning w)))
    : Triple L claim (P (.ptr p) ∗ carry) (run_body (context_for F) F.locals b l) Q := by
  induction body generalizing init l with
  | finish tail post =>
      obtain ⟨result,has,run⟩ := run_transfers tail ready ok
      exact Triple.of_ret run (finish result has (post (.ptr p) result has))
  | @returnRef refs i off a known mode result post =>
      obtain ⟨hi,addr⟩ := same i off known
      obtain ⟨_,get,has⟩ := ready i _ result hi
      cases Option.some.inj (addr.symm.trans get)
      have run : (run_body (context_for F) F.locals
          (.return (.copy i) ⨾ .skip) l).raw.out.1 =
          .ret (.returning (.ptr (offset_by p off))) := by
        simp only [run_body,run_statement,Denotation.late_method,is_some,
          Denotation.reserving,Denotation.read,addr]
        rfl
      exact Triple.of_ret run (finish _ has (post p typed))
  | @assign refs j d rv event tail rest dest source _ ih =>
      obtain ⟨more,w,hw,run⟩ := run_assign dest source ready ok
      have early : Denotation.late_method (.assign j rv) = none := by cases source <;> rfl
      rw [run_body,early]
      simp only [is_some,Denotation.reserving,Proofs.bind_return run,and_then]
      exact ih (overwrite_local same) (write_ready dest hw ready) more
  | @project refs i start j place path d off k a tail rest member mode target fits dest _ ih
    =>
      obtain ⟨hi,val⟩ := same i start member
      apply with_owned_fact (fits p typed)
      intro valid
      have run := borrow_statement (target.relative val) valid dest
      rw [run_body]
      simp only [Denotation.late_method,is_some,Denotation.reserving,
        Proofs.bind_return run,and_then]
      apply ih _ (write_ready dest valid ready) (on_write.mp (after_access ok (.inl hi)))
      intro x offset hx
      rcases List.mem_cons.mp hx with eq | old
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        simp [Transfers.set,Denotation.update,eqb]
      exact overwrite_local same x offset old
  | @read refs i start j place path d off exclusive tail rest member target part shape dest _ ih
    =>
      obtain ⟨hi,val⟩ := same i start member
      rw [run_body]
      simp only [Denotation.late_method,is_some,Denotation.reserving]
      obtain ⟨other,split⟩ := part p
      rw [split,sep_assoc]
      apply Proofs.bind_when (Read.load_statement machine (target.relative val) shape dest)
      rintro _ ⟨w,hw,rfl⟩
      rw [← sep_assoc, ← split]
      exact ih (overwrite_local same) (write_ready dest hw ready)
        (on_write.mp (after_access ok (.inl hi)))
  | @store refs i start place path d off src event tail rest member target part shape valid input _ ih
    =>
      obtain ⟨hi,val⟩ := same i start member
      obtain ⟨more,x,hx,read⟩ := eval_operand input ready ok
      rw [run_body]
      simp only [Denotation.late_method,is_some,Denotation.reserving]
      obtain ⟨other,split⟩ := part p
      rw [split,sep_assoc]
      apply Proofs.bind_when (Write.store_statement machine (target.relative val) shape valid read hx)
      rintro _ rfl
      rw [← sep_assoc, ← split]
      exact ih same ready (after_access more (.inl hi))
  | endLoan _ ih => exact ih same ready (after_access ok (.inr ⟨_,rfl⟩))

theorem pointer_of_non_null (typed : HasType D (.scalar .non_null) v)
    : ∃ p, v = .ptr p := by
  obtain ⟨_,_,enc⟩ := typed
  cases v <;> first | exact ⟨_,rfl⟩ | contradiction

theorem run_chain {aliases : List Local} {P : Value → Pred C} {m : RunClaims}
    {L : Logic (space C)} {claim : Claim} {carry : Pred C} {Q : Flow → Pred C}
    {done : Value → Value → Prop} (machine : L.machine_state = machine_state C m)
    (body : Chain F P done (aliases.map fun i => (i,0)) b xs)
    (typed : HasType D (.scalar .non_null) v)
    (same : ∀ i ∈ aliases, init i = true ∧ l i = some v)
    (ready : Ready F init l) (ok : Initialized F init xs)
    (finish
      : ∀ w, HasType D F.result w → done v w → Entails (P v ∗ carry) (Q (.returning w)))
    : Triple L claim (P v ∗ carry) (run_body (context_for F) F.locals b l) Q := by
  obtain ⟨p,rfl⟩ := pointer_of_non_null typed
  apply follow machine body typed _ ready ok finish
  intro i off mem
  obtain ⟨x,h,eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact same x h

theorem through_body {aliases : List Local} {P : Value → Pred C} {m : RunClaims}
    (machine : S.logic.machine_state = machine_state C m)
    (body : Using Z P aliases b xs) (typed : HasType D (.scalar .non_null) v)
    (same : ∀ i ∈ aliases, init i = true ∧ l i = some v)
    (ready : Ready Z.typing.frame init l) (ok : Initialized Z.typing.frame init xs)
    : Triple S.logic (activation S Z.typing).claim
        (P v ∗ Z.typing.carried)
        (run_body (context_for Z.typing.frame) Z.typing.frame.locals b l)
        (post_of (activation S Z.typing) .in_function) := by
  apply run_chain machine body typed same ready ok
  exact fun _ has post u r h => ⟨has,post u r h⟩

end Rust.References
