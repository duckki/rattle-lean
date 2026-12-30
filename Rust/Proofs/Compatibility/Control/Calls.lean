-- Local: Match the outcome switch emitted for a returning Rust MIR call.
module

public import Rust.Proofs.Compatibility.Instructions.Effects
public import Rust.Logic.Typing.References.Operations

@[expose] public section
namespace Rust.Proofs

open Rattle Rattle.Assertions Rattle.Language Rattle.Denotation Rattle.Triples
open Rattle.Sep.Statements Rust.Transfers Rust.References

variable {R : Resources.{0}} {L : Logic R} {claim : Claim}
  {P carry : Assertion R} {Q : Flow → Assertion R}
  {D : Declarations} {F : Frame D} {l : Locals}
  {dst tag x : Local} {status payload : Concrete}

section
open Rattle.Trees Rust.Instructions
variable {c : Claim} {T : Flow → Assertion R}

/-- Invoke one row of the callee's contract. A measured call spends a
    smaller measure. An unmeasured call must expose the empty ledger. -/
theorem invoke_effects {i : Invocation} (z : L.Ghost i) {carry : Assertion R}
    (can : CanCall c.fold (L.fold i z))
    (pre : Entails P (L.pre c.thread i z ∗ carry))
    (ledger : (L.fold i z).measure = none → Entails P (free L c.thread P))
    : Effects L c P (trigger (E := Op ⊕ₛ Call) (.inr i))
        (fun v => L.post c.thread i z v ∗ carry) := by
  let post := fun v => L.post c.thread i z v ∗ carry
  have row : Entails P (meets_row L c.thread i z post) := by
    intro view r h
    obtain ⟨x,y,j,p,q⟩ := pre view r h
    exact ⟨x,y,j,p,fun _ _ g s t k h => ⟨s,y,R.comm k,h,carry.mono g (R.right_unit _) q⟩⟩
  refine .operation (o := .inr i) (k := Trees.pure) post (Bind.root_node _) ?_
    (fun _ => .returns rfl (entails_refl _))
  intro v r p
  refine ⟨trivial,z,can,?_⟩
  cases h : (L.fold i z).measure
  · exact under_free _ row v r (ledger h v r p)
  · exact row v r p

theorem invoke {i : Invocation} (z : L.Ghost i) {carry : Assertion R}
    (can : CanCall c.fold (L.fold i z))
    (pre : Entails P (L.pre c.thread i z ∗ carry))
    (ledger : (L.fold i z).measure = none → Entails P (free L c.thread P))
    : Triple L c P (trigger (E := Op ⊕ₛ Call) (.inr i))
        (fun v => L.post c.thread i z v ∗ carry) := by
  exact (invoke_effects z can pre ledger).sound

theorem call_effects {dst : Local} {name : FunctionRef} {args : List Operand}
    {callee : Callee} {vs : List Value} {ty : Concrete} {carry : Assertion R}
    (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (read : Language.traverse (Denotation.read (context_for F) l) args = some vs)
    (dest : local_type F dst = some ty)
    (z : L.Ghost (.call callee vs ty))
    (can : CanCall c.fold (L.fold _ z))
    (pre : Entails P (L.pre c.thread _ z ∗ carry))
    (ledger : (L.fold _ z).measure = none → Entails P (free L c.thread P))
    (post
      : ∀ v,
          Entails (L.post c.thread _ z v ∗ carry)
            (given (HasType D ty v) (T (.normally (Denotation.update l dst v)))))
    : Effects L c P
        (run_statement (context_for F) F.locals (.call dst name args) l) T := by
  have result : Language.bind F.locals[dst]? (concrete (context_for F)) = some ty := by
    obtain ⟨t,h,e⟩ := Option.bind_eq_some_iff.mp dest
    rw [h]
    exact e
  rw [run_statement,depth,resolve]
  simp only [Bool.cond_false,read,result]
  rw [bind_return (t := or_fault (some callee)) (a := callee) rfl,
    bind_return (t := or_fault (some vs)) (a := vs) rfl,
    bind_return (t := or_fault (some ty)) (a := ty) rfl]
  apply Effects.bind (invoke_effects z can pre ledger)
  intro v
  apply Effects.fact (post v)
  intro typed
  simp only [finish_with,write_ok dest typed,Language.bind]
  exact .returns rfl (entails_refl _)

theorem call_statement {dst : Local} {name : FunctionRef} {args : List Operand}
    {callee : Callee} {vs : List Value} {ty : Concrete} {carry : Assertion R}
    (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (read : Language.traverse (Denotation.read (context_for F) l) args = some vs)
    (dest : local_type F dst = some ty)
    (z : L.Ghost (.call callee vs ty))
    (can : CanCall c.fold (L.fold _ z))
    (pre : Entails P (L.pre c.thread _ z ∗ carry))
    (ledger : (L.fold _ z).measure = none → Entails P (free L c.thread P))
    (post
      : ∀ v,
          Entails (L.post c.thread _ z v ∗ carry)
            (given (HasType D ty v) (T (.normally (Denotation.update l dst v)))))
    : Triple L c P
        (run_statement (context_for F) F.locals (.call dst name args) l) T := by
  exact (call_effects depth resolve read dest z can pre ledger post).sound

end

def outcomeLocals (l : Locals) (dst tag : Local) (status : Concrete) (r : Option Value) :=
  Denotation.update (Denotation.update l dst (outcome status r)) tag
    (.int .u32 (.pos (if r.isSome then 1 else 0)))

/-- Split the callee's ownership postcondition by its reported outcome.
    Only the success branch needs an initialized payload register. The
    panic branch receives its own resources and no payload. -/
theorem call_report {name : FunctionRef} {args : List Operand}
    {callee : Callee} {vs : List Value} {normal unwind : Body}
    {after : Option Value → Assertion R}
    (early : if_late name = none)
    (depth : callee_too_deep (context_for F) l name = false)
    (resolve : read_callee (context_for F) l name = some callee)
    (read : Language.traverse (Denotation.read (context_for F) l) args = some vs)
    (dest : local_type F dst = some status)
    (disc : local_type F tag = some (.scalar (.int .u32))) (keep : dst ≠ tag)
    (value : local_type F x = some payload)
    (z : L.Ghost (.call callee vs status))
    (can : CanCall claim.fold (L.fold _ z))
    (pre : Entails P (L.pre claim.thread _ z ∗ carry))
    (ledger : (L.fold _ z).measure = none → Entails P (free L claim.thread P))
    (post
      : ∀ v,
          Entails (L.post claim.thread _ z v ∗ carry)
            (given (HasType D status v)
              (someA
                fun r =>
                  given (v = outcome status r ∧ ∀ a, r = some a → HasType D payload a)
                    (after r))))
    (ok
      : ∀ a,
          HasType D payload a
          → Triple L claim (after (some a))
              (run_body (context_for F) F.locals normal
                (Denotation.update (outcomeLocals l dst tag status (some a)) x a)) Q)
    (panic
      : HasType D status (outcome status none)
        → Triple L claim (after none)
            (run_body (context_for F) F.locals unwind
              (outcomeLocals l dst tag status none)) Q)
    : Triple L claim P
        (run_body (context_for F) F.locals
          (callReport dst tag x name args normal unwind) l)
        Q := by
  let T := fun flow => someA fun r =>
    given (flow = Flow.normally (Denotation.update l dst (outcome status r))
      ∧ HasType D status (outcome status r) ∧ ∀ a, r = some a → HasType D payload a) (after r)
  rw [callReport,run_body]
  simp only [late_method,early,is_some,reserving]
  apply bind_triple (call_statement (T := T) depth resolve read dest z can pre ledger ?_)
  · intro flow
    apply unpack
    intro r
    apply with_fact
    rintro ⟨rfl,typedStatus,typed⟩
    have bits : (if r.isSome then 1 else 0) < 2^32 := by split <;> decide
    have test := assign_value (l := Denotation.update l dst (outcome status r))
      (rv := .variant_of (.copy dst)) disc (block_number (F := F) bits).2
      (by cases r <;> simp [evaluate,Denotation.read,Denotation.update,eqb,outcome,Language.bind])
      (fun _ => rfl)
    rw [and_then,run_body]
    simp only [late_method,is_some,reserving,bind_return test,and_then]
    cases r with
    | none =>
        apply dispatch_step (v := .int .u32 (.pos 0)) (k := 0)
          (by simp [Denotation.update,eqb]) rfl
        exact panic typedStatus
    | some a =>
        apply dispatch_step (v := .int .u32 (.pos 1)) (k := 1)
          (by simp [Denotation.update,eqb]) rfl
        let y := outcomeLocals l dst tag status (some a)
        have take := assign_value (l := y) (rv := .extract (.copy dst) 1 0) value
          (typed a rfl)
          (by simp [evaluate,Denotation.read,y,outcomeLocals,Denotation.update,eqb,keep,outcome,
            Language.bind,to_values,from_values])
          (fun _ => rfl)
        change Triple _ _ _ (run_body _ _ (.assign x (.extract (.copy dst) 1 0) ⨾ normal) y) _
        rw [run_body]
        simp only [late_method,is_some,reserving,bind_return take,and_then]
        exact ok a (typed a rfl)
  · intro v view bank owned
    obtain ⟨h,r,⟨eq,typed⟩,rest⟩ := post v view bank owned
    subst v
    exact ⟨h,r,⟨rfl,h,typed⟩,rest⟩

end Rust.Proofs
