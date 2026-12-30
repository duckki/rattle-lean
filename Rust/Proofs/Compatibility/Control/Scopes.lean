-- Local: A checked continuation justifies one more iteration or leaving a block.
module

public import Rust.Proofs.Compatibility.Control.Sequence

@[expose] public section
namespace Rust.Proofs

open Rattle Rattle.Assertions Rattle.Language Rattle.Denotation Rattle.Triples Rattle.Trees

variable {R : Resources.{0}} {L : Logic R} {c : Claim} {P : Assertion R}
  {Q : Flow → Assertion R} {ctx : Context} {types : List Ty} {l : Locals}

/-- The continuation can start with any resources that establish its triple.
    A fallthrough and a depth-zero exit have the same continuation here. -/
def scopePost (L : Logic R) (c : Claim) (next : Locals → Code Flow)
    (Q : Flow → Assertion R) : Flow → Assertion R
  | .normally regs | .exiting 0 regs =>
      someA fun pre : Assertion R => given (Triple L c pre (next regs) Q) pre
  | .exiting (k+1) regs => Q (.exiting k regs)
  | .returning v => Q (.returning v)

private theorem resume_scope (next : Code Flow) :
    Triple L c (someA fun pre : Assertion R => given (Triple L c pre next Q) pre) next Q := by
  apply unpack
  intro pre
  apply with_fact
  exact fun done => done

/-- Preserve all effects of the body up to its first transfer of control.
    The loop back edge contributes the actual silent step of `iterate`.
    Each such step requires a proof for the rest of the execution. -/
theorem run_scope {b tail : Body} (looping : Bool)
    (one : Triple L c P (run_body ctx types b l)
      (scopePost L c (run_body ctx types (if looping then .seq (.loop b) tail else tail)) Q)) :
    Triple L c P (run_body ctx types (.seq (if looping then .loop b else .block b) tail) l) Q := by
  let run := run_body ctx types
  let round := fun regs => run b regs >>= fun flow => Trees.pure (after_iteration flow)
  let wrap := fun (t : Code Flow) =>
    if looping then
      generate (grow_iterate round) (t >>= fun flow => Trees.pure (after_iteration flow))
    else
      t >>= fun flow => Trees.pure (after_block flow)
  let rest := and_then (run tail)
  let rel := fun t u => wrap t >>= rest = u
  have preserves : Preserves rel := by
    rintro t _ rfl
    rw [Bind.root_bind]
    cases looping <;> simp only [wrap,Bool.false_eq_true,↓reduceIte,generated,grow_iterate,Bind.root_bind]
    all_goals
      cases root t with
      | ret => exact .ret
      | fault => exact .fault
      | choose => exact .choice (fun _ => rfl)
      | op => exact .op (fun _ => rfl)
  constructor
  apply Leads.by_way_of _ (Leads.by_way_of (one.leads.transport preserves) _)
  · apply skip
    rintro _ _ _ ⟨rfl,p⟩
    exact ⟨_,by cases looping <;> rfl,rfl,p⟩
  · let bodyPost := scopePost L c (run (if looping then .seq (.loop b) tail else tail)) Q
    apply Leads.by_cases Flow
      (fun a => at_tree (wrap (Trees.pure a) >>= rest) (bodyPost a))
    · rintro _ _ _ ⟨_,rfl,a,rfl,h⟩
      exact ⟨a,rfl,h⟩
    intro flow
    suffices step : Triple L c (bodyPost flow) (wrap (Trees.pure flow) >>= rest) Q from step.leads
    cases looping with
    | false =>
      simp only [bodyPost,wrap,Bool.false_eq_true,↓reduceIte,Bind.pure_bind]
      cases flow with
      | normally => exact resume_scope _
      | exiting k =>
        cases k with
        | zero => exact resume_scope _
        | succ => exact Triple.of_ret rfl (entails_refl _)
      | returning => exact Triple.of_ret rfl (entails_refl _)
    | true =>
      have rootEq : root (wrap (Trees.pure flow) >>= rest) =
          match after_iteration flow with
          | .inl regs => .choose (.fin 0) (fun _ => run (.seq (.loop b) tail) regs)
          | .inr result => root (rest result) := by
        simp only [wrap,↓reduceIte,Bind.pure_bind,Bind.root_bind,generated,grow_iterate]
        cases flow with
        | normally => rfl
        | exiting k => cases k <;> rfl
        | returning => rfl
      match flow with
      | .normally regs | .exiting 0 regs =>
        constructor
        apply Leads.by_way_of _ (resume_scope (L := L) (c := c) (Q := Q)
          (run (.seq (.loop b) tail) regs)).leads
        apply Leads.by_step
        rintro _ _ _ ⟨rfl,p⟩
        rw [tree_rule,rootEq]
        exact fun _ => ⟨rfl,p⟩
      | .exiting (k+1) regs =>
        rw [← Bind.rebuild (wrap _ >>= rest),rootEq]
        exact Triple.ret (Q := Q) (a := Flow.exiting k regs) (entails_refl _)
      | .returning v =>
        rw [← Bind.rebuild (wrap _ >>= rest),rootEq]
        exact Triple.ret (Q := Q) (a := Flow.returning v) (entails_refl _)

end Rust.Proofs
