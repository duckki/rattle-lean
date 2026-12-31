-- Local: Lean proofs for the Rust adaptation of Rattle.
module

public import Rust.Proofs.Compatibility.Control.Branches

@[expose] public section
namespace Rust.Proofs

open Rattle Rattle.Assertions Rattle.Language Rattle.Denotation Rattle.Triples
  Rattle.Trees
open Rattle.Sep.Statements Rust.Transfers

variable {R : Resources.{0}} {L : Logic R} {c : Claim} {A B : Type}
  {P : Assertion R} {I : A → Assertion R} {Q : B → Assertion R}
  {body : A → Code (A ⊕ B)} {a : A}

theorem empty_obligations (L : Logic R) (me : Nat) (P : Assertion R)
    : Entails (L.obligations me [] ∗ P) (free L me (L.obligations me [] ∗ P)) := by
  rintro _ _ ⟨x,y,j,empty,p⟩
  exact ⟨x,y,j,empty,fun _ g s t k h => ⟨s,y,R.comm k,h,P.mono g (R.right_unit y) p⟩⟩

private def resume (body : A → Code (A ⊕ B)) (r : A ⊕ B) :=
  generate (grow_iterate body) (Trees.pure r)

private theorem again (body : A → Code (A ⊕ B)) (a : A)
    : root (resume body (.inl a)) = .choose (.fin 0) (fun _ => iterate body a) := by
  rw [resume,generated]
  rfl

-- Transport every effect of one iteration, stopping at the actual
-- generated continuation for its result.
private theorem unroll {post : A ⊕ B → Assertion R} {O : Code B → Assertion R}
    (one : Triple L c P (body a) post)
    (next : ∀ r, Leads L c (at_tree (resume body r) (post r)) O)
    : Leads L c (at_tree (iterate body a) P) O := by
  let rel := fun t u => generate (grow_iterate body) t = u
  have preserves : Preserves rel := by
    rintro t _ rfl
    rw [generated,grow_iterate]
    cases root t with
    | ret => exact .ret
    | fault => exact .fault
    | choose => exact .choice (fun _ => rfl)
    | op => exact .op (fun _ => rfl)
  apply Leads.by_way_of _ (Leads.by_way_of (one.leads.transport preserves) _)
  · apply skip
    rintro _ _ _ ⟨rfl,p⟩
    exact ⟨body a,rfl,rfl,p⟩
  · apply Leads.by_cases (A ⊕ B) (fun r => at_tree (resume body r) (post r)) _ next
    rintro _ _ _ ⟨_,rfl,r,rfl,h⟩
    exact ⟨r,rfl,h⟩

private theorem exit_eq (body : A → Code (A ⊕ B)) (b : B)
    : resume body (.inr b) = Trees.pure b := by
  rw [← rebuild (resume body (.inr b)),resume,generated]
  rfl

/-- Prove one iteration, then prove its actual continuation. This rule is
    useful for finite paths through a dispatcher with distinct resources at each block. -/
theorem iterate_once {post : A ⊕ B → Assertion R}
    (one : Triple L c P (body a) post)
    (more : ∀ x, Triple L c (post (.inl x)) (iterate body x) Q)
    (done : ∀ x, Entails (post (.inr x)) (Q x))
    : Triple L c P (iterate body a) Q := by
  constructor
  apply unroll one
  rintro (x|x)
  · apply Leads.by_way_of _ (more x).leads
    apply Leads.by_step
    rintro _ v r ⟨rfl,p⟩
    rw [tree_rule,again]
    exact fun _ => ⟨rfl,p⟩
  · apply skip
    rintro _ v r ⟨rfl,h⟩
    exact ⟨x,(exit_eq body x).symm,done x v r h⟩

/-- The empty ledger is required on every back edge, even when the
    first iteration starts with a machine request or a call. -/
theorem iterate_partial (partialClaim : ¬ IsTotal c.fold)
    (one : ∀ x, Triple L c (I x) (body x) (Sum.elim (fun y => free L c.thread (I y)) Q))
    : Triple L c (I a) (iterate body a) Q := by
  let top := fun s => someA fun x => at_tree (iterate body x) (I x) s
  let more := fun s => free L c.thread (tree_rule L c top s)
  let done := at_return Q
  have cycle : Leads L c top (fun s => either (done s) (more s)) := by
    apply Leads.by_cases A (fun x => at_tree (iterate body x) (I x))
      (fun _ => entails_refl _)
    intro x
    apply unroll (one x)
    rintro (y|b) <;> apply skip <;> rintro _ v r ⟨rfl,h⟩
    · refine ⟨false,?_⟩
      change (more (resume body (.inl y))).holds v r
      unfold more tree_rule
      rw [again]
      apply under_free (P := I y) _ _ v r h
      exact fun _ _ p _ => ⟨y,rfl,p⟩
    · exact ⟨true,b,(exit_eq body b).symm,h⟩
  constructor
  apply Leads.by_way_of _ (Leads.by_way_of cycle _)
  · apply skip
    exact fun _ _ _ h => ⟨a,h⟩
  · apply Leads.by_cases Bool (fun b s => if b then done s else more s)
    · rintro _ _ _ ⟨b,h⟩
      exact ⟨b,h⟩
    · rintro (_|_)
      · exact .by_repeating partialClaim top (fun _ => entails_refl _) cycle
      · exact skip (fun _ => entails_refl _)

/-- Decreasing edges need neither a partial claim nor an empty ledger. -/
theorem iterate_wf {lt : A → A → Prop} (wf : WellFounded lt)
    (one : ∀ x, Triple L c (I x) (body x) (Sum.elim (fun y => given (lt y x) (I y)) Q))
    : Triple L c (I a) (iterate body a) Q := by
  induction a using wf.induction with
  | h x ih =>
      constructor
      apply unroll (one x)
      rintro (y|b)
      · apply Leads.by_cases (PLift (lt y x))
          (fun _ => at_tree (resume body (.inl y)) (I y))
        · rintro _ _ _ ⟨eq,dec,p⟩
          exact ⟨⟨dec⟩,eq,p⟩
        · intro dec
          apply Leads.by_way_of _ (ih y dec.down).leads
          apply Leads.by_step
          rintro _ v r ⟨rfl,p⟩
          rw [tree_rule,again]
          exact fun _ => ⟨rfl,p⟩
      · apply skip
        rintro _ _ _ ⟨rfl,h⟩
        exact ⟨b,(exit_eq body b).symm,h⟩

variable {D : Declarations} {F : Frame D} {l : Locals} {b : Body}
  {J : Locals → Assertion R} {T : Flow → Assertion R}

theorem assign_value {b : Local} {c : Concrete} {v : Value} {rv : Rvalue}
    (dest : local_type F b = some c) (typed : HasType D c v)
    (eval : evaluate (context_for F) l rv = gives v)
    (pure : ∀ t, (run_rvalue t rv (gives v)).raw.out.1 = .ret v)
    : (run_statement (context_for F) F.locals (.assign b rv) l).raw.out.1
      = .ret (.normally (Denotation.update l b v)) := by
  rw [run_statement, eval, bind_return (pure _)]
  simp only [finish_with,write_ok dest typed,Language.bind]
  rfl

theorem block_number {n : Nat} (h : n < 2 ^ 32)
    : scalar_value (context_for F) (.int .u32) n = some (.int .u32 (.pos n))
      ∧ HasType D (.scalar (.int .u32)) (.int .u32 (.pos n)) := by
  have fit : fits .u32 (.pos n) = true := by
    change (decide (0 ≤ n) && decide (n ≤ 2^32 - 1)) = true
    simp; omega
  have value : constant_value (.int .u32) n = some (.int .u32 (.pos n)) := by
    simp [constant_value,ltb,width,only_if,h,from_bits,fit]
  have typed : HasType D (.scalar (.int .u32)) (.int .u32 (.pos n)) := by
    refine ⟨rfl,?_⟩
    change ∃ bytes, (int_layout D.target .u32).encode 0 _ = some bytes
    simp [int_layout,fit,show eqb_IntTy .u32 .u32 = true from rfl,only_if]
  refine ⟨?_,typed⟩
  obtain ⟨_,bytes,eq⟩ := typed
  change (constant_value (.int .u32) n >>= fun v =>
    only_if (has_type (context_for F) v (.int .u32)) v) = _
  rw [value]
  change only_if (is_some ((layout_for D (.scalar (.int .u32))).encode 0
      (.int .u32 (.pos n)))) _ = _
  rw [eq]
  rfl

/-- The compiler stores a block index in a u32. The register type and
    index bound justify the store without a statement-level contract. -/
theorem run_toBlock {pc n : Nat} (slot : local_type F pc = some (.scalar (.int .u32)))
    (bound : n < 2 ^ 32)
    : (run_statement (context_for F) F.locals (toBlock pc n) l).raw.out.1
      = .ret (.normally (Denotation.update l pc (.int .u32 (.pos n)))) := by
  obtain ⟨value,typed⟩ := block_number (F := F) bound
  simp only [toBlock,run_statement,evaluate,Denotation.read,value]
  rw [bind_return (a := Value.int .u32 (.pos n)) rfl]
  simp only [finish_with,write_ok slot typed,Language.bind]
  rfl

theorem trailing_skip {s : Statement} (early : late_method s = none)
    (one : Triple L c P (run_statement (context_for F) F.locals s l) T)
    : Triple L c P (run_body (context_for F) F.locals (s ⨾ .skip) l) T := by
  rw [run_body,early]
  apply bind_triple one
  intro r
  cases r <;> exact Triple.ret (entails_refl _)

theorem dispatch_step {pc : Local} {arms : Arms} {v : Value} {k : Nat}
    (read : l pc = some v) (bits : as_bits v = some k)
    (selected : Triple L c P (run_body (context_for F) F.locals (blockAt k arms) l) T)
    : Triple L c P (run_body (context_for F) F.locals (dispatch pc arms) l) T := by
  apply trailing_skip rfl
  simp only [run_statement,Denotation.read,read,Language.bind,bits]
  rw [bind_return (a := k) rfl,select_block]
  exact selected

theorem loop_partial (partialClaim : ¬ IsTotal c.fold)
    (one
      : ∀ x,
          Triple L c (J x) (run_body (context_for F) F.locals b x)
            (fun r => Sum.elim (fun y => free L c.thread (J y)) T (after_iteration r)))
    : Triple L c (J l) (run_statement (context_for F) F.locals (.loop b) l) T := by
  rw [run_statement]
  apply iterate_partial partialClaim
  intro x
  apply bind_triple (one x)
  exact fun _ => Triple.ret (entails_refl _)

theorem loop_wf {lt : Locals → Locals → Prop} (wf : WellFounded lt)
    (one
      : ∀ x,
          Triple L c (J x) (run_body (context_for F) F.locals b x)
            (fun r => Sum.elim (fun y => given (lt y x) (J y)) T (after_iteration r)))
    : Triple L c (J l) (run_statement (context_for F) F.locals (.loop b) l) T := by
  rw [run_statement]
  apply iterate_wf wf
  intro x
  apply bind_triple (one x)
  exact fun _ => Triple.ret (entails_refl _)

open Rattle.Checker Rattle.Ownership Rattle.Typing

/-- Discharge the checker position at function entry once the body
    preserves the caller's resources and returns a typed value. -/
theorem safe_body {S : Setting R} {Z : Scene D S} {laws : HolderLaws Z}
    {s : Checker.State} {around : Around} {goal : Ends → Models → Prop}
    {f : Language.Function} (entry : Entry laws s around goal f)
    (run
      : ∀ W,
          Holds laws s around W
          → Always W goal
          → ∀ ended l,
              Ready Z.typing.frame (parameters f) l
              → let P :=
                  held (hypotheses Z.typing (Checker.context_of Z s around W []) ended)
                Triple S.logic (activation S Z.typing).claim P
                  (run_body (context_for Z.typing.frame) Z.typing.frame.locals f.body l)
                  (fun flow =>
                    given (∃ v, HasType D Z.typing.frame.result v ∧ flow = .returning v)
                      P))
    : Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function)) := by
  apply safe_iff.mpr
  intro W hw hg ended _ l knows _
  apply bind_when (run W hw hg ended l (at_entry entry.toFrameMatches hw knows))
  rintro _ ⟨v,typed,rfl⟩
  exact Triple.ret (fun view r h => ⟨typed,entry.post W hw hg ended v typed view r h⟩)

/-- The thread hypothesis can supply the ledger required by a back edge. -/
theorem carried_free {S : Setting R} {X : Typing D R} {Γ : Typing.Context S}
    {ended : List Nat}
    (ledger : X.carried = S.logic.obligations X.thread.id [])
    : let P := held (hypotheses X Γ ended)
      Entails P (free S.logic (activation S X).claim.thread P) := by
  intro P
  have split : ∃ rest, P = S.logic.obligations X.thread.id [] ∗ rest := by
    simp only [P,hypotheses,besides_variables,held,ledger]
    rw [← sep_assoc,← sep_assoc,← sep_assoc,← sep_assoc,
      sep_comm _ (S.logic.obligations _ _),sep_assoc]
    exact ⟨_,rfl⟩
  obtain ⟨rest,eq⟩ := split
  rw [eq]
  exact empty_obligations _ _ _

end Rust.Proofs
