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

/-- Invoke one row of the callee's contract. A measured call spends a
    smaller measure. An unmeasured call must expose the empty ledger. -/
theorem invoke {i : Invocation} (z : L.Ghost i) {carry : Assertion R}
    (can : CanCall c.fold (L.fold i z))
    (pre : Entails P (L.pre c.thread i z ∗ carry))
    (ledger : (L.fold i z).measure = none → Entails P (free L c.thread P))
    : Triple L c P (trigger (E := Op ⊕ₛ Call) (.inr i))
        (fun v => L.post c.thread i z v ∗ carry) := by
  let post := fun v => L.post c.thread i z v ∗ carry
  have step : ∃ k : Value → Code Value,
      root (trigger (E := Op ⊕ₛ Call) (.inr i)) = .op (.inr i) k ∧
      ∀ v, (k v).raw.out.1 = .ret v := ⟨_,rfl,fun _ => rfl⟩
  obtain ⟨k,head,ret⟩ := step
  have row : Entails P (meets_row L c.thread i z (fun v => at_return post (k v))) := by
    intro view r h
    obtain ⟨x,y,j,p,q⟩ := pre view r h
    exact ⟨x,y,j,p,fun v _ g s t k h => ⟨v,(eq_pure (ret v)).symm,s,y,R.comm k,h,carry.mono g (R.right_unit _) q⟩⟩
  constructor
  apply Leads.by_step
  rintro _ v r ⟨rfl,p⟩
  rw [tree_rule,head]
  refine ⟨trivial,z,can,?_⟩
  cases h : (L.fold i z).measure
  · exact under_free _ row v r (ledger h v r p)
  · exact row v r p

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
  have result : Language.bind F.locals[dst]? (concrete (context_for F)) = some ty := by
    obtain ⟨t,h,e⟩ := Option.bind_eq_some_iff.mp dest
    rw [h]
    exact e
  rw [run_statement,depth,resolve]
  simp only [Bool.cond_false,read,result]
  rw [bind_return (t := or_fault (some callee)) (a := callee) rfl,
    bind_return (t := or_fault (some vs)) (a := vs) rfl,
    bind_return (t := or_fault (some ty)) (a := ty) rfl]
  apply bind_triple (invoke z can pre ledger)
  intro v
  apply consequence (post v) _ (fun _ => entails_refl _)
  apply with_fact
  intro typed
  simp only [finish_with,write_ok dest typed,Language.bind]
  exact Triple.ret (entails_refl _)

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
