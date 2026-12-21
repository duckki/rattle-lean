-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/Rules/Control.antt.
-- Reference: rattle/logic/specs/src/Proofs/SepMilestones.antt
module

public import Rattle.Logic.Sep.Statements.Cuts
public import Rattle.Logic.Typing.Rules.Variables
public import Rattle.Logic.Typing.Proofs.Loans

@[expose] public section
namespace Rattle.Typing.Rules
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
  Rattle.Triples
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ : Context S} {A : Assigned} {s : Stack R}
  {src : Operand} {t f : Body} {r : Value} {v : Later}

structure Meeting (S : Setting R) where
  Ghost : Type
  locals : Ghost → List (Nat × Value)
  context : Ghost → Context S
  size : Ghost → Nat

inductive VariableFits (Facts : Ends → Prop) : Option (Holding S) → Holding S → Prop where
  | fitting {ϝ : Lifetime} {H : Bare S ϝ} {L K : Loans} {v w : Later}
    : FitsByComputing L K → (∀ π, Facts π → w π = v π)
      → VariableFits Facts (some (held_by H L v)) (held_by H K w)

def AllFit (Facts : Ends → Prop) (vs : Variables S) : Variables S → Prop
  | [] => True
  | (x,h) :: rest =>
      VariableFits Facts (variable_in S vs x) h ∧ AllFit Facts (all_but x vs) rest

structure Weakens (Γ Δ : Context S) : Prop where
  same : {Γ with variables := Δ.variables, Facts := Δ.Facts} = Δ
  variables : AllFit Γ.Facts Γ.variables Δ.variables
  facts : Shows Γ Δ.Facts

private theorem variable_fits (laws : Holders.Rules S)
    (promise : PromisesModel S outermost) (E : Atoms) (σ : Token) (Facts : Ends → Prop)
    (x : Nat) (vs : Variables S) {found : Option (Holding S)} {h : Holding S}
    (fit : VariableFits Facts found h) (atX : variable_in S vs x = found)
    : Steps S E σ (variables S E vs ∗ S.observed Facts)
        (held_variable S E outermost h ∗ variables S E (all_but x vs)) := by
  cases fit with
  | @fitting ϝ H L K v w fits agrees =>
      let old := held_by H L v
      let new := held_by H K v
      have convert
          : Steps S E σ (held_variable S E outermost old ∗ S.observed Facts)
              (held_variable S E outermost (held_by H K w)) := by
        have weaken := held_weaken outermost old (fits_computed E L K fits)
        have same : Entails (S.observed Facts) (ends_as S w v) :=
          Holders.observation laws agrees
        exact Holders.then_step (Holders.pure_step (frame weaken same))
          (held_as laws promise new w)
      apply Holders.then_step _ (Holders.keep convert _)
      exact Holders.pure_step
        ((frame (variable_out E x vs atX) (entails_refl _)).then'
          (Holders.same (by unfold old; ac_rfl)))

private theorem all_fit (laws : Holders.Rules S) (promise : PromisesModel S outermost)
    (E : Atoms) (σ : Token) (Facts : Ends → Prop) (vs wanted : Variables S)
    (fit : AllFit Facts vs wanted)
    : Steps S E σ (variables S E vs ∗ S.observed Facts) (variables S E wanted) := by
  induction wanted generalizing vs with
  | nil => exact Holders.pure_step Holders.forget
  | cons x rest ih =>
      rcases x with ⟨x,h⟩
      apply Holders.then_step
        (Holders.pure_step (frame (entails_refl _) (laws.copy Facts)))
      rw [← sep_assoc]
      apply Holders.then_step
        (Holders.keep (variable_fits laws promise E σ Facts x vs fit.1 rfl) _)
      rw [sep_assoc]
      exact Holders.on_each (Holders.pure_step (entails_refl _)) (ih _ fit.2)

theorem by_weakening_to {g : Assigned × Position R} (laws : Holders.Rules S)
    (world : S.logic.world = S.world) (promise : PromisesModel S outermost)
    (Δ : Context S) (weakens : Weakens Γ Δ) (next : Derivation X Δ g)
    : Derivation X Γ g := by
  constructor
  intro ended
  let E := atoms_of Γ ended
  let σ := with_atoms Γ.live Γ.token
  let W := S.world ∗ tools S E σ
  let V := variables S E Γ.variables
  let rest := operands S Γ.operands ∗ X.carried ∗ held Γ.others ∗
    reserves S Γ.most_guards Γ.live Γ.token (tally Γ.guards)
  let Δ' := {Γ with variables := Δ.variables, Facts := Δ.Facts}
  have more : Derivation X Δ' g := by rw [show Δ' = Δ from weakens.same]; exact next
  constructor
  apply (more.it ended).it.update
  rw [world]
  have before : S.world ∗ held (hypotheses X Γ ended) = W ∗ V ∗ S.observed Γ.Facts ∗ rest := by
    simp only [hypotheses,besides_variables,held,sep_emp,W,V,E,σ,rest]
    ac_rfl
  rw [before]
  have facts := (laws.copy _).then' (frame (entails_refl _) (Holders.observation laws weakens.facts))
  apply Entails.then' (frame (entails_refl W)
    (frame (entails_refl V) (frame facts (entails_refl rest))))
  rw [sep_assoc (S.observed Γ.Facts),← sep_assoc V,← sep_assoc W]
  apply upd_then (upd_frame (all_fit laws promise E σ _ _ _ weakens.variables))
  apply preserve
  apply Holders.same
  simp only [hypotheses,besides_variables,held,sep_emp,Δ',atoms_of,E,σ,rest]
  ac_rfl

def owned_in (X : Typing D R) (Γ : Context S) :=
  someA fun ended => held (hypotheses X Γ ended)

def invariant_of (X : Typing D R) (M : Meeting S) : Invariant R :=
  ⟨M.Ghost,M.locals,fun z => owned_in X (M.context z),M.size⟩

def locals_at (X : Typing D R) (M : Meeting S) (z : M.Ghost) (statement : Statement)
    (A : Assigned) :=
  with_types X.frame (M.locals z) ++ untouched_by statement A

def cut_of (X : Typing D R) (M : Meeting S) (Allowed : M.Ghost → Prop)
    (assigned : M.Ghost → Assigned)
    : Cut R :=
  ⟨M.Ghost,Allowed,assigned,fun z => owned_in X (M.context z),[]⟩

def all_hypotheses :=
  ["tools","variables","operands","facts","thread","others","reserves"]

theorem all_owned (X : Typing D R) (Γ : Context S) (ended : List Nat)
    : Entails (held (hypotheses X Γ ended)) (owned_in X Γ) :=
  fun _ _ h => ⟨ended,h⟩

theorem from_owned {g : Assigned × Position R} (next : Derivation X Γ g)
    : Proof S.logic (activation S X) [("all",owned_in X Γ)] g := by
  constructor
  simp only [held,sep_emp,owned_in]
  exact Executes.cases fun i => (next.it i).it

def MayLoop (S : Setting R) (X : Typing D R) (MustEnd : Prop) :=
  MustEnd ∨ (¬ IsTotal X.fold ∧ Entails X.carried (free S.logic X.thread.id X.carried))

theorem free_beside {L : Logic R} {Q : Assertion R} (me : Nat) (P F : Assertion R)
    (e : Entails (P ∗ F) Q)
    : Entails (free L me P ∗ F) (free L me Q) := by
  rw [free,sep_assoc]
  apply frame (entails_refl _)
  rintro v _ ⟨x,y,j,w,f⟩ u grows s t k empty
  obtain ⟨xs,both,joined⟩ := R.assoc (R.comm j) k
  exact e _ _ ⟨xs,y,R.comm joined,w u grows s xs both empty,F.mono grows (R.right_unit _) f⟩

theorem loop_is_allowed (X : Typing D R) (MustEnd : Prop) (Ghost : Type)
    (size : Ghost → Nat) (context : Ghost → Context S) (may : MayLoop S X MustEnd)
    : (∀ g, Acc (fun z y => MustEnd → size z < size y) g)
      ∨ (¬ IsTotal X.fold
          ∧ ∀ g,
              Entails (owned_in X (context g) ∗ held [])
                (free S.logic X.thread.id (owned_in X (context g) ∗ held []))) := by
  rcases may with must | ⟨part,empty⟩
  · left
    intro g
    induction g using (measure size).wf.induction with
    | h y ih => exact .intro y fun z h => ih z (h must)
  · refine .inr ⟨part,fun g => ?_⟩
    rw [held,sep_emp]
    rintro v r ⟨ended,h⟩
    let Δ := context g
    let F := tools S (atoms_of Δ ended) (with_atoms Δ.live Δ.token) ∗
      variables S (atoms_of Δ ended) Δ.variables ∗ operands S Δ.operands ∗
      S.observed Δ.Facts ∗ held Δ.others ∗ reserves S Δ.most_guards Δ.live Δ.token (tally Δ.guards)
    have eq : held (hypotheses X (context g) ended) = X.carried ∗ F := by
      simp only [hypotheses,besides_variables,held,sep_emp,F,Δ]
      ac_rfl
    exact ((Holders.same eq).then' ((frame empty (entails_refl F)).then'
      (free_beside _ _ _ ((Holders.same eq.symm).then' (all_owned X _ ended))))) v r h

theorem by_loop {body : Body} (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : PromisesModel S outermost)
    (MustEnd : Prop) (may : MayLoop S X MustEnd) (M : Meeting S) (z : M.Ghost)
    (code : HasValues A (locals_at X M z (.loop body) A))
    (weakens : Weakens Γ (M.context z))
    (turn
      : ∀ y,
          Past X (M.context y) (locals_at X M y (.loop body) A)
            (.before_body body
              (.in_loop
                (cut_of X M (fun h => MustEnd → M.size h < M.size y)
                  (fun h => locals_at X M h (.loop body) A)) s)))
    : Before X Γ A (.loop body) s := by
  apply by_weakening_to laws world promise _ weakens
  constructor
  intro ended
  constructor
  let cut := cut_of X M (fun _ => True) (fun h => locals_at X M h (.loop body) A)
  have each : ∀ y, Executes S.logic (activation S X) (cut.holds y ∗ held cut.kept)
      (cut.assigned y) (settled .to_go_on (.before_body body
        (.in_loop {cut with Allowed := fun h => MustEnd → M.size h < M.size y} s))) := by
    intro y
    have next := (from_owned (turn y)).it
    simp only [cut,cut_of,held,sep_emp] at next ⊢
    exact next
  apply (loop_statement_rule (X := activation S X) (L := S.logic) cut
          (fun y h => MustEnd → M.size h < M.size y)
          (loop_is_allowed X MustEnd _ M.size M.context may) each z code).weaken
  simp only [cut,cut_of,held,sep_emp]
  exact all_owned X _ ended

theorem by_continue (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : PromisesModel S outermost)
    (possible : ∀ P, Entails (S.observed P) (given (∃ π, P π) emp))
    (M : Meeting S) {Allowed : M.Ghost → Prop} {assigned : M.Ghost → Assigned}
    (z : M.Ghost) (code : HasValues A (assigned z)) (weakens : Weakens Γ (M.context z))
    (smaller : Shows Γ (fun _ => Allowed z))
    : Derivation X Γ (A,.about .to_go_on (.in_loop (cut_of X M Allowed assigned) s)) := by
  by_cases ok : Allowed z
  · apply by_weakening_to laws world promise _ weakens
    constructor
    intro ended
    refine ⟨⟨fun _ l knows _ => ?_⟩⟩
    apply Triple.ret (a := Sum.inl l)
    apply Entails.then' _ (arrive (cut_of X M Allowed assigned) z ok code knows)
    simp only [cut_of,held,sep_emp]
    exact all_owned X _ ended
  · exact by_unreachable possible fun π f => ok (smaller π f)

theorem by_join {statement : Statement} (M : Meeting S)
    (ways
      : Derivation X Γ
          (
            A,
            settled (.to_run statement)
              (.before_join
                (cut_of X M (fun _ => True) (fun z => locals_at X M z statement A)) s)
          ))
    (next : ∀ z, Past X (M.context z) (locals_at X M z statement A) s)
    : Before X Γ A statement s := by
  constructor
  intro ended
  constructor
  apply join_rule _ (ways.executes ended)
  intro z
  have more := (from_owned (next z)).it
  simp only [cut_of,held,sep_emp] at *
  exact more

theorem by_arrive (laws : Holders.Rules S) (world : S.logic.world = S.world)
    (promise : PromisesModel S outermost)
    (M : Meeting S) {assigned : M.Ghost → Assigned} (z : M.Ghost)
    (code : HasValues A (assigned z)) (weakens : Weakens Γ (M.context z))
    : Derivation X Γ
        (A,.about .to_go_on (.before_join (cut_of X M (fun _ => True) assigned) s)) := by
  apply by_weakening_to laws world promise _ weakens
  constructor
  intro ended
  refine ⟨⟨fun _ l knows _ => ?_⟩⟩
  apply Triple.ret (a := Sum.inl l)
  apply Entails.then' _ (arrive (cut_of X M (fun _ => True) assigned) z trivial code knows)
  simp only [cut_of,held,sep_emp]
  exact all_owned X _ ended

theorem typing_operand {Y : Activation D R} {L : Logic R} {Δ : Hypotheses R}
    {position : Position R} {c : Concrete} (source : Operand)
    (code : operand_in Y.frame A source = some (c,r))
    (next : HasType D c r → Proof L Y Δ (A,position))
    : Proof L Y Δ (A,position) :=
  ⟨⟨fun start l knows => (next (operand_reads knows source code).2).it.it start l knows⟩⟩

def bool_of : Value → Bool
  | .bool b => b
  | _ => false

theorem by_flag_test (code : operand_in X.frame A src = some (.scalar .bool,r))
    (yes : bool_of r = true → Past X Γ A (.before_body t s))
    (no : bool_of r = false → Past X Γ A (.before_body f s))
    : Before X Γ A (.cond src t f) s := by
  constructor
  intro ended
  apply typing_operand (Y := activation S X) src code
  intro typed
  obtain ⟨b,rfl⟩ := bool_of_type typed
  constructor
  apply branching (t := t) (f := f) (s := s) (X := activation S X) code
  cases b
  · exact (no rfl).executes ended
  · exact (yes rfl).executes ended

theorem scalar_fact (laws : Holders.Rules S) {ty : Ty}
    (top : IsOnTop Γ (Scalar ty) r v [])
    {g : Assigned × Position R}
    (next
      : Derivation X (with_fact (fun π => v π = scalar_model r) (with_operands [] Γ)) g)
    : Derivation X Γ g := by
  have told : Entails (operands S Γ.operands ∗ S.observed Γ.Facts)
      (emp ∗ S.observed (fun π => Γ.Facts π ∧ v π = scalar_model r)) := by
    rw [top,operands,operands,sep_emp,emp_sep]
    rintro u z ⟨a,d,j,⟨m,x,y,k,⟨eq,_⟩,same⟩,facts⟩
    change m = scalar_model r at eq
    subst m
    have has := (ends_as S v (fun _ => scalar_model r)).mono
      (fun _ => id) (R.comm k) same
    exact laws.both (p := Γ.Facts) (q := fun π => v π = scalar_model r)
      (r := fun π => Γ.Facts π ∧ v π = scalar_model r)
      (fun _ a d => ⟨a,d⟩) u z ⟨d,a,R.comm j,facts,has⟩
  apply going_on next
  intro ended
  apply frame (entails_refl _)
  apply frame (entails_refl _)
  simp only [besides_variables,held]
  rw [← sep_assoc (operands _ _) (S.observed _),← sep_assoc (operands _ _) (S.observed _)]
  exact frame told (entails_refl _)

theorem by_branch (laws : Holders.Rules S)
    (top : IsOnTop Γ (Scalar .bool) r v [])
    (code : operand_in X.frame A src = some (.scalar .bool,r))
    (yes
      : Past X (with_fact (fun π => v π = .number 1) (with_operands [] Γ)) A
          (.before_body t s))
    (no
      : Past X (with_fact (fun π => v π = .number 0) (with_operands [] Γ)) A
          (.before_body f s))
    : Before X Γ A (.cond src t f) s := by
  constructor
  intro ended
  apply typing_operand (Y := activation S X) src code
  intro typed
  obtain ⟨b,rfl⟩ := bool_of_type typed
  constructor
  apply branching (t := t) (f := f) (s := s) (X := activation S X) code
  cases b
  · exact (scalar_fact laws top no).executes ended
  · exact (scalar_fact laws top yes).executes ended

end Rattle.Typing.Rules
