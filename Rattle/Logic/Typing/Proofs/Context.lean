-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From typing/src/{Context,Proofs/Context,Values}.antt.
module

public import Rattle.Logic.Sep.Statements.Steps
public import Rattle.Logic.Typing.Context
public import Rattle.Logic.Typing.Holders.Rules

@[expose] public section
namespace Rattle.Typing
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}
  {X : Typing D R} {Γ Δ : Context S} {g : Assigned × Position R}

-- Keep the position abstract while projecting the proof. Otherwise
-- unification may try to normalize all 32 advances of a symbolic stack.
theorem Derivation.executes {A : Assigned} {p : Position R}
    (h : Derivation X Γ (A,p)) (ended : List Nat)
    : Executes S.logic (activation S X) (held (hypotheses X Γ ended)) A p :=
  (h.it ended).it

theorem going_on (next : Derivation X Δ g)
    (pre : ∀ ended, Entails (held (hypotheses X Γ ended)) (held (hypotheses X Δ ended)))
    : Derivation X Γ g :=
  ⟨fun ended => ⟨(next.it ended).it.weaken (pre ended)⟩⟩

theorem variable_out (E : Atoms) (x : Nat) (vs : Variables S) {h : Holding S}
    (found : variable_in S vs x = some h)
    : Entails (variables S E vs)
        (held_variable S E outermost h ∗ variables S E (all_but x vs)) := by
  induction vs with
  | nil => contradiction
  | cons y rest ih =>
      rcases y with ⟨y,b⟩
      cases he : x == y <;> simp [variable_in,List.lookup,he] at found
      · simp only [variables,all_but,he,Bool.false_eq_true,ite_false]
        exact (frame (entails_refl _) (ih found)).then' (Holders.same (by ac_rfl))
      · subst h
        simp only [variables,all_but,he,ite_true]
        exact entails_refl _

theorem variable_dropped (E : Atoms) (x : Nat) (vs : Variables S)
    : Entails (variables S E vs) (variables S E (all_but x vs)) := by
  induction vs with
  | nil => exact entails_refl _
  | cons y rest ih =>
      rcases y with ⟨y,b⟩
      rw [variables,all_but]
      split
      · rw [sep_comm]; exact discard
      · exact frame (entails_refl _) ih

-- A stored promise can depend on outstanding loans. Changing a
-- future value uses their eventual returns, even before the value is known.
def PromisesModel (S : Setting R) (scope : Scope) : Prop :=
  ∀ {E σ} (v : Later),
    Steps S E σ (S.eventually scope.age scope.bound (has_model S v))
      (S.lender scope.age scope.bound (has_model S v))

-- Split only a promise for the two specified models. A lender in general
-- cannot be copied.
def SplitsModel (S : Setting R) (scope : Scope) : Prop :=
  ∀ {E σ} (v w : Later),
    Steps S E σ
      (S.eventually scope.age scope.bound (has_model S v ∗ has_model S w))
      (S.eventually scope.age scope.bound (has_model S v)
        ∗ S.eventually scope.age scope.bound (has_model S w))

theorem foreseen_twice {E : Atoms} {σ : Token} {scope : Scope} (laws : Holders.Rules S)
    (promise : PromisesModel S scope) (split : SplitsModel S scope) (v : Later)
    : Steps S E σ (foreseen S scope v) (foreseen S scope v ∗ foreseen S scope v) := by
  have tells : Entails (has_model S v) (has_model S v ∗ has_model S v) := by
    rintro u r ⟨m,h⟩
    simp only [emp_sep] at h
    obtain ⟨a,b,k,x,y⟩ := laws.copy _ u r h
    exact ⟨a,b,k,⟨m,by simp only [emp_sep]; exact x⟩,⟨m,by simp only [emp_sep]; exact y⟩⟩
  apply Holders.cases_step
  intro f
  apply Holders.cases_step
  intro note
  have both := (laws.waits (age := scope.age) (κ := scope.bound) (fun _ => id)).then'
    (Holders.map_later laws tells)
  apply Holders.then_step (Holders.pure_step (frame (laws.copy _) both))
  apply Holders.then_step
    (Holders.on_each (Holders.pure_step (entails_refl _)) (split v v))
  apply Holders.finish (Holders.on_each (Holders.pure_step (entails_refl _))
    (Holders.on_each (promise v) (promise v)))
  have pack : Entails (ends_as S v f ∗ S.lender scope.age scope.bound (has_model S v))
      (foreseen S scope v) := fun _ _ h => ⟨f,note,h⟩
  exact Holders.interchange.then' (frame pack pack)

private theorem combine_notes {floor : Nat} {v w : Later} (put : Model → Model → Model)
    (a : IsNote floor v) (b : IsNote floor w)
    : IsNote floor (fun π => put (v π) (w π)) := by
  obtain ⟨xs,f,hx,reads⟩ := a
  obtain ⟨ys,g,hy,more⟩ := b
  refine ⟨xs ++ ys,fun zs => put (f (zs.take xs.length)) (g (zs.drop xs.length)),?_,?_⟩
  · intro π
    simp only [hx,hy,List.map_append]
    have len : xs.length = (xs.map π).length := (List.length_map π).symm
    rw [len,List.take_left,List.drop_left]
  · intro π ρ same
    simp only [reads π ρ same,more π ρ same]

theorem foreseen_both {E : Atoms} {σ : Token} {scope : Scope} (laws : Holders.Rules S)
    (promise : PromisesModel S scope) (put : Model → Model → Model) (v w : Later)
    : Steps S E σ (foreseen S scope v ∗ foreseen S scope w)
        (foreseen S scope (fun π => put (v π) (w π))) := by
  let combined := fun a b : Later => fun π => put (a π) (b π)
  have eq (a b : Later) : Entails (ends_as S v a ∗ ends_as S w b)
      (ends_as S (combined v w) (combined a b)) :=
    laws.both fun π x y => (congrArg (fun n => put n (w π)) x).trans (congrArg (put (a π)) y)
  have models : Entails (has_model S v ∗ has_model S w) (has_model S (combined v w)) := by
    rintro u r ⟨i,j,k,⟨a,x⟩,b,y⟩
    simp only [emp_sep] at x y
    refine ⟨put a b,?_⟩
    simp only [emp_sep]
    exact eq (fun _ => a) (fun _ => b) u r ⟨i,j,k,x,y⟩
  have collect := (frame (laws.waits (age := scope.age) (κ := scope.bound) (fun _ => id))
    (laws.waits (fun _ => id))).then' (laws.later models)
  apply Holders.cases_left
  intro a
  apply Holders.cases_left
  intro ha
  rw [sep_comm]
  apply Holders.cases_left
  intro b
  apply Holders.cases_left
  intro hb
  rw [sep_comm]
  apply Holders.then_step (Holders.pure_step
    (Holders.interchange.then' (frame (eq a b) collect)))
  apply Holders.finish (Holders.on_each (Holders.pure_step (entails_refl _))
    (promise (combined v w)))
  exact fun _ _ h => ⟨combined a b,combine_notes put ha hb,h⟩

theorem foreseen_as {E : Atoms} {σ : Token} {scope : Scope} (laws : Holders.Rules S)
    (promise : PromisesModel S scope) (v w : Later)
    : Steps S E σ (foreseen S scope w ∗ ends_as S v w) (foreseen S scope v) := by
  apply Holders.cases_left
  intro f
  apply Holders.cases_left
  intro note
  have copy : Entails (ends_as S v w) (ends_as S v w ∗ ends_as S v w) := laws.copy _
  have combine : Entails (ends_as S w f ∗ ends_as S v w) (ends_as S v f) :=
    laws.both fun _ x y => y.trans x
  have retell : Entails (S.lender scope.age scope.bound (has_model S w) ∗ ends_as S v w)
      (S.eventually scope.age scope.bound (has_model S v)) :=
    (frame (laws.waits (fun _ => id)) (entails_refl _)).then'
      (Holders.later_frame laws (scope := scope) (Holders.valued_as laws (fun _ => emp) v w))
  apply Holders.then_step (Holders.pure_step ((frame (entails_refl _) copy).then'
    (Holders.interchange.then' (frame combine retell))))
  apply Holders.finish (Holders.on_each (Holders.pure_step (entails_refl _)) (promise v))
  exact fun _ _ a => ⟨f,note,a⟩

theorem held_as {E : Atoms} {σ : Token} {scope : Scope} (laws : Holders.Rules S)
    (promise : PromisesModel S scope) (h : Holding S) (v : Later)
    : Steps S E σ (held_variable S E scope h ∗ ends_as S v h.value)
        (held_variable S E scope {h with value := v}) := by
  have copy := laws.copy (fun π => v π = h.value π)
  apply Holders.then_step (Holders.pure_step ((frame (entails_refl _) copy).then' Holders.interchange))
  exact Holders.on_each (Holders.pure_step (Holders.state_as laws (stance_value h.bare.form)
    (stance S h.bare.form E scope h.loans) v h.value)) (foreseen_as laws promise v h.value)

def with_loans (f : Loans → Loans) (vs : Variables S) : Variables S :=
  vs.map fun (x,h) => (x,{h with loans := f h.loans})

theorem held_weaken {E F : Atoms} {K : Loans} (scope : Scope) (h : Holding S)
    (fits : Fits E h.loans F K)
    : Entails (held_variable S E scope h) (held_variable S F scope {h with loans := K}) :=
  frame (Holders.weaken h.bare.holder fits) (entails_refl _)

theorem variables_weaken {E F : Atoms} (f : Loans → Loans) (vs : Variables S)
    (fits : ∀ L, Fits E L F (f L))
    : Entails (variables S E vs) (variables S F (with_loans f vs)) := by
  induction vs with
  | nil => exact entails_refl _
  | cons x rest ih => exact frame (held_weaken _ _ (fits _)) ih

-- The token in a context is shared between tools and reserves. For an
-- arbitrary token the input portions need not be powers of a single share.
def Combines (S : Setting R) : Prop :=
  ∀ a q,
    Entails (S.atom_alive a (half_portion q) ∗ S.atom_alive a (half_portion q))
      (S.atom_alive a q)

theorem whole_token (merge : Combines S) (τ : Token)
    : Entails (alive S (halved τ) ∗ alive S (halved τ)) (alive S τ) := by
  rcases τ with ⟨α,q⟩
  induction α generalizing q with
  | nil => exact Holders.forget
  | cons a rest ih =>
      exact Holders.interchange.then' (frame (merge a (q 0)) (ih fun i => q (i + 1)))

end Rattle.Typing
