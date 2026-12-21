-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Proofs/Holder.antt
module

public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Typing.Holder

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Ownership
variable {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime} {σ : Token} {E F : Atoms}
  {scope : Scope} {L K : Loans} {C : Cell R} {A : Form C}
  {P Q X Y : Assertion R} {v w : Later}

-- Primitive rules of the ownership logic, independent of types and forms.
structure Rules (S : Setting R) : Prop where
  always : ∀ {p}, (∀ π, p π) → Entails emp (S.observed p)
  copy : ∀ p, Entails (S.observed p) (S.observed p ∗ S.observed p)
  both
    : ∀ {p q r},
        (∀ π, p π → q π → r π) → Entails (S.observed p ∗ S.observed q) (S.observed r)
  already : ∀ {age κ P}, Entails P (S.eventually age κ P)
  later
    : ∀ {age κ P Q X},
        Entails (P ∗ Q) X
        → Entails (S.eventually age κ P ∗ S.eventually age κ Q) (S.eventually age κ X)
  waits : ∀ {age α κ P}, α ⊑ κ → Entails (S.lender age α P) (S.eventually age κ P)
  reclaim
    : ∀ {E : Atoms} {σ a age α P},
        a ∈ E.ended → α ⊑ [a] → Steps S E σ (S.lender age α P) P

theorem same (e : P = Q) : Entails P Q := e ▸ entails_refl _
theorem forget : Entails P emp := fun _ _ _ => trivial

theorem pure_step (h : Entails P Q) : Steps S E σ P Q :=
  preserve (frame (entails_refl _) h)

theorem then_step (h : Steps S E σ P Q) (e : Steps S E σ Q X) : Steps S E σ P X :=
  upd_then h e

theorem finish (h : Steps S E σ P Q) (e : Entails Q X) : Steps S E σ P X :=
  then_step h (pure_step e)

theorem keep (h : Steps S E σ P Q) (X : Assertion R) : Steps S E σ (P ∗ X) (Q ∗ X) := by
  unfold Steps at *
  simp only at *
  rw [← sep_assoc (S.world ∗ tools S E σ),← sep_assoc (S.world ∗ tools S E σ) Q]
  exact upd_frame h

theorem on_each (h : Steps S E σ P Q) (g : Steps S E σ X Y)
    : Steps S E σ (P ∗ X) (Q ∗ Y) := by
  apply then_step (keep h _)
  rw [sep_comm Q,sep_comm Q]
  exact keep g _

theorem cases_left {B : Sort _} {T : B → Assertion R} (h : ∀ b, Steps S E σ (T b ∗ P) Q)
    : Steps S E σ (someA T ∗ P) Q := by
  rintro u r ⟨x,y,j,hx,a,b,k,⟨z,ha⟩,hb⟩
  exact h z u r ⟨x,y,j,hx,a,b,k,ha,hb⟩

theorem cases_step {B : Sort _} {T : B → Assertion R} (h : ∀ b, Steps S E σ (T b) Q)
    : Steps S E σ (someA T) Q := by
  rintro u r ⟨x,y,j,hx,z,hy⟩
  exact h z u r ⟨x,y,j,hx,hy⟩

theorem from_fact {p : Prop} (h : p → Steps S E σ P Q) : Steps S E σ (given p P) Q :=
  cases_step h

theorem interchange : Entails ((P ∗ Q) ∗ X ∗ Y) ((P ∗ X) ∗ Q ∗ Y) := same (by ac_rfl)

theorem add_right (h : Entails emp Q) : Entails P (P ∗ Q) :=
  (same (sep_emp _).symm).then' (frame (entails_refl _) h)

variable (T : Rules S)
include T

theorem observation {p q : Ends → Prop} (h : ∀ π, p π → q π)
    : Entails (S.observed p) (S.observed q) :=
  (T.copy p).then' (T.both fun π a _ => h π a)

theorem state_at {B : Type} (value : B → Later) (body : B → Assertion R) (b : B)
    : Entails (body b) (someA fun z => body z ∗ ends_as S (value b) (value z)) :=
  fun u r x => ⟨b,add_right (T.always (fun _ => rfl)) u r x⟩

theorem valued_at (V : Model → Assertion R) (m : Model)
    : Entails (V m) (valued S V (fun _ => m)) :=
  state_at T (fun m _ => m) V m

theorem state_as {B : Type} (value : B → Later) (body : B → Assertion R) (v w : Later)
    : Entails ((someA fun z => body z ∗ ends_as S w (value z)) ∗ ends_as S v w)
        (someA fun z => body z ∗ ends_as S v (value z)) := by
  rintro u r ⟨_,b,j,⟨z,x,y,k,h,e⟩,g⟩
  obtain ⟨s,l,m⟩ := R.assoc k j
  exact ⟨z,x,s,m,h,T.both (p := fun π => w π = value z π) (q := fun π => v π = w π)
    (r := fun π => v π = value z π) (fun _ a b => b.trans a) u s ⟨y,b,l,e,g⟩⟩

theorem valued_as (V : Model → Assertion R) (v w : Later)
    : Entails (valued S V w ∗ ends_as S v w) (valued S V v) :=
  state_as T (fun m _ => m) V v w

theorem later_frame {scope : Scope} (h : Entails (P ∗ Q) X)
    : Entails (S.eventually scope.age scope.bound P ∗ Q)
        (S.eventually scope.age scope.bound X) :=
  (frame (entails_refl _) T.already).then' (T.later h)

theorem map_later {age : Nat} {κ : Lifetime} (h : Entails P Q)
    : Entails (S.eventually age κ P) (S.eventually age κ Q) :=
  (add_right T.already).then' (T.later (discard.then' h))

omit T in
theorem fits_guard (fit : Fits E L F K) (free : IsUnguarded L) : IsUnguarded K := by
  constructor
  intro path sees
  have e := (free.at_path path sees).1
  change (marks_at path L).exact.guard.isSome = false at e
  rw [(fit.at_path path).guard] at e
  exact ⟨e,trivial⟩

omit T in
theorem weaken (h : Holder S ϝ A) (fit : Fits E L F K)
    : Entails (holding S A E scope L v) (holding S A F scope K v) := by
  rintro u r ⟨z,a,b,j,p,q⟩
  refine ⟨z,a,b,j,?_,q⟩
  cases z with
  | at_rest => exact ⟨fits_guard fit p.choose,p.choose_spec⟩
  | emptied => exact ⟨(fit.at_path []).moved p.choose,p.choose_spec⟩
  | in_parts => exact h.weaken _ _ _ _ _ _ fit _ _ p
  | on_loan =>
      obtain ⟨⟨g,le,o⟩,x⟩ := p
      exact ⟨⟨fits_guard fit g,le,(fit.at_path []).writers _ o⟩,x⟩

theorem full (A : Form C) (E : Atoms) (scope : Scope) (m : Model) (g : IsUnguarded L)
    : Entails (C.full m) (holding S A E scope L (fun _ => m)) := by
  intro u r hm
  exact ⟨.at_rest m,r,R.unit,R.right_unit _,⟨g,hm⟩,T.always (fun _ => rfl) u _ trivial⟩

omit T in
theorem parts : Entails (holding_apart S A E scope L v) (holding S A E scope L v) := by
  rintro _ _ ⟨z,h⟩
  exact ⟨.in_parts z,h⟩

theorem tidy (h : Holder S ϝ A) (use : σ.lifetime ⊑ ϝ) (may : MayTidy L)
    : Steps S E σ (holding S A E scope L v)
        (holding S A {E with ended := []} scope L v) := by
  let B := {E with ended := []}
  apply cases_step
  intro z
  apply finish _ (state_as T (stance_value A) (stance S A B scope L) v (stance_value A z))
  apply keep
  cases z with
  | at_rest m =>
      exact pure_step (state_at T (stance_value A) (stance S A B scope L) (.at_rest m))
  | emptied v =>
      exact pure_step (state_at T (stance_value A) (stance S A B scope L) (.emptied v))
  | in_parts z => exact finish (h.tidy _ _ _ _ _ use may) parts
  | on_loan α w =>
      apply from_fact
      rintro ⟨g,le,t⟩
      cases t with
      | still_out k mem e =>
          apply pure_step
          intro u r hp
          exact ⟨.on_loan α w,r,R.unit,R.right_unit _,⟨⟨g,le,.still_out k mem e⟩,hp⟩,
            T.always (fun _ => rfl) _ _ trivial⟩
      | expired a mem sub =>
          apply finish (T.reclaim mem sub)
          rintro u r ⟨m,x,y,j,hx,hy⟩
          exact ⟨.at_rest m,x,y,j,⟨g,hx⟩,hy⟩

theorem returns (h : Holder S ϝ A) (intact : IsIntact L)
    : Entails (holding S A E scope L v)
        (S.eventually scope.age scope.bound (valued S C.full v)) := by
  rintro u r ⟨z,x,y,j,hx,hy⟩
  refine later_frame T (scope := scope) (valued_as T C.full v (stance_value A z))
    u r ⟨x,y,j,?_,hy⟩
  cases z with
  | at_rest m => exact T.already _ _ (valued_at T C.full m u x hx.choose_spec)
  | on_loan =>
      obtain ⟨⟨_,le,_⟩,p⟩ := hx
      exact T.waits le u _ p
  | emptied =>
      have bad := hx.choose
      exact False.elim (Bool.false_ne_true ((intact.at_path [] trivial).1.symm.trans bad))
  | in_parts z => exact h.returns _ _ _ z intact u _ hx

theorem reclaim {age α keys} (none : (!List.isEmpty keys) = false)
    (among : IsAmong E keys α)
    : Steps S E σ (S.lender age α P) P := by
  cases among with
  | expired _ a sub => exact T.reclaim a sub
  | still_out k m _ => cases keys <;> simp_all

theorem vacate (h : Holder S ϝ A) (write : IsWritable L)
    : Steps S E σ (holding S A E scope L v) C.empty := by
  apply cases_step
  intro z
  apply then_step (pure_step discard)
  cases z with
  | at_rest m => exact from_fact fun _ => pure_step (h.discard m)
  | emptied => exact from_fact fun _ => pure_step (entails_refl _)
  | in_parts z => exact h.vacate _ _ _ _ z write
  | on_loan =>
      apply from_fact
      rintro ⟨_,_,a⟩
      apply finish (reclaim T (write.at_path [] trivial).1 a)
      rintro u r ⟨m,hp⟩
      exact h.discard m u r (discard u r hp)

-- When the writer is gone and the value hasn't moved, every stance
-- exposes either a full value or the type-specific decomposition.
theorem present (h : IsPresent L)
    (whole : ∀ m, IsUnguarded L → Steps S E σ (C.full m ∗ ends_as S v (fun _ => m)) P)
    (apart : ∀ z, Steps S E σ (A.apart E scope L z ∗ ends_as S v (A.value z)) P)
    : Steps S E σ (holding S A E scope L v) P := by
  apply cases_step
  intro z
  cases z with
  | at_rest m => exact cases_left (whole m)
  | in_parts z => exact apart z
  | emptied =>
      apply cases_left
      intro e
      exact False.elim (Bool.false_ne_true (h.2.symm.trans e))
  | on_loan α w =>
      apply cases_left
      rintro ⟨g,_,a⟩
      apply then_step (keep (reclaim T h.1 a) _)
      apply then_step (pure_step (valued_as T C.full v w))
      exact cases_step fun m => whole m g

theorem rejoin (h : Holder S ϝ A) (use : σ.lifetime ⊑ ϝ) (free : IsFree L)
    : Steps S E σ (holding S A E scope L v) (valued S C.full v) := by
  have z := free.at_path [] trivial
  apply present T ⟨z.1,z.2.2.1⟩
  · exact fun m _ => pure_step fun _ _ p => ⟨m,p⟩
  · exact fun a => finish (keep (h.rejoin _ _ _ _ a use free) _) (valued_as T _ _ _)

theorem back_with (V : Model → Assertion R) (v w : Later)
    : Entails ((holding_apart S A E scope L w ∗ valued S V w) ∗ ends_as S v w)
        (holding S A E scope L v ∗ valued S V v) :=
  (frame (entails_refl _) (T.copy _)).then'
    (interchange.then'
      (frame ((state_as T A.value (A.apart E scope L) v w).then' parts)
        (valued_as T V v w)))

theorem share {α} (h : Holder S ϝ A) (may : MayShare ϝ E σ scope L α)
    : Steps S E σ (holding S A E scope L v)
        (holding S A E scope L v ∗ valued S (C.lent α) v) := by
  obtain ⟨k,_,read,_⟩ := may.2.2.2
  have z := read.at_path [] trivial
  have intact : IsIntact L :=
    ⟨fun p s => (read.at_path p s).2⟩
  have piece (z) (v : Later) : Steps S E σ
      (A.apart E scope L z ∗ ends_as S v (A.value z))
      (holding S A E scope L v ∗ valued S (C.lent α) v) :=
    finish (keep (h.share E σ scope L z α may) _) (back_with T _ _ _)
  apply present T ⟨z.1,z.2.1⟩ _ (fun z => piece z v)
  intro m g
  apply then_step (keep (h.split _ _ _ _ m may.1 g intact) _)
  apply then_step (pure_step (state_as T A.value (A.apart E scope L) v (fun _ => m)))
  exact cases_step fun z => piece z v

omit T in
theorem settled_present (h : IsSettled L) : IsPresent L := by
  cases L with
  | only => exact ⟨rfl,rfl⟩
  | node m a b c =>
      have e := h.1
      simp only [may_lack_value,Bool.or_eq_false_iff] at e
      exact e.1

theorem settle (h : Holder S ϝ A) (use : σ.lifetime ⊑ ϝ) (s : IsSettled L)
    : Steps S E σ (holding S A E scope L v)
        (holding S A E scope L v ∗ has_model S v) := by
  apply present T (settled_present s)
  · intro m g
    apply pure_step
    rintro u r ⟨a,b,j,ha,hb⟩
    obtain ⟨x,y,l,hx,hy⟩ := T.copy _ u b hb
    obtain ⟨ax,k,t⟩ := R.assoc (R.comm l) (R.comm j)
    exact ⟨ax,y,R.comm t,⟨.at_rest m,a,x,R.comm k,⟨g,ha⟩,hx⟩,
      m,R.unit,y,R.comm (R.right_unit _),trivial,hy⟩
  · exact fun z => finish (keep (h.settle _ _ _ _ z use s) _) (back_with T _ _ _)

end Rattle.Typing.Holders
