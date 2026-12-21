-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Elements.antt
module

public import Rattle.Logic.Typing.Holders.Local

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Language Rattle.Ownership
variable {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime}
  {E F : Atoms} {σ : Token} {s : Scope} {L K : Loans}

def elements_cell (cell : Pointer → Cell R) : Nat → (Nat → Pointer) → Cell R
  | 0, _ => no_fields R
  | n + 1, p => pair_cell (cell (p 0)) (elements_cell cell n (fun i => p (i + 1)))

variable {cell : Pointer → Cell R}

-- Each element sees the same loans. The model is one prediction of
-- the entire sequence, with an observation for each pair and the end.
def felements (S : Setting R) (form : ∀ p, Form (cell p))
    : Nat → (Nat → Pointer) → Atoms → Scope → Loans → Later → Assertion R
  | 0, _, _, _, _, v => ends_as S v (fun _ => nil)
  | n + 1, p, E, s, L, v =>
      (holding S (form (p 0)) E s L (fun π => left_of (v π))
        ∗ felements S form n (fun i => p (i + 1)) E s L (fun π => right_of (v π)))
      ∗ S.observed (fun π => IsPair (v π))

abbrev elements (S : Setting R) (form : ∀ p, Form (cell p)) := felements S form

def elements_form (S : Setting R) (form : ∀ p, Form (cell p)) (n : Nat)
    (p : Nat → Pointer)
    : Form (elements_cell cell n p) :=
  ⟨Later,id,fun E s L => felements S form n p E s (below .left L)⟩

variable {form : ∀ p, Form (cell p)}

private theorem with_none (v : Later)
    : Entails (ends_as S v (fun _ => nil)) (valued S (fun m => given (m = nil) emp) v) :=
  fun _ r h => ⟨nil,R.unit,r,R.comm (R.right_unit _),⟨rfl,trivial⟩,h⟩

private theorem with_first (B : Rules S) (P Q : Model → Assertion R) (v : Later)
    : Entails
        ((valued S P (fun π => left_of (v π)) ∗ valued S Q (fun π => right_of (v π)))
          ∗ S.observed (fun π => IsPair (v π)))
        (valued S (fun m => given (IsPair m) (P (left_of m) ∗ Q (right_of m))) v) := by
  apply Entails.then' _ (valued_as B _ v (fun π => .pair (left_of (v π)) (right_of (v π))))
  exact frame (valued_pair B (fun π => left_of (v π),fun π => right_of (v π))
    (fun _ _ _ _ h => ⟨rfl,h⟩)) (entails_refl _)

variable (H : ∀ p, Holder S ϝ (form p))
include H

private theorem all_discarded (n : Nat) (p : Nat → Pointer) (m : Model)
    : Entails ((elements_cell cell n p).full m) (elements_cell cell n p).empty := by
  induction n generalizing p m with
  | zero => exact forget
  | succ n ih =>
      rintro u r ⟨_,h⟩
      exact frame ((H (p 0)).discard _) (ih _ _) u r h

private theorem all_weaken (n : Nat) (p : Nat → Pointer) (v : Later) (fit : Fits E L F K)
    : Entails (felements S form n p E s L v) (felements S form n p F s K v) := by
  induction n generalizing p v with
  | zero => exact entails_refl _
  | succ n ih =>
      exact frame (frame (weaken (H _) fit) (ih _ _)) (entails_refl _)

variable (B : Rules S)
include B

omit H in
private theorem all_split (n : Nat) (p : Nat → Pointer) (m : Model) (free : IsUnguarded L)
    : Entails ((elements_cell cell n p).full m)
        (felements S form n p E s L (fun _ => m)) := by
  induction n generalizing p m with
  | zero =>
      rintro u r ⟨h,_⟩
      exact B.always (fun _ => h) u r trivial
  | succ n ih =>
      rintro u r ⟨pair,h⟩
      exact ((frame (full B (form (p 0)) E s (left_of m) free) (ih _ _)).then'
        (add_right (B.always (fun _ => pair)))) u r h

private theorem all_return (n : Nat) (p : Nat → Pointer) (v : Later) (ok : IsIntact L)
    : Entails (felements S form n p E s L v)
        (S.eventually s.age s.bound (valued S (elements_cell cell n p).full v)) := by
  induction n generalizing p v with
  | zero => exact (with_none _).then' B.already
  | succ n ih =>
      apply Entails.then' _ (later_frame B (scope := s)
        (with_first B (cell (p 0)).full (elements_cell cell n (fun i => p (i+1))).full v))
      exact frame ((frame (returns B (H _) ok) (ih _ _)).then' (B.later (entails_refl _)))
        (entails_refl _)

private theorem all_rejoin (n : Nat) (p : Nat → Pointer) (v : Later)
    (use : σ.lifetime ⊑ ϝ) (free : IsFree L)
    : Steps S E σ (felements S form n p E s L v)
        (valued S (elements_cell cell n p).full v) := by
  induction n generalizing p v with
  | zero => exact pure_step (with_none _)
  | succ n ih =>
      exact finish (keep (on_each (rejoin B (H _) use free) (ih _ _)) _) (with_first B _ _ _)

private theorem all_tidy (n : Nat) (p : Nat → Pointer) (v : Later)
    (use : σ.lifetime ⊑ ϝ) (may : MayTidy L)
    : Steps S E σ (felements S form n p E s L v)
        (felements S form n p (without_ended E) s L v) := by
  induction n generalizing p v with
  | zero => exact pure_step (entails_refl _)
  | succ n ih => exact keep (on_each (tidy B (H _) use may) (ih _ _)) _

private theorem all_vacate (n : Nat) (p : Nat → Pointer) (v : Later)
    (write : IsWritable L)
    : Steps S E σ (felements S form n p E s L v) (elements_cell cell n p).empty := by
  induction n generalizing p v with
  | zero => exact pure_step forget
  | succ n ih =>
      exact then_step (pure_step discard) (on_each (vacate B (H _) write) (ih _ _))

private theorem all_share (n : Nat) (p : Nat → Pointer) (v : Later) {α : Lifetime}
    (may : MayShare ϝ E σ s L α)
    : Steps S E σ (felements S form n p E s L v)
        (felements S form n p E s L v
          ∗ valued S ((elements_cell cell n p).lent α) v) := by
  induction n generalizing p v with
  | zero => exact pure_step ((B.copy _).then' (frame (entails_refl _) (with_none _)))
  | succ n ih =>
      apply then_step (on_each (finish (on_each (share B (H (p 0)) may)
        (ih (fun i => p (i+1)) (fun π => right_of (v π)))) interchange) (pure_step (B.copy _)))
      exact pure_step (interchange.then' (frame (entails_refl _) (with_first B _ _ _)))

private theorem all_settle (n : Nat) (p : Nat → Pointer) (v : Later)
    (use : σ.lifetime ⊑ ϝ) (ok : IsSettled L)
    : Steps S E σ (felements S form n p E s L v)
        (felements S form n p E s L v ∗ has_model S v) := by
  induction n generalizing p v with
  | zero =>
      exact pure_step ((B.copy _).then' (frame (entails_refl _)
        (fun _ r h => ⟨nil,R.unit,r,R.comm (R.right_unit _),trivial,h⟩)))
  | succ n ih =>
      apply then_step (on_each (finish (on_each (settle B (H (p 0)) use ok)
        (ih (fun i => p (i+1)) (fun π => right_of (v π)))) interchange) (pure_step (B.copy _)))
      apply pure_step
      apply interchange.then'
      exact frame (entails_refl _) ((frame (model_pair B _ _) (entails_refl _)).then'
        (valued_as B _ v _))

theorem each_element (n : Nat) (p : Nat → Pointer)
    : Holder S ϝ (elements_form S form n p) := by
  let A := elements_form S form n p
  have pack E s L v := state_at B A.value (A.apart E s L) v
  constructor
  · exact all_discarded H n p
  · exact fun _ _ _ _ _ _ fit => all_weaken H n p _ (fit_below [true] fit)
  · exact fun E σ s L m _ free _ =>
      finish (pure_step (all_split B n p m (without_below [true] free))) (pack E s L (fun _ => m))
  · exact fun _ _ _ _ _ use free => all_rejoin H B n p _ use (without_below [true] free)
  · exact fun _ _ _ _ _ write => all_vacate H B n p _ (without_below [true] write)
  · exact fun _ _ _ _ _ use may =>
      finish (all_tidy H B n p _ use (tidy_below [true] may)) (pack _ _ _ _)
  · exact fun _ _ _ _ ok => all_return H B n p _ (without_below [true] ok)
  · exact fun _ _ _ _ _ _ may =>
      finish (all_share H B n p _ (share_below [true] may)) (frame (pack _ _ _ _) (entails_refl _))
  · exact fun _ _ _ _ _ use ok =>
      finish (all_settle H B n p _ use (settled_below [true] ok)) (frame (pack _ _ _ _) (entails_refl _))

omit H B in
private theorem assuming {P Q X : Assertion R} (h : Entails (P ∗ Q) X)
    : Entails P (wand Q X) := by
  intro u r a v grows b t j q
  exact h v t ⟨r,b,j,P.mono grows (R.right_unit _) a,q⟩

def other_elements (S : Setting R) (form : ∀ q, Form (cell q)) (E : Atoms) (s : Scope)
    (L : Loans) (n : Nat) (p : Nat → Pointer) (i : Nat) (v : Later) :=
  allA
    fun K =>
      allA
        fun w =>
          allA
            fun _ : Fits E L E K =>
              wand (holding S (form (p i)) E s K w)
                (elements S form n p E s K (fun π => with_field i (w π) (v π)))

theorem one_element (E : Atoms) (s : Scope) (L : Loans) (n : Nat)
    (p : Nat → Pointer) (i : Nat) (v : Later) (inside : i < n)
    : Entails (elements S form n p E s L v)
        (holding S (form (p i)) E s L (fun π => field_model i (v π))
          ∗ other_elements S form E s L n p i v
          ∗ S.observed (fun π => v π = with_field i (field_model i (v π)) (v π))) := by
  induction n generalizing p i v with
  | zero => omega
  | succ n ih =>
      let tail := fun i => p (i+1)
      let later := fun π => right_of (v π)
      let first := holding S (form (p 0)) E s L (fun π => left_of (v π))
      unfold elements
      rw [felements]
      cases i with
      | zero =>
          rw [sep_assoc]
          apply frame (entails_refl _)
          apply frame _ (entails_refl _)
          intro u r rest K w fit
          apply assuming _ u r rest
          unfold elements; rw [felements]
          exact (same (sep_comm _ _)).then' ((frame (entails_refl _)
            (all_weaken H n tail later fit)).then' (add_right (B.always (fun _ => rfl))))
      | succ i =>
          let elem := holding S (form (tail i)) E s L (fun π => field_model i (later π))
          let left := other_elements S form E s L n tail i later
          let sameRest := fun π => later π = with_field i (field_model i (later π)) (later π)
          have rebuild : Entails (first ∗ left)
              (other_elements S form E s L (n+1) p (i+1) v) := by
            intro u r h K w fit
            apply assuming _ u r h
            unfold elements; rw [sep_assoc,felements]
            have back : Entails left (wand (holding S (form (tail i)) E s K w)
                (felements S form n tail E s K (fun π => with_field i (w π) (later π)))) :=
              fun _ _ xs => xs _ _ fit
            exact (frame (weaken (H _) fit)
              ((frame back (entails_refl _)).then' apply_wand)).then'
                (add_right (B.always (fun _ => rfl)))
          apply Entails.then'
            (frame (frame (entails_refl _) (ih tail i later (by omega))) (entails_refl _))
          have eq : Entails (S.observed (fun π => IsPair (v π)) ∗ S.observed sameRest)
              (S.observed (fun π => v π = with_field (i+1) (field_model (i+1) (v π)) (v π))) :=
            B.both fun π pair e => pair.trans (congrArg (Model.pair (left_of (v π))) e)
          apply Entails.then' _ (frame (entails_refl elem) (frame rebuild eq))
          exact same (by unfold left elem first sameRest; ac_rfl)

omit H in
private theorem elements_as (n : Nat) (p : Nat → Pointer) (v w : Later)
    : Entails (felements S form n p E s L w ∗ ends_as S v w)
        (felements S form n p E s L v) := by
  induction n generalizing p v w with
  | zero => exact B.both fun _ a b => b.trans a
  | succ n ih =>
      let a := fun π => left_of (v π)
      let b := fun π => right_of (v π)
      let x := fun π => left_of (w π)
      let y := fun π => right_of (w π)
      let tail := fun i => p (i+1)
      have eq : Entails (ends_as S v w) ((ends_as S a x ∗ ends_as S b y) ∗ ends_as S v w) :=
        (B.copy _).then' (frame ((B.copy _).then' (frame
          (observation B (fun _ e => congrArg left_of e))
          (observation B (fun _ e => congrArg right_of e)))) (entails_refl _))
      rw [felements,felements]
      apply Entails.then' (frame (entails_refl _) eq)
      apply interchange.then'
      apply frame
      · exact interchange.then' (frame
          (state_as B (stance_value (form (p 0))) (stance S (form (p 0)) E s L) a x)
          (ih tail b y))
      · exact B.both fun _ pair e => e.symm ▸ pair

omit H in
theorem enter_elements (form : ∀ q, Form (cell q)) (n : Nat) (p : Nat → Pointer)
    (E : Atoms) (σ : Token) (s : Scope) (L : Loans) (v : Later) (ok : IsPresent L)
    : Steps S E σ (holding S (elements_form S form n p) E s L v)
        (elements S form n p E s (below .left L) v) := by
  apply present B ok
  · intro m free
    exact pure_step ((frame (all_split B n p m (without_below [true] free))
      (entails_refl _)).then' (elements_as B n p v (fun _ => m)))
  · exact fun w => pure_step (elements_as B n p v w)

end Rattle.Typing.Holders
