-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From types/src/Stored/Returns.antt.
module

public import Rattle.Logic.Typing.Holders.Stored.Returns

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X W : Pred C} {κ α : Lifetime} {interpret : C → Pred C}
  {D : Language.Declarations} {m : RunClaims} {contracts : Contracts C}

-- Temporarily remove a deposit from the table during recursive
-- recovery. The permanent entry pins down exactly which slot changes.
variable {t : Table} {B H : Nat → payload C t → Pred C} {i n : Nat} {x : payload C t}

private def row (B : Nat → payload C t → Pred C) (j : Nat) :=
  someA fun y => entry C t j y ∗ B j y

private def records (B : Nat → payload C t → Pred C) (n : Nat) :=
  Ghost.each_below n (row (t := t) B)

private theorem as_records (B : Nat → payload C t → Pred C) (n : Nat)
    : slots C t B emp n = unused C t n ∗ records (t := t) B n := by
  have e : ∀ P : Pred C, wand emp P = P := by
    intro P
    apply assertion_eq
    · exact fun v r h => h v (fun _ => id) _ r ((space C).right_unit r) trivial
    · exact fun _ _ h _ g _ _ j _ => P.mono g j h
  unfold slots Ghost.slots
  rw [e]
  rfl

private theorem replace (B H : Nat → payload C t → Pred C) (x : payload C t)
    : Entails ((row (t := t) B i ∗ entry C t i x) ∗ H i x)
        ((row (t := t) H i ∗ entry C t i x) ∗ B i x) := by
  rintro v r ⟨a,b,j,⟨c,d,k,⟨y,u,s,l,p,g⟩,h⟩,new⟩
  obtain ⟨_,eq,_⟩ := (k t i 0 0).sub ((p i 0 0).extend (l t i 0 0)) (h i 0 0)
  simp only [ite_true] at eq
  cases eq
  have swap : Entails (((entry C t i x ∗ B i x) ∗ entry C t i x) ∗ H i x)
      (((entry C t i x ∗ H i x) ∗ entry C t i x) ∗ B i x) := same (by ac_rfl)
  obtain ⟨u,s,o,⟨a,b,k,h,g⟩,f⟩ := swap v r ⟨_,_,j,⟨_,_,k,⟨_,_,l,p,g⟩,h⟩,new⟩
  exact ⟨u,s,o,⟨a,b,k,⟨x,h⟩,g⟩,f⟩

private theorem exchange (neq : ∀ j y, j ≠ i → B j y = H j y) (lt : i < n)
    : Entails ((records (t := t) B n ∗ entry C t i x) ∗ H i x)
        ((records (t := t) H n ∗ entry C t i x) ∗ B i x) := by
  induction n with
  | zero => omega
  | succ n ih =>
      change Entails (((row (t := t) B n ∗ records (t := t) B n) ∗ _) ∗ _)
        (((row (t := t) H n ∗ records (t := t) H n) ∗ _) ∗ _)
      by_cases e : n = i
      · subst n
        have recs (k : Nat) (le : k ≤ i)
            : records (t := t) B k = records (t := t) H k := by
          induction k with
          | zero => rfl
          | succ k ih =>
              change row (t := t) B k ∗ records (t := t) B k =
                row (t := t) H k ∗ records (t := t) H k
              rw [ih (by omega)]
              unfold row; simp [fun y => neq k y (by omega)]
        rw [recs i (by omega)]
        have h :=
          frame (replace (i := i) (t := t) B H x) (entails_refl (records (t := t) H i))
        exact (same (by ac_rfl)).then' (h.then' (same (by ac_rfl)))
      · have eq : row (t := t) B n = row (t := t) H n := by
          unfold row; simp [fun y => neq n y e]
        rw [eq]; simp only [sep_assoc (row (t := t) H n)]
        exact frame (entails_refl _) (ih (by omega))

theorem trade (neq : ∀ j y, j ≠ i → B j y = H j y)
    : Entails ((slots C t B emp n ∗ entry C t i x) ∗ H i x)
        ((slots C t H emp n ∗ entry C t i x) ∗ B i x) := by
  rw [as_records,as_records]; simp only [sep_assoc (unused C t n)]
  intro v r h
  have inspect : Entails (unused C t n ∗ (records (t := t) B n ∗ entry C t i x) ∗ H i x)
      (unused C t n ∗ entry C t i x) := by
    apply frame (entails_refl _)
    exact discard.then' ((same (sep_comm _ _)).then' discard)
  have lt := (Ghost.used (F := schema C) (i := t) v r (inspect v r h)).choose
  exact frame (entails_refl _) (exchange (t := t) neq lt) v r h

end Rattle.Typing.Holders.Stored
