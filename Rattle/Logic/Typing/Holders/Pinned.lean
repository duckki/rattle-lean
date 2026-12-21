-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/typing/src/Holders/Pinned.antt
-- Reference: rattle/logic/typing/src/Proofs/Holder.antt
module

public import Rattle.Logic.Typing.Holders.Shell

@[expose] public section
namespace Rattle.Typing.Holders
open Rattle.Assertions Rattle.Ownership

variable {R : Resources.{0}} {S : Setting R} {ϝ : Lifetime} {C : Cell R}
  {E : Atoms} {s : Scope} {L : Loans} {v : Later}

/-- A pinned field that has been dropped retains its storage. The exact
    guard prevents a join from inventing or forgetting this state. -/
def dropped_in_place : Loans :=
  with_marks {marks clean with may_be_broken := true, exact := ⟨false,some []⟩} clean

def pin_field_form (S : Setting R) (C : Cell R) (room : Assertion R) : Form C where
  State := Model ⊕ Later
  value
    | .inl m => fun _ => m
    | .inr w => w
  apart E s L
    | .inl m => given (has .a_guard (marks L) = false) ((leaf_form S C).apart E s L m)
    | .inr _ => given (has .a_break (marks L) = true ∧ has .a_guard (marks L) = true) room

variable (room : Assertion R)

private theorem still_there (g : has .a_guard (marks L) = false)
    : Entails (holding_apart S (leaf_form S C) E s L v)
        (holding_apart S (pin_field_form S C room) E s L v) := by
  rintro _ _ ⟨m,a,b,j,p,e⟩
  exact ⟨.inl m,a,b,j,⟨g,p⟩,e⟩

private theorem kept (settled : IsSettled L) (broken : has .a_break (marks L) = true)
    : has .a_guard (marks L) = false := by
  cases L with
  | only => contradiction
  | node m _ _ _ =>
      have h := settled.1
      change has .a_break m = true at broken
      simp [may_lack_value,broken] at h
      exact h.2

theorem pin_field (T : Rules S) (empty : C.empty = emp) (H : Holder S ϝ (leaf_form S C))
    : Holder S ϝ (pin_field_form S C room) := by
  let A := pin_field_form S C room
  constructor
  · exact H.discard
  · intro E F s L K z fit
    have guardEq : has .a_guard (marks L) = has .a_guard (marks K) :=
      congrArg Option.isSome (fit.at_path []).guard
    cases z with
    | inl m =>
        exact fun u r h => ⟨guardEq.symm.trans h.choose,H.weaken E F s L K m fit u r h.choose_spec⟩
    | inr _ =>
        exact fun _ _ h => ⟨⟨(fit.at_path []).broken h.choose.1,guardEq.symm.trans h.choose.2⟩,h.choose_spec⟩
  · intro E σ s L m use g ok
    exact finish (H.split E σ s L m use g ok) (still_there room (without_here g).1)
  · intro E σ s L z use free
    cases z with
    | inl m => exact from_fact fun _ => H.rejoin E σ s L m use free
    | inr _ =>
        exact from_fact fun h => False.elim (Bool.false_ne_true ((without_here free).2.2.2.1.symm.trans h.1))
  · intro _ _ _ _ _ _
    rw [empty]
    exact pure_step forget
  · intro E σ s L z use may
    cases z with
    | inl m =>
        exact from_fact
          fun _ =>
            finish (H.tidy E σ s L m use may)
              (still_there room (without_here may.unguarded).1)
    | inr w =>
        exact pure_step (state_at T A.value (A.apart {E with ended := []} s L) (.inr w))
  · intro E s L z intact
    cases z with
    | inl m => exact fun u r h => H.returns E s L m intact u r h.choose_spec
    | inr _ =>
        exact fun _ _ h => False.elim (Bool.false_ne_true ((without_here intact).2.1.symm.trans h.choose.1))
  · intro E σ s L z α may
    cases z with
    | inl m =>
        exact from_fact
          fun g =>
            finish (H.share E σ s L m α may) (frame (still_there room g) (entails_refl _))
    | inr _ =>
        obtain ⟨_,_,_,_,_,read,_⟩ := may
        exact from_fact
          fun h =>
            False.elim (Bool.false_ne_true ((without_here read).2.2.1.symm.trans h.1))
  · intro E σ s L z _ settled
    cases z with
    | inl m => exact pure_step ((state_at T A.value (A.apart E s L) (.inl m)).then'
        (add_right (valued_at T (fun _ => emp) m)))
    | inr _ =>
        exact from_fact fun h => False.elim (Bool.false_ne_true ((kept settled h.1).symm.trans h.2))

theorem as_dropped (T : Rules S)
    : Entails room (holding S (pin_field_form S C room) E s dropped_in_place v) := by
  intro u r h
  exact ⟨.in_parts (.inr v),r,R.unit,R.right_unit _,⟨⟨rfl,rfl⟩,h⟩,
    T.always (fun _ => rfl) u _ trivial⟩

theorem dropped_room (σ : Token) (present : IsPresent L)
    (dropped : has .a_guard (marks L) = true)
    : Steps S E σ (holding S (pin_field_form S C room) E s L v) room := by
  apply pure_step
  rintro u r ⟨z,x,y,j,h,_⟩
  apply room.mono (fun _ => id) j
  have guarded (g : IsUnguarded L) := Bool.false_ne_true ((without_here g).1.symm.trans dropped)
  cases z with
  | at_rest => exact (guarded h.choose).elim
  | on_loan => exact (guarded h.choose.1).elim
  | emptied => exact (Bool.false_ne_true (present.2.symm.trans h.choose)).elim
  | in_parts z =>
      cases z with
      | inl _ => exact (Bool.false_ne_true (h.choose.symm.trans dropped)).elim
      | inr _ => exact h.choose_spec

end Rattle.Typing.Holders
