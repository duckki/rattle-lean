-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From types/src/Stored/{World,Returns}.antt and specs/src/Proofs/TypesStoredWorld.antt.
-- The definition of eventually lives with pending in Ownership/Stored/World.
module

public import Rattle.Logic.Ownership.Agreement
public import Rattle.Logic.Assertions.Separation

@[expose] public section
namespace Rattle.Typing.Holders.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Ownership Rattle.Ownership.Stored
variable {C : Type} {P Q X : Pred C} {interpret : C → Pred C}
  {D : Language.Declarations} {m : RunClaims} {contracts : Contracts C}

local notation "S" => setting interpret D m contracts

variable {W : Pred C}

def Update (W P Q : Pred C) := Entails (W ∗ P) (upd (W ∗ Q))

theorem Update.pure (h : Entails P Q) : Update W P Q :=
  preserve (frame (entails_refl _) h)

theorem Update.map (h : Update W P Q) (f : Entails Q X) : Update W P X :=
  upd_then h (Update.pure f)

theorem Update.in_left (F : Pred C) (h : Update W P Q) : Update (W ∗ F) P Q := by
  unfold Update
  rw [sep_assoc,sep_comm F,← sep_assoc,sep_assoc W F,sep_comm F,← sep_assoc]
  exact upd_frame h

theorem on_loans (h : Update (loan_world interpret m) P Q)
    : Update (borrow_world interpret m) P Q :=
  h.in_left _

theorem on_borrows (G : Pred C) (h : Update (borrow_world interpret m) P Q)
    : Update (world interpret m G) P Q :=
  h.in_left _

theorem loan_step {E σ} (h : Update (loan_world interpret m) P Q) : Steps S E σ P Q :=
  (on_borrows emp (on_loans h)).in_left _

def whole_world (interpret : C → Pred C) (m : RunClaims) :=
  world interpret m emp ∗ law_slots interpret m

theorem on_invariants (h : Update (world interpret m emp) P Q)
    : Update (whole_world interpret m) P Q :=
  h.in_left _

theorem world_has_ledger (G : Pred C) : Entails (world interpret m G) (ledger C m) := by
  have last {A B : Pred C} : Entails (A ∗ B) B :=
    fun _ _ ⟨_,_,j,_,b⟩ => B.mono (fun _ => id) ((space C).comm j) b
  exact discard.then' (discard.then' (discard.then'
    (last.then' (last.then' (last.then' last)))))

private theorem slots_empty (i : Table) (B : Nat → payload C i → Pred C)
    : Entails (unused C i 0) (someA (slots C i B emp)) :=
  fun _ r h => ⟨0,r,_,(space C).right_unit _,h,fun _ _ _ _ _ _ => trivial⟩

theorem whole_world_starts
    : Entails
        (unused_names C m
          ∗ unused C .loans 0
          ∗ unused C .fractions 0
          ∗ unused C .invariants 0
          ∗ unused C .laws 0
          ∗ slot_key C 0)
        (whole_world interpret m) := by
  have loans : Entails (unused C .loans 0)
      (someA fun age => someA (slots C .loans (loan_slot interpret age) emp)) :=
    fun _ _ h => ⟨0,slots_empty _ _ _ _ h⟩
  rw [← sep_assoc,← sep_assoc,← sep_assoc]
  exact frame (frame (frame (frame (entails_refl _) loans) (slots_empty _ _)) (slots_empty _ _))
    (frame (slots_empty _ _) (entails_refl _))

end Rattle.Typing.Holders.Stored
