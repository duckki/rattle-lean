-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/specs/src/Contract.antt
-- Reference: rattle/logic/specs/src/Proofs/TypesStoredWorld.antt
-- Reference: rattle/logic/ownership/src/Stored/Setting.antt
module

public import Rattle.Logic.Ownership.Stored.World

@[expose] public section
namespace Rattle.Assertions.Objective
universe u
variable {R : Resources.{u}} {P Q : Assertion R}

theorem pair (hp : Objective P) (hq : Objective Q) : Objective (sep P Q) := by
  rintro v w _ ⟨a,b,j,ha,hb⟩
  exact ⟨a,b,j,hp v w _ ha,hq v w _ hb⟩

theorem some {A : Sort _} {K : A → Assertion R} (h : ∀ i, Objective (K i))
    : Objective (someA K) := by
  rintro v w _ ⟨i,hi⟩
  exact ⟨i,h i v w _ hi⟩

theorem eitherA (hp : Objective P) (hq : Objective Q) : Objective (either P Q) := by
  apply some
  intro b
  cases b
  · exact hq
  · exact hp

theorem each (n : Nat) {K : Nat → Assertion R} (h : ∀ i, Objective (K i))
    : Objective (Ghost.each_below n K) := by
  induction n with
  | zero => exact fun _ _ _ => id
  | succ _ ih => exact pair (h _) ih

theorem slots {F : Ghost.Schema} {i : F.Name} {B : Nat → F.Value i → Ghost.Pred F}
    (h : ∀ n x, Objective (B n x)) (k : Nat)
    : Objective (Ghost.slots i B emp k) := by
  apply pair (fun _ _ _ => id)
  intro v w r hw a _ s t j _
  have all := hw v (fun _ => id) s t j trivial
  exact each k (K := fun n => someA fun x => sep (Ghost.entry i n x) (B n x))
    (fun n => some fun x => pair (fun _ _ _ => id) (h n x)) v a t all

end Rattle.Assertions.Objective

namespace Rattle.Ownership.Stored
open Rattle.Assertions Rattle.Triples.State
open Rattle.Assertions.Objective

variable {C : Type} (interpret : C → Pred C)

theorem ledger_objective (C : Type) (m : RunClaims) : Objective (ledger C m) := by
  apply pair
  · apply Objective.some
    intro b
    have archive_ok (os : List Rattle.Triples.Obligation) : Objective (entries C os) := by
      induction os with
      | nil => exact fun _ _ _ => id
      | cons _ _ ih => exact pair (fun _ _ _ => id) ih
    have receipts_ok (os : List Rattle.Triples.Obligation)
        : Objective (receipts C os) := by
      induction os with
      | nil => exact fun _ _ _ => id
      | cons _ _ ih => exact pair (eitherA (fun _ _ _ => id) (fun _ _ _ => id)) ih
    exact pair (fun _ _ _ => id)
      (pair (fun _ _ _ => id)
        (pair (fun _ _ _ => id)
          (pair (fun _ _ _ => id)
            (pair (pair (fun _ _ _ => id) (archive_ok _)) (receipts_ok _)))))
  · have running_ok (q : Share) : Objective (running C m q) := by
      unfold running
      split <;> exact fun _ _ _ => id
    apply pair _ (eitherA (fun _ _ _ => id) (pair (fun _ _ _ => id) (running_ok _)))
    apply Objective.some
    intro stakes
    apply pair (fun _ _ _ => id)
    apply Objective.some
    intro n
    apply Objective.some
    intro _
    apply pair _ (fun _ _ _ => id)
    apply each
    intro i
    cases stakes i with
    | held q => exact running_ok q
    | _ => exact fun _ _ _ => id

theorem loan_world_objective (m : RunClaims) : Objective (loan_world interpret m) := by
  apply pair
  · exact pair (fun _ _ _ => id) (pair (fun _ _ _ => id) (pair (fun _ _ _ => id)
      (pair (fun _ _ _ => id) (ledger_objective C m))))
  · apply Objective.some
    intro age
    apply Objective.some
    apply Objective.slots
    rintro i ⟨κ,P,z⟩
    apply Objective.some
    intro _
    apply eitherA (fun _ _ _ => id)
    exact pair (fun _ _ _ => id)
      (pair (eitherA (fun _ _ _ => id) (fun _ _ _ => id))
        (eitherA (fun _ _ _ => id) (fun _ _ _ => id)))

theorem world_objective (m : RunClaims) : Objective (world interpret m emp) := by
  apply pair
  · apply pair
    · exact loan_world_objective interpret m
    · apply Objective.some
      apply Objective.slots
      exact fun _ _ _ _ _ => id
  · apply Objective.some
    apply Objective.slots
    rintro _ ⟨P,v | ⟨α,i⟩⟩
    · exact fun _ _ _ => id
    · exact eitherA (fun _ _ _ => id) (fun _ _ _ => id)

theorem laws_objective (m : RunClaims) : Objective (law_slots interpret m) := by
  apply pair _ (fun _ _ _ => id)
  apply Objective.some
  apply Objective.slots
  exact fun _ _ _ _ _ => id

-- From ownership/src/Stored/Setting.antt. A registered fraction of
-- the atom's token witnesses a dynamic lifetime inclusion.
def share_of : Share → Portion → Portion
  | .whole, q => q
  | .half r, q => half_portion (share_of r q)

def fractured_loan (C : Type) (α : Lifetime) (F : Share → Formula C) :=
  someA fun i => someA fun v => sep (entry C .fractions i (α,F,v)) (seen v)

def propped (C : Type) (κ : Lifetime) (a : Nat) :=
  someA
    fun α =>
      someA fun q => given (κ ⊑ α) (fractured_loan C α fun r => .alive a (share_of r q))

def setting (D : Language.Declarations) (m : RunClaims) (contracts : Contracts C)
    : Typing.Setting (space C) where
  logic :=
    logic C D m contracts (world interpret m emp) (law_slots interpret m)
      (pair (world_objective interpret m) (laws_objective interpret m))
  atom_alive := atom_alive C
  dead := dead C
  observed := observed C
  lender := lender interpret
  eventually := eventually interpret
  world := world interpret m emp
  stack_allocation := allocation C .stack
  propped := propped C

end Rattle.Ownership.Stored
