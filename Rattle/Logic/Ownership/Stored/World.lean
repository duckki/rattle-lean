-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/ownership/src/Stored/{Setting,World}.antt,
-- types/src/Stored/World.antt and specs/src/Contract.antt.
module

public import Rattle.Logic.Triples.State
public import Rattle.Logic.Triples.State.Ledger
public import Rattle.Logic.Ownership.Alive
public import Rattle.Logic.Typing.Holder

@[expose] public section
namespace Rattle.Ownership.Stored
open Rattle.Assertions Rattle.Triples.State Rattle.Machine
variable {C : Type} (interpret : C → Pred C)

def mean : Formula C → Pred C
  | .atom x => interpret x
  | .truth => emp
  | .both a b => sep (mean a) (mean b)
  | .either a b => either (mean a) (mean b)
  | .observed P => observed C P
  | .alive i q => atom_alive C i q
  | .some_model P => someA fun m => mean (P m)

def side (left : Bool) : Formula C → Formula C
  | .both a b => if left then a else b
  | other => if left then other else .truth

def listed_as (κ : Lifetime) (P : Formula C) (z : Site) :=
  entry C .loans z.index (κ,P,z)

def in_phase (C : Type) (z : Site) (x : Phase) := var C .phases z.state (.half .whole) x
def slot_key (C : Type) (i : Nat) := var C .phases i .whole (.closed (fun _ => false))

def ready (C : Type) : Phase → Pred C
  | .closed v => seen v
  | .open_by .. => never
  | .lent_on α v | .parked_on _ α v => sep (dead C α) (seen v)

def loan (κ : Lifetime) (P : Formula C) :=
  someA fun z => someA fun x => sep (sep (listed_as κ P z) (in_phase C z x)) (ready C x)

def lender_for (age : Nat) (κ : Lifetime) (P : Formula C) :=
  someA
    fun z : Site =>
      given (age ≤ z.age)
        (sep (listed_as κ P z) (sep (slot_key C z.right) (seen z.start)))

-- At the semantic interface a matching stored formula must be exhibited.
def lender (age : Nat) (κ : Lifetime) (P : Pred C) :=
  someA fun F => given (mean interpret F = P) (lender_for age κ F)

def side_key (C : Type) (z : Site) (left : Bool) :=
  named C .phases z.right
    fun _ k =>
      if left == (k == 0) then some (.whole,.closed (fun _ => false)) else none

inductive Bundle (C : Type) where
  | no_loans
  | one_side (left : Bool) (P : Formula C)
  | two_bundles (a b : Bundle C)

def rights (ok : Site → Prop) (κ : Lifetime) : Bundle C → Pred C
  | .no_loans => emp
  | .one_side b P =>
      someA
        fun α =>
          someA
            fun z =>
              given (α ⊑ κ ∧ ok z)
                (sep (listed_as α P z) (sep (side_key C z b) (seen z.start)))
  | .two_bundles a b => sep (rights ok κ a) (rights ok κ b)

def returned : Bundle C → Pred C
  | .no_loans => emp
  | .one_side b P => mean interpret (side b P)
  | .two_bundles a b => sep (returned a) (returned b)

def pending (ok : Site → Prop) (κ : Lifetime) (Q : Pred C) :=
  someA
    fun b => sep (rights ok κ b) (wand (sep (dead C κ) (returned interpret b)) (upd Q))

def eventually (age : Nat) := pending interpret (fun z => age ≤ z.age)

def Before (age index : Nat) (z : Site) :=
  age < z.age ∨ (age ≤ z.age ∧ z.index < index)

def token_alive (C : Type) := Typing.atoms_alive_with (atom_alive C)

def contents (κ : Lifetime) (P : Formula C) (z : Site) : Phase → Pred C
  | .closed _ => mean interpret P
  | .open_by τ _ => given (τ.lifetime ⊑ κ) (token_alive C τ.lifetime τ.portions)
  | .lent_on α _ =>
      given (α ⊑ κ) (pending interpret (Before z.age z.index) α (mean interpret P))
  | .parked_on y α _ =>
      someA
        fun F =>
          given
            (α ⊑ κ
              ∧ Entails (mean interpret F)
                  (pending interpret (Before z.age z.index) α (mean interpret P)))
            (sep (listed_as [] (.either .truth F) y) (mean interpret F))

def view_of : Phase → View
  | .closed v | .open_by _ v | .lent_on _ v | .parked_on _ _ v => v

def foreseen (C : Type) (κ : Lifetime) (z : Site) (v : View) :=
  someA fun m => given (Grows v (join z.start m)) (marked C κ m)

def deposit (κ : Lifetime) (P : Formula C) (z : Site) (x : Phase) :=
  sep (at_view (contents interpret κ P z x) (view_of x)) (foreseen C κ z (view_of x))

def left_over (κ : Lifetime) (P : Formula C) (z : Site) (b : Bool) :=
  either (side_key C z b)
    (someA
      fun v =>
        sep (at_view (mean interpret (side b P)) v) (foreseen C κ z v))

def recovered (κ : Lifetime) (P : Formula C) (z : Site) :=
  sep (someA (at_view (dead C κ)))
    (sep (left_over interpret κ P z true) (left_over interpret κ P z false))

def loan_slot (oldest : Nat) (_ : Nat) (l : Lifetime × Formula C × Site) :=
  let (κ,P,z) := l
  given (z.age ≤ oldest)
    (either
      (someA
        fun x =>
          sep (in_phase C z x) (deposit interpret κ P z x))
      (recovered interpret κ P z))

def unused_names (C : Type) (m : RunClaims) :=
  sep (someA (supply C .atoms true))
    (sep
      (sep (someA (supply C .notes (.value_is (.number 0))))
        (someA (unused C .predicates)))
      (sep (sep (someA (supply C .cells (.number 0))) (someA (unused C .algebras)))
        (sep (someA (supply C .phases (.closed (fun _ => false)))) (ledger C m))))

def loan_world (m : RunClaims) :=
  sep (unused_names C m)
    (someA fun age => someA (slots C .loans (loan_slot interpret age) emp))

def fraction_slot (_ : Nat) (f : Lifetime × (Share → Formula C) × View) :=
  at_view (someA fun q => loan f.1 (f.2.1 q)) f.2.2

def borrow_world (m : RunClaims) :=
  sep (loan_world interpret m) (someA (slots C .fractions fraction_slot emp))

def invariant_slot (_ : Nat) (e : Formula C × (View ⊕ (Lifetime × Nat))) : Pred C :=
  match e.2 with
  | .inl v => at_view (mean interpret e.1) v
  | .inr (α,i) =>
      let unseen :=
        someA fun z => someA fun v => sep (listed_as α e.1 z) (in_phase C z (.closed v))
      either (sep unseen (slot_key C i)) (slot_key C 0)

def world (m : RunClaims) (G : Pred C) :=
  sep (borrow_world interpret m)
    (someA (slots C .invariants (invariant_slot interpret) G))

-- A family of laws is represented by its graph of premise/conclusion pairs.
def law_slot (m : RunClaims) (_ : Nat) (laws : Formula C → Formula C → Prop) : Pred C :=
  let W := world interpret m emp
  given
    (∀ P Q,
      laws P Q → Entails (sep W (mean interpret P)) (upd (sep W (mean interpret Q))))
    emp

def law_slots (m : RunClaims) :=
  sep (someA (slots C .laws (law_slot interpret m) emp)) (slot_key C 0)

end Rattle.Ownership.Stored
