-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/checker/src/Invariant.antt through Safe.
module

public import Rattle.Logic.Checker.State

@[expose] public section
namespace Rattle.Checker
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Typing
  Rattle.Sep.Statements
universe u
variable {D : Declarations} {R : Resources.{u}} {S : Setting R}

structure Around where
  slots : Variable → Pointer
  storages : List (Concrete × Pointer)

def addresses_of (slots : Variable → Pointer) (rs : List Resident) :=
  rs.map fun r => slots r.variable

def unscoped (slots : Variable → Pointer) : Around := ⟨slots, []⟩

def with_address (x : Option Variable) (p : Pointer) (around : Around) : Around :=
  match x with
  | none => around
  | some i => {around with slots := fun j => if j = i then p else around.slots j}

inductive Site where
  | at_pointer (p : Pointer)
  | in_value (v : Value)

def site_for (memory : Bool) (p : Pointer) (v : Value) : Site :=
  if memory then .at_pointer p else .in_value v

def ahead (n : Nat) (focus : Focus) (stack : Stack R) :=
  advance_by (n + 1) (.about focus stack)

def FlagsIn (P : Tables) (A : Assigned) (x : Variable) : Flags :=
  fun flag =>
    P.flag_owner flag.1 = some x
    → local_value A flag.1 = some (.scalar .bool, .bool flag.2)

abbrev Models := Variable → Model

structure World (S : Setting R) where
  atoms : Key → Nat
  variables : Variables S
  Facts : Ends → Prop
  models : Ends → Models
  assigned : Assigned

def Always (W : World S) (Goal : Ends → Models → Prop) :=
  ∀ π, W.Facts π → Goal π (W.models π)

variable (Z : Scene D S)

def moment_of (s : State) (around : Around) (W : World S) (args : List (Evaluated R))
    : Moment S where
  live := s.alive.map fun k => (k, atom_for Z W.atoms k)
  guards := s.guards
  frame := Z.frame s.residents (addresses_of around.slots s.residents)
  variables := W.variables
  operands := args
  Facts := W.Facts
  storages := around.storages

def context_of (s : State) (around : Around) (W : World S) (args : List (Evaluated R)) :=
  context_at Z (moment_of Z s around W args)

structure Seat (slot : Pointer) (A : Assigned) (x : Variable) (b : Binding) where
  value : Value
  «case» : Case
  listed : «case» ∈ b.cases
  «local»
    : has_a_local Z.tables b.is_in_memory b.kind.type = true
      → local_value A x = some (local_for Z b.is_in_memory slot b.kind.type value)
  flags : ∀ flag ∈ «case».flags, FlagsIn Z.tables A x flag
  damage : Loans
  ties : AreTied (FlagsIn Z.tables A x) damage «case».ties

def Keeps (s : State) (first second : Assigned) :=
  ∀ x,
    (is_bound s.variables x = true ∨ (Z.tables.flag_owner x).isSome = true)
    → local_value second x = local_value first x

def in_memory (T : TypeMeaning R) (κ : Regions) (p : Pointer) : Cell R where
  full m := T.place κ m p
  empty := T.room p
  lent α m := sep (T.shared κ α m p) (T.niche_readable α p)

def pinned_cell (T : TypeMeaning R) (κ : Regions) (p : Pointer) : Cell R where
  full m := T.pinned κ m p
  empty := emp
  lent α m := T.shared κ α m p

def value_cell (T : TypeMeaning R) (κ : Regions) (v : Value)
    (lent : Lifetime → Model → Assertion R)
    : Cell R :=
  ⟨fun m => T.own κ m v, emp, lent⟩

def ghost_cell (resource : Model → Assertion R) : Cell R :=
  ⟨resource, emp, fun _ _ => emp⟩

-- Inputs from the holder construction in Proofs/Planting. The type, site
-- and lifetime determine the cell for which a form must satisfy Holder.
structure Certified (S : Setting R) (ϝ : Lifetime) (cell : Cell R) where
  form : Form cell
  holder : Holder S ϝ form

def Certified.bare {ϝ : Lifetime} {cell : Cell R} (c : Certified S ϝ cell) : Bare S ϝ :=
  ⟨cell, c.form, c.holder⟩

structure HolderLaws where
  planted
    : ∀ (ϝ : Lifetime) (_depth type : Nat) (κ : Regions) (p : Pointer),
        Certified S ϝ (in_memory (Z.types type) κ p)
  pinned_bare
    : ∀ (ϝ : Lifetime) (type : Nat) (κ : Regions) (p : Pointer),
        Certified S ϝ (pinned_cell (Z.types type) κ p)
  local_tree
    : ∀ (ϝ : Lifetime) (type : Nat) (κ : Regions) (v : Value),
        Σ lent, Certified S ϝ (value_cell (Z.types type) κ v lent)
  ghost_holder
    : ∀ (ϝ : Lifetime) (type : Nat) (κ : Regions),
        (Z.tables.info type).has_mir = false
        → Holder S ϝ (leaf_form S (ghost_cell ((Z.types type).resource κ)))

variable {Z} (laws : HolderLaws Z)

def as_ghost (ϝ : Lifetime) (type : Nat) (κ : Regions)
    (h : (Z.tables.info type).has_mir = false)
    : Bare S ϝ :=
  let c := ghost_cell ((Z.types type).resource κ)
  ⟨c, leaf_form S c, laws.ghost_holder ϝ type κ h⟩

def bare_within (ϝ : Lifetime) (type : Nat) (κ : Regions) : Site → Bare S ϝ
  | .at_pointer p =>
      if has_places Z.tables true type then
        (laws.planted ϝ (Z.tables.longest_path + 2) type κ p).bare
      else
        (laws.pinned_bare ϝ type κ p).bare
  | .in_value v =>
      if h : (Z.tables.info type).has_mir = false then
        as_ghost laws ϝ type κ h
      else
        (laws.local_tree ϝ type κ v).2.bare

def bare_for (it : Kind) (κ : Regions) (site : Site) : Bare S (lifetime_in Z it κ) :=
  bare_within laws (lifetime_in Z it κ) it.type κ site

def holding_for (it : Kind) (κ : Regions) (site : Site) (L : Loans) (v : Later)
    : Holding S :=
  ⟨lifetime_in Z it κ, bare_for laws it κ site, L, v⟩

structure Seated (slot : Pointer) (atoms : Key → Nat) (A : Assigned)
    (found : Option (Holding S)) (v : Later) (x : Variable) (b : Binding) where
  seat : Seat Z slot A x b
  loans : Loans
  fits : ∀ E, Fits E loans E seat.case.loans
  within : Within loans seat.damage
  «is»
    : found
      = some
          (holding_for laws b.kind (lifetimes_of Z atoms b.kind.regions)
            (site_for b.is_in_memory slot seat.value) loans v)

def SeatedIn (around : Around) (W : World S) (x : Variable) (b : Binding) :=
  Seated laws (around.slots x) W.atoms W.assigned (variable_in S W.variables x)
    (fun π => W.models π x) x b

def Holds (s : State) (around : Around) (W : World S) :=
  ∀ x, is_bound s.variables x = true → SeatedIn laws around W x (binding_of s.variables x)

/-- The proof obligation at a checker position, for every realization of the state. -/
def Safe (s : State) (around : Around) (Goal : Ends → Models → Prop)
    (position : Position R)
    : Prop :=
  ∀ W : World S,
    Holds laws s around W
    → Always W Goal
    → Derivation Z.typing (context_of Z s around W []) (W.assigned, position)

end Rattle.Checker
