-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/checker/src/Steps.antt
-- Reference: rattle/logic/checker/src/Tables.antt
-- Reference: rattle/logic/checker/src/Meaning.antt
-- Reference: rattle/logic/checker/src/Meaning/Keys.antt
-- Reference: rattle/logic/checker/src/Proofs/Paths/Footprints.antt
-- Reference: rattle/logic/checker/src/Proofs/Paths/Ties.antt
module

public import Rattle.Logic.Typing.Context

@[expose] public section
namespace Rattle.Checker
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Typing
  Rattle.Sep.Statements
universe u

abbrev Variable := Nat
abbrev Region := List Key

structure Kind where
  type : Nat
  regions : List Region

structure Tie where
  flag : Nat
  excluded : List Nat
  damage : Loans

structure Case where
  flags : List (Nat × Bool)
  ties : List Tie
  loans : Loans

structure Binding where
  kind : Kind
  is_in_memory : Bool
  cases : List Case

inductive Housing where
  | in_slot (slot : Nat)
  | passed_in

structure Resident where
  «variable» : Variable
  type : Nat
  housing : Housing

-- Only lookup is observable here. As with local_value, the first match wins.
abbrev Bindings := List (Variable × Binding)
def is_bound (bs : Bindings) (x : Variable) := (bs.lookup x).isSome
def binding_of (bs : Bindings) (x : Variable) := (bs.lookup x).getD ⟨⟨0, []⟩, false, []⟩

structure State where
  alive : List Key
  variables : Bindings
  guards : List (List Key)
  residents : List Resident
  step_number : Nat

structure Within (L K : Loans) : Prop where
  at_path
    : ∀ path,
        (has .a_move (marks_at path L) = true → has .a_move (marks_at path K) = true)
        ∧ (has .a_break (marks_at path L) = true → has .a_break (marks_at path K) = true)

abbrev Flags := Nat × Bool → Prop

def IsTied (Has : Flags) (damage : Loans) (t : Tie) :=
  Has (t.flag, false)
  ∨ (Has (t.flag, true) ∧ Within damage t.damage ∧ ∀ flag ∈ t.excluded, Has (flag, false))

def AreTied (Has : Flags) (damage : Loans) (ts : List Tie) :=
  ∀ t ∈ ts, IsTied Has damage t

-- Projection of the checker tables read by Invariant.Safe.
structure TypeInfo where
  has_mir : Bool
  is_pinned : Bool
  entered : List Nat

structure Tables where
  info : Nat → TypeInfo
  flag_owner : Nat → Option Variable
  most_guards : Nat
  lifetime_count : Nat
  fixed_keys : List Key
  dangling : List Key
  first_retired_key : Key
  longest_path : Nat

def has_a_local (P : Tables) (memory : Bool) (ty : Nat) := memory || (P.info ty).has_mir

def has_places (P : Tables) (memory : Bool) (ty : Nat) :=
  if memory then !(P.info ty).is_pinned else (P.info ty).has_mir

def region_for (rs : List Region) : Nat → Region
  | 0 => []
  | i + 1 => rs[i]?.getD []

def entered_positions (P : Tables) (it : Kind) :=
  (P.info it.type).entered.filter
    fun i =>
      !((region_for it.regions i).any
          fun k => P.first_retired_key ≤ k || P.dangling.contains k)

def lifetime_for (κ : Regions) : Nat → Lifetime
  | 0 => []
  | i + 1 => κ i

variable {D : Declarations} {R : Resources.{u}} {S : Setting R}

-- Interpretations of the ownership formulas used by the four kinds of cell.
structure TypeMeaning (R : Resources) where
  concrete : Concrete
  resource : Regions → Model → Assertion R
  own : Regions → Model → Value → Assertion R
  place : Regions → Model → Pointer → Assertion R
  pinned : Regions → Model → Pointer → Assertion R
  shared : Regions → Lifetime → Model → Pointer → Assertion R
  room : Pointer → Assertion R
  niche_readable : Lifetime → Pointer → Assertion R

structure Scene (D : Declarations) (S : Setting R) where
  target : S.logic.target = D.target
  tables : Tables
  types : Nat → TypeMeaning R
  typing : Typing D R
  parameters : Regions
  fixed_atoms : Key → Nat
  token : Token
  others : Hypotheses R
  frame : List Resident → List Pointer → Option (Assertion R)
  stack : Stack R

variable (Z : Scene D S)

def atom_for (atoms : Key → Nat) (key : Key) :=
  if key ∈ Z.tables.fixed_keys then Z.fixed_atoms key else atoms key

def key_lifetime (atoms : Key → Nat) (key : Key) : Lifetime :=
  if key ≤ Z.tables.lifetime_count then
    lifetime_for Z.parameters key
  else
    [atom_for Z atoms key]

def lifetimes_of (atoms : Key → Nat) (regions : List Region) : Regions :=
  fun i => (regions[i]?.getD []).flatMap (key_lifetime Z atoms)

def lifetime_in (it : Kind) (κ : Regions) : Lifetime :=
  (entered_positions Z.tables it).flatMap (lifetime_for κ)

def local_for (memory : Bool) (p : Pointer) (ty : Nat) (v : Value) : Typed :=
  if memory then (.scalar .non_null, .ptr p) else ((Z.types ty).concrete, v)

structure Moment (S : Setting R) where
  live : List Live
  variables : Variables S
  operands : List (Evaluated R)
  Facts : Ends → Prop
  storages : List (Concrete × Pointer)
  guards : List (List Key)
  frame : Option (Assertion R)

def context_at (now : Moment S) : Context S where
  token := Z.token
  live := now.live
  variables := now.variables
  operands := now.operands
  Facts := now.Facts
  others :=
    now.storages.map
      (fun (c,p) => ("storage", S.stack_allocation p (layout_for D c).size))
    ++ match now.frame with
        | none => Z.others
        | some a => ("frame", a) :: Z.others
  guards := now.guards
  most_guards := Z.tables.most_guards

end Rattle.Checker
