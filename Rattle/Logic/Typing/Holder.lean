-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/typing/src/{Values,Holder,Skeleton,Holders/Shell}.antt.
module

public import Rattle.Logic.Typing.Fits
public import Rattle.Logic.Sep.Statements.Control

@[expose] public section
namespace Rattle.Typing
open Rattle.Assertions Rattle.Ownership Rattle.Language Rattle.Triples
universe u

-- Formulas here are represented by their meanings in the resource model.
structure Setting (R : Resources.{u}) where
  logic : Logic R
  atom_alive : Nat → Portion → Assertion R
  dead : Lifetime → Assertion R
  observed : (Ends → Prop) → Assertion R
  lender : Nat → Lifetime → Assertion R → Assertion R
  eventually : Nat → Lifetime → Assertion R → Assertion R
  world : Assertion R
  stack_allocation : Pointer → Nat → Assertion R
  -- A fraction of the atom is on loan for the lifetime. Settings
  -- without fractional loans only admit static inclusions.
  propped : Lifetime → Nat → Assertion R := fun _ _ => never

variable {R : Resources.{u}} (S : Setting R)

def atoms_alive_with (atom : Nat → Portion → Assertion R)
    : Lifetime → (Nat → Portion) → Assertion R
  | [], _ => emp
  | a :: rest, q => sep (atom a (q 0)) (atoms_alive_with atom rest fun i => q (i + 1))

def atoms_alive := atoms_alive_with S.atom_alive

def alive (t : Token) := atoms_alive S t.lifetime t.portions

def all_dead : List Nat → Assertion R
  | [] => emp
  | a :: rest => sep (S.dead [a]) (all_dead rest)

def tools (E : Atoms) (σ : Token) := sep (alive S σ) (all_dead S E.ended)

def Steps (E : Atoms) (σ : Token) (P Q : Assertion R) :=
  let W := sep S.world (tools S E σ)
  Entails (sep W P) (upd (sep W Q))

abbrev Later := Ends → Model

structure Scope where
  bound : Lifetime
  age : Nat
  floor : Nat

def ends_as (v w : Later) := S.observed fun π => v π = w π

def valued (P : Model → Assertion R) (v : Later) :=
  someA fun m => sep (P m) (ends_as S v fun _ => m)

def has_model := valued S fun _ => emp

def IsNote (floor : Nat) (f : Later) : Prop :=
  ∃ (names : List Nat) (combine : List Model → Model),
    (∀ π : Ends, f π = combine (names.map π))
    ∧ ∀ π π' : Ends, (∀ δ, floor < δ → π δ = π' δ) → f π = f π'

def foreseen (scope : Scope) (v : Later) :=
  someA
    fun f =>
      given (IsNote scope.floor f)
        (sep (ends_as S v f) (S.lender scope.age scope.bound (has_model S v)))

structure Cell (R : Resources) where
  full : Model → Assertion R
  empty : Assertion R
  lent : Lifetime → Model → Assertion R

structure Form (_ : Cell R) where
  State : Type
  value : State → Later
  apart : Atoms → Scope → Loans → State → Assertion R

inductive Stance (State : Type) where
  | at_rest (m : Model)
  | on_loan (α : Lifetime) (v : Later)
  | emptied (v : Later)
  | in_parts (z : State)

variable {C : Cell R} (form : Form C)

def stance_value : Stance form.State → Later
  | .at_rest m => fun _ => m
  | .on_loan _ v | .emptied v => v
  | .in_parts z => form.value z

def stance (E : Atoms) (scope : Scope) (L : Loans) : Stance form.State → Assertion R
  | .at_rest m => given (IsUnguarded L) (C.full m)
  | .on_loan α v =>
      given (IsUnguarded L ∧ α ⊑ scope.bound ∧ IsAmong E (marks L).writers α)
        (S.lender scope.age α (valued S C.full v))
  | .emptied _ => given (has .a_move (marks L) = true) C.empty
  | .in_parts z => form.apart E scope L z

def holding (E : Atoms) (scope : Scope) (L : Loans) (v : Later) :=
  someA fun z => sep (stance S form E scope L z) (ends_as S v (stance_value form z))

def holding_apart (E : Atoms) (scope : Scope) (L : Loans) (v : Later) :=
  someA fun z => sep (form.apart E scope L z) (ends_as S v (form.value z))

def MayShare (ϝ : Lifetime) (E : Atoms) (σ : Token) (scope : Scope) (L : Loans)
    (α : Lifetime)
    : Prop :=
  σ.lifetime ⊑ ϝ
  ∧ σ.lifetime ⊑ α
  ∧ α ⊑ scope.bound
  ∧ ∃ key, EndsBy E.live key α ∧ IsReadable L ∧ ∀ path, key ∈ (marks_at path L).readers

structure Holder (ϝ : Lifetime) {C : Cell R} (form : Form C) : Prop where
  discard : ∀ m, Entails (C.full m) C.empty
  weaken
    : ∀ E F scope L K z,
        Fits E L F K → Entails (form.apart E scope L z) (form.apart F scope K z)
  split
    : ∀ E (σ : Token) scope L m,
        σ.lifetime ⊑ ϝ
        → IsUnguarded L
        → IsIntact L
        → Steps S E σ (C.full m) (holding_apart S form E scope L fun _ => m)
  rejoin
    : ∀ E (σ : Token) scope L z,
        σ.lifetime ⊑ ϝ
        → IsFree L
        → Steps S E σ (form.apart E scope L z) (valued S C.full (form.value z))
  vacate : ∀ E σ scope L z, IsWritable L → Steps S E σ (form.apart E scope L z) C.empty
  tidy
    : ∀ E (σ : Token) scope L z,
        σ.lifetime ⊑ ϝ
        → MayTidy L
        → Steps S E σ (form.apart E scope L z)
            (holding_apart S form {E with ended := []} scope L (form.value z))
  returns
    : ∀ E scope L z,
        IsIntact L
        → Entails (form.apart E scope L z)
            (S.eventually scope.age scope.bound (valued S C.full (form.value z)))
  share
    : ∀ E σ scope L z α,
        MayShare ϝ E σ scope L α
        → Steps S E σ (form.apart E scope L z)
            (sep (holding_apart S form E scope L (form.value z))
              (valued S (C.lent α) (form.value z)))
  settle
    : ∀ E (σ : Token) scope L z,
        σ.lifetime ⊑ ϝ
        → IsSettled L
        → Steps S E σ (form.apart E scope L z)
            (sep (holding_apart S form E scope L (form.value z))
              (has_model S (form.value z)))

-- Skeleton.holder_of and Skeleton.undivided let us keep only the laws
-- when no proof rule needs to navigate the decomposition.
structure Bare (ϝ : Lifetime) where
  cell : Cell R
  form : Form cell
  holder : Holder S ϝ form

def portion_left (n : Nat) := halved_times n entire

def pledges (E : Atoms) (keys : List Key) (a : Nat) : Nat → Assertion R
  | 0 => emp
  | n + 1 =>
      sep
        (someA
          fun α =>
            given (IsAmong E keys α)
              (S.lender 0 α (S.atom_alive a (portion_left (n + 1)))))
        (pledges E keys a n)

def leaf_form (cell : Cell R) : Form cell where
  State := Model
  value m _ := m
  apart E scope L m :=
    let keys := (marks L).readers
    either (cell.full m)
      (someA
        fun a =>
          someA
            fun n =>
              someA
                fun α =>
                  given (IsAmong E keys α)
                    (sep (S.atom_alive a (portion_left n))
                      (sep (pledges S E keys a n)
                        (sep (cell.lent (a :: scope.bound) m)
                          (S.lender scope.age (a :: scope.bound) (cell.full m))))))

end Rattle.Typing
