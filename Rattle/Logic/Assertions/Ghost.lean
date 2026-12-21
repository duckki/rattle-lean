-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from rattle/logic/assertions/src/{Shares,Ghost}.antt.
module

public import Rattle.Logic.Assertions.Assertion
public import Rattle.Logic.Ownership.Lifetime

@[expose] public section
namespace Rattle.Assertions.Ghost
open Rattle.Ownership

-- A resource can contain the sum of several different dyadic shares.
structure Fraction where
  amount : Rat
  positive : 0 < amount
  bounded : amount ≤ 1

def full : Fraction := ⟨1, by decide, by decide⟩

def half (q : Fraction) : Fraction :=
  ⟨q.amount / 2, by have := q.positive; grind, by have := q.bounded; grind⟩

def weight : Share → Fraction
  | .whole => full
  | .half q => half (weight q)

-- Tables have fractional cells. Registry entries are permanent and
-- duplicable. Until allocated, each registry position is exclusively held.
inductive Cell (X : Type) where
  | empty
  | part (q : Fraction) (x : X)
  | entry (x : X)
  | unused

variable {X : Type}

inductive Join : Cell X → Cell X → Cell X → Prop where
  | left (a) : Join a .empty a
  | right (a) : Join .empty a a
  | parts {a b c : Fraction} {x : X}
    : a.amount + b.amount = c.amount → Join (.part a x) (.part b x) (.part c x)
  | entries (x : X) : Join (.entry x) (.entry x) (.entry x)

theorem Join.comm {a b c : Cell X} (h : Join a b c) : Join b a c := by
  cases h with
  | left => exact .right _
  | right => exact .left _
  | parts h => exact .parts (by rw [Rat.add_comm,h])
  | entries => exact .entries _

theorem Join.unique {a b c d : Cell X} (h : Join a b c) (k : Join a b d) : c = d := by
  cases h <;> cases k <;> try rfl
  congr 1
  cases ‹Fraction› <;> grind [Fraction]

theorem Join.assoc {a b c x y : Cell X} (h : Join a b x) (k : Join x c y)
    : ∃ z, Join b c z ∧ Join a z y := by
  cases h with
  | left => exact ⟨_,.right _,k⟩
  | right => exact ⟨_,k,.right _⟩
  | entries =>
      cases k with
      | left => exact ⟨_,.left _,.entries _⟩
      | entries => exact ⟨_,.entries _,.entries _⟩
  | @parts a b ab x hab =>
      cases k with
      | left => exact ⟨_,.left _,.parts hab⟩
      | @parts _ c abc _ hsum =>
          have := a.positive
          have := b.positive
          have := c.positive
          have := abc.bounded
          let bc : Fraction := ⟨b.amount + c.amount, by grind, by grind⟩
          exact ⟨.part bc x,.parts rfl,.parts (by dsimp [bc]; grind)⟩

def core : Cell X → Cell X
  | .entry x => .entry x
  | _ => .empty

theorem core_unit (a : Cell X) : Join (core a) a a := by
  cases a <;> first | exact .right _ | exact .entries _

theorem core_idem (a : Cell X) : Join (core a) (core a) (core a) := by
  cases a <;> first | exact .right _ | exact .entries _

theorem core_greatest {i a b : Cell X} (idem : Join i i i) (j : Join i b a)
    : Join i (core a) (core a) := by
  cases i with
  | empty => exact .right _
  | unused => cases idem
  | part q _ => cases idem; have := q.positive; grind
  | entry x => cases j <;> exact .entries _

-- All tables and registries of a run live in one dependent product.
-- A name fixes the cell type, preventing collisions across tables.
structure Schema where
  Name : Type
  Value : Name → Type

abbrev Bank (F : Schema) := (i : F.Name) → Nat → Nat → Nat → Cell (F.Value i)

def resources (F : Schema) : Resources where
  Carrier := Bank F
  unit := fun _ _ _ _ => .empty
  join a b c := ∀ i j k l, Join (a i j k l) (b i j k l) (c i j k l)
  unique h k :=
    funext
      fun i =>
        funext
          fun j =>
            funext
              fun m =>
                funext
                  fun n =>
                    (h i j m n).unique (k i j m n)
  comm h i j k l := (h i j k l).comm
  assoc := by
    intro a b c x y h t
    have e := fun i j k l => (h i j k l).assoc (t i j k l)
    exact ⟨fun i j k l => Classical.choose (e i j k l),
      fun i j k l => (Classical.choose_spec (e i j k l)).1,
      fun i j k l => (Classical.choose_spec (e i j k l)).2⟩
  right_unit _ _ _ _ _ := .left _
  core a :=
    ⟨
      fun i j k l => core (a i j k l),
      fun _ _ _ _ => core_idem _,
      ⟨a,fun _ _ _ _ => core_unit _⟩,
      fun _ hi ⟨_,hj⟩ =>
        ⟨
          fun i j k l => core (a i j k l),
          fun i j k l => core_greatest (hi i j k l) (hj i j k l)
        ⟩
    ⟩

variable {F : Schema}
abbrev Pred (F : Schema) := Assertion (resources F)
abbrev Piece (X : Type) := Option (Share × X)
abbrev Pieces (X : Type) := Nat → Nat → Nat → Piece X

def fragment : Piece X → Cell X
  | none => .empty
  | some (q,x) => .part (weight q) x

def contains (a b : Cell X) := ∃ c, Join a c b

def ownsAt (i : F.Name) (p : Nat → Nat → Nat → Cell (F.Value i)) : Pred F where
  holds _ r := ∀ j k l, contains (p j k l) (r i j k l)
  mono := by
    intro _ _ _ _ _ _ h t j k l
    obtain ⟨_,u⟩ := t j k l
    obtain ⟨_,_,v⟩ := u.assoc (h i j k l)
    exact ⟨_,v⟩

def owns (i : F.Name) (p : Pieces (F.Value i)) : Pred F :=
  ownsAt i fun j k l => fragment (p j k l)

def named (i : F.Name) (n : Nat) (p : Nat → Nat → Piece (F.Value i)) : Pred F :=
  owns i fun j k l => if j = n then p k l else none

def supply (i : F.Name) (x : F.Value i) (n : Nat) : Pred F :=
  owns i fun j _ _ => if n ≤ j then some (.whole,x) else none

def var (i : F.Name) (n : Nat) (q : Share) (x : F.Value i) : Pred F :=
  named i n fun _ _ => some (q,x)

def entry (i : F.Name) (n : Nat) (x : F.Value i) : Pred F :=
  ownsAt i fun j _ _ => if j = n then .entry x else .empty

def unused (i : F.Name) (n : Nat) : Pred F :=
  ownsAt i fun j _ _ => if n ≤ j then .unused else .empty

def each_below {R : Resources} : Nat → (Nat → Assertion R) → Assertion R
  | 0, _ => emp
  | n + 1, P => sep (P n) (each_below n P)

def slots (i : F.Name) (B : Nat → F.Value i → Pred F) (G : Pred F) (n : Nat) :=
  sep (unused i n)
    (wand G (each_below n fun k => someA fun x => sep (entry i k x) (B k x)))

end Rattle.Assertions.Ghost
