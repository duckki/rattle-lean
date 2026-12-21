-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/ownership/src/{Alive,Stored/Marks,Observations}.antt.
module

public import Rattle.Logic.Triples.State.Model

@[expose] public section
namespace Rattle.Ownership
open Rattle.Assertions Rattle.Machine Rattle.Triples.State

inductive Marks where
  | no_marks
  | one_mark (α : Lifetime) (V : View)
  | two_marks (a b : Marks)

def view_for (κ : Lifetime) : Marks → View
  | .no_marks => fun _ => false
  | .one_mark α v => view_if (κ.all (α.contains ·)) v
  | .two_marks m n => join (view_for κ m) (view_for κ n)

-- This enumeration is the transpose of the obligation-name enumeration.
def numbered_pair : Nat → Nat × Nat
  | 0 => (0,0)
  | n + 1 =>
      match numbered_pair n with
      | (0,b) => (b + 1,0)
      | (a + 1,b) => (a,b + 1)

def atoms_at : Nat → Nat → Lifetime
  | 0, _ => []
  | count + 1, n => (numbered_pair n).1 :: atoms_at count (numbered_pair n).2

def numbers_of (m : Marks) (n : Nat) : Bool :=
  let (access,i) := numbered_pair n
  let (count,j) := numbered_pair i
  view_for (atoms_at count j) m access

def is_seen (V : View) : Nat → Bool
  | 0 => false
  | k + 1 => V k

variable (C : Type)
def left_behind (a : Nat) (V : View) :=
  someA
    fun f : Portion =>
      named C .atoms a
        fun _ k =>
          if is_seen V k then some (f k,true) else none

def each_behind (α : Lifetime) (V : View) :=
  α.foldr (fun a P => sep (left_behind C a V) P) emp

def marks_made : Marks → Pred C
  | .no_marks => emp
  | .one_mark α V => each_behind C α (numbers_of (.one_mark α V))
  | .two_marks m n => sep (marks_made m) (marks_made n)

def knows (κ : Lifetime) (m : Marks) :=
  sep (marks_made C m) (seen (view_for κ m))

def atom_alive (a : Nat) (q : Portion) :=
  someA
    fun m =>
      someA
        fun f : Portion =>
          sep
            (named C .atoms a
              fun _ k => some (if is_seen (numbers_of m) k then f k else q k, true))
            (knows C [] m)

def atom_dead_for (κ : Lifetime) (a : Nat) :=
  someA
    fun m =>
      someA
        fun f : Portion =>
          sep (named C .atoms a fun _ k => some (f k, is_seen (numbers_of m) k))
            (knows C κ m)

def dead (κ : Lifetime) := someA fun a => given (a ∈ κ) (atom_dead_for C κ a)

def marked (κ : Lifetime) (V : View) :=
  at_view (allA fun U => wand (at_view (dead C κ) U) (given (Grows V U) emp))
    (fun _ => false)

def note_value (π : Ends) : Note → Model
  | .value_is x => x
  | .follows_names names f => f (names.map π)

abbrev Equations := List (Nat × Note)

def Solves (π : Ends) (es : Equations) := ∀ e ∈ es, π e.1 = note_value π e.2

def IsAcyclic : Equations → Prop
  | [] => True
  | e :: rest =>
      IsAcyclic rest
      ∧ ∃ f : Ends → Model,
          (∀ π π', (∀ δ, e.1 < δ → π δ = π' δ) → f π = f π')
          ∧ ∀ π, Solves π rest → f π = note_value π e.2

def all_frozen (es : Equations) :=
  es.foldr (fun e P => sep (someA fun q => var C .notes e.1 q e.2) P) emp

def observed (P : Ends → Prop) :=
  someA fun es => given (IsAcyclic es ∧ ∀ π, Solves π es → P π) (all_frozen C es)

end Rattle.Ownership
