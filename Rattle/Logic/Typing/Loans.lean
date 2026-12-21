-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- From rattle/logic/typing/src/Loans.antt. The atom-dependent declarations
-- and semantic joins are in Fits.lean.

module

@[expose] public section
namespace Rattle.Typing

abbrev Key := Nat
def forever : Key := 0

structure Exact where
  is_empty : Bool
  guard : Option (List Key)

structure Marks where
  writers : List Key
  readers : List Key
  may_be_moved : Bool
  may_be_broken : Bool
  exact : Exact

-- Each variable has a tree of possible loans and moves. A shared loan
-- extends to all the parts of the value.
inductive Loans where
  | only (readers : List Key)
  | node (m : Marks) (left right behind : Loans)

inductive Side where
  | left
  | right
  | behind
deriving DecidableEq

def clean : Loans := .only []

def marks : Loans → Marks
  | .only readers => ⟨[], readers, false, false, ⟨false, none⟩⟩
  | .node m _ _ _ => m

def below : Side → Loans → Loans
  | _, .only readers => .only readers
  | .left, .node _ l _ _ => l
  | .right, .node _ _ r _ => r
  | .behind, .node _ _ _ b => b

def with_marks (m : Marks) (L : Loans) : Loans :=
  .node m (below .left L) (below .right L) (below .behind L)

def with_below : Side → Loans → Loans → Loans
  | .left, part, L => .node (marks L) part (below .right L) (below .behind L)
  | .right, part, L => .node (marks L) (below .left L) part (below .behind L)
  | .behind, part, L => .node (marks L) (below .left L) (below .right L) part

-- The left child is the first variant. Continue to the right for the rest.
def in_variant : Nat → Loans → Loans
  | 0, L => below .left L
  | k + 1, L => in_variant k (below .right L)

def with_variant : Nat → Loans → Loans → Loans
  | 0, part, L => with_below .left part L
  | k + 1, part, L => with_below .right (with_variant k part (below .right L)) L

def lent_to (key : Key) : Loans :=
  with_marks { marks clean with writers := [key] } clean

def moved_out : Loans :=
  with_marks { marks clean with may_be_moved := true } clean

def shared_with (key : Key) : Loans → Loans
  | .only readers => .only (key :: readers)
  | .node m l r b =>
      .node { m with readers := key :: m.readers }
        (shared_with key l) (shared_with key r) (shared_with key b)

def on_field (k i : Nat) (f : Loans → Loans) (L : Loans) :=
  let fields := in_variant k L
  with_variant k (with_variant i (f (in_variant i fields)) fields) L

def on_referent (f : Loans → Loans) (L : Loans) :=
  with_below .behind (f (below .behind L)) L

def on_contents (f : Loans → Loans) (L : Loans) :=
  with_below .left (f (below .left L)) L

def lent_with (key : Key) (L : Loans) :=
  with_marks {marks L with writers := key :: (marks L).writers} L

def maybe_moved (L : Loans) := with_marks {marks L with may_be_moved := true} L

def marks_at : List Side → Loans → Marks
  | [], L => marks L
  | s :: path, L => marks_at path (below s L)

inductive Trouble where
  | a_writer
  | a_reader
  | a_move
  | a_break
  | a_guard

open Trouble

def has : Trouble → Marks → Bool
  | .a_writer, m => !m.writers.isEmpty
  | .a_reader, m => !m.readers.isEmpty
  | .a_move, m => m.may_be_moved || m.exact.is_empty
  | .a_break, m => m.may_be_broken
  | .a_guard, m => m.exact.guard.isSome

-- A shallow access stops at a reference. A deep one sees its referent.
def anywhere (deep : Bool) (t : Trouble) : Loans → Bool
  | .only readers => has t (marks (.only readers))
  | .node m a b c =>
      has t m || (anywhere deep t a || (anywhere deep t b || (deep && anywhere deep t c)))

def any_of (deep : Bool) : List Trouble → Loans → Bool
  | [], _ => false
  | t :: ts, L => anywhere deep t L || any_of deep ts L

def Sees (deep : Bool) : List Side → Prop
  | [] => True
  | .behind :: path => deep = true ∧ Sees deep path
  | .left :: path | .right :: path => Sees deep path

def Lacks : List Trouble → Marks → Prop
  | [], _ => True
  | t :: ts, m => has t m = false ∧ Lacks ts m

def IsPresent (L : Loans) : Prop :=
  has a_writer (marks L) = false ∧ has a_move (marks L) = false

structure Without (deep : Bool) (troubles : List Trouble) (L : Loans) : Prop where
  at_path : ∀ path, Sees deep path → Lacks troubles (marks_at path L)

abbrev IsFree := Without true [a_writer, a_reader, a_move, a_break]
abbrev IsReadable := Without true [a_writer, a_move, a_break]
abbrev IsIntact := Without true [a_move, a_break]
abbrev IsWritable := Without false [a_writer, a_reader]
abbrev IsUnguarded := Without true [a_guard]

def is_whole_behind : Loans → Bool
  | .only _ => true
  | .node _ a b c =>
      !(any_of true [a_move, a_break] c)
      && (is_whole_behind a && (is_whole_behind b && is_whole_behind c))

def IsWholeBehind (L : Loans) :=
  ∀ path rest, Lacks [a_move, a_break] (marks_at (path ++ .behind :: rest) L)

def has_key (keys : List Key) (key : Key) := keys.contains key

def keys_fit (keys others : List Key) := keys.all (has_key others)

def marks_fit (m n : Marks) :=
  (keys_fit m.writers n.writers && keys_fit m.readers n.readers)
  && ((!m.may_be_moved || has a_move n) && (!m.may_be_broken || n.may_be_broken))

def has_only (others : List Key) : Loans → Bool
  | .only readers => keys_fit readers others
  | .node m a b c =>
      ((marks_fit m (marks (.only others)) && !(m.exact.is_empty || m.exact.guard.isSome))
        && has_only others a)
      && (has_only others b && has_only others c)

-- As in Proofs/Loans.antt, a computed join also has to preserve exact marks.
def loans_fit (L : Loans) : Loans → Bool
  | .node n a b c =>
      (marks_fit (marks L) n && loans_fit (below .left L) a)
      && (loans_fit (below .right L) b && loans_fit (below .behind L) c)
  | .only readers => has_only readers L

def with_exact (L : Loans) : Loans → Loans
  | .only readers => .only readers
  | .node n a b c =>
      .node {n with exact := (marks L).exact} (with_exact (below .left L) a)
        (with_exact (below .right L) b) (with_exact (below .behind L) c)

def without_key (key : Key) : List Key → List Key
  | [] => []
  | k :: rest =>
      if k == key then without_key key rest else k :: without_key key rest

def after_end (key : Key) : Loans → Loans
  | .only readers => .only (without_key key readers)
  | .node m l r b =>
      .node
        {
          m with
            writers := without_key key m.writers, readers := without_key key m.readers
        }
        (after_end key l) (after_end key r) (after_end key b)

-- From typing/src/Proofs/Loans.antt.
theorem without_here {deep : Bool} {troubles : List Trouble} {L : Loans}
    (h : Without deep troubles L)
    : Lacks troubles (marks L) :=
  h.at_path [] trivial

theorem readable_intact {L : Loans} (h : IsReadable L) : IsIntact L :=
  ⟨fun path sees => (h.at_path path sees).2⟩

end Rattle.Typing
