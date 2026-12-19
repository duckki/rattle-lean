-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/trees/src/Tree.antt

module

public import Rattle.Logic.Semantics.Trees.Tree.Encoding

@[expose] public section
namespace Rattle.Trees

open Rattle.AnTT
open Encoding

structure Tree (E : Signature) (A : Type) where
  raw : M (Node E A Unit) Position

variable {E : Signature} {A B : Type}

def from_raw (raw : M (Node E A Unit) Position) : Tree E A := ⟨raw⟩

def node (n : Node E A (Tree E A)) : Tree E A :=
  from_raw (M.hold (split (map_children Tree.raw n)))

def root (t : Tree E A) : Node E A (Tree E A) :=
  map_children from_raw (join t.raw.out)

def generate {Seed : Type} (grow : Seed → Node E A Seed) (seed : Seed) : Tree E A :=
  from_raw (M.corec (fun s => split (grow s)) seed)

def pure (a : A) : Tree E A := node (.ret a)

-- A silent step. An endless run of them is divergence.
def step (t : Tree E A) : Tree E A := node (.choose (.fin 0) fun _ => t)

def trigger (o : E.Operation) : Tree E (E.Answer o) := node (.op o pure)

def grow_bind (next : A → Tree E B) : Tree E A ⊕ Tree E B → Node E B (Tree E A ⊕ Tree E B)
  | .inl first => graft (fun a => map_children .inr (root (next a))) .inl (root first)
  | .inr second => map_children .inr (root second)

def bind (t : Tree E A) (next : A → Tree E B) : Tree E B :=
  generate (grow_bind next) (.inl t)

instance : Monad (Tree E) where
  pure := pure
  bind := bind

def grow_iterate (body : A → Tree E (A ⊕ B)) (t : Tree E (A ⊕ B))
    : Node E B (Tree E (A ⊕ B)) :=
  graft (Sum.elim (fun a => .choose (.fin 0) fun _ => body a) .ret) id (root t)

def iterate (body : A → Tree E (A ⊕ B)) (a : A) : Tree E B :=
  generate (grow_iterate body) (body a)

end Rattle.Trees
