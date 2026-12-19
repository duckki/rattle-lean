-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/machine/src/Thread.antt

module

public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Denotation.Program
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node
public import Rattle.Logic.Semantics.Trees.Tree

@[expose] public section
namespace Rattle.Machine

open Rattle.Denotation
open Rattle.Denotation.Builtin
open Rattle.Language
open Rattle.Trees
open Rattle.Trees.Node

-- The steps that a thread takes by itself: choices, calls and returns.
-- What is left of a running function.
abbrev Computation : Type := Tree (Op ⊕ₛ Call) Value

-- A function that is waiting for a call to return.
abbrev Caller : Type := Value → Computation

-- The innermost caller comes first.
inductive Thread : Type where
  | at_node : Node (Op ⊕ₛ Call) Value Computation → (callers : List Caller) → Thread

open Thread

def new_thread : Invocation → Thread
  | invocation => Thread.at_node (op (Sum.inr invocation) Trees.pure) []

inductive ThreadStep (program : Program) : Thread → Thread → Type where
  | chooses
    : (arity : Arity)
      → (next : Choice arity → Computation)
      → (callers : List Caller)
      → (choice : Choice arity)
      → ThreadStep program
          (at_node (choose arity next) callers)
          (at_node (root (next choice)) callers)
  | reserves
    : (room : Room)
      → (next : Unit → Computation)
      → (callers : List Caller)
      → ThreadStep program
          (at_node (op (Sum.inl (reserve room)) next) callers)
          (at_node (root (next ())) callers)
  | calls
    : (invocation : Invocation)
      → (next : Caller)
      → (callers : List Caller)
      → ThreadStep program
          (at_node (op (Sum.inr invocation) next) callers)
          (at_node (root (enter program invocation)) (next :: callers))
  | returns
    : (value : Value)
      → (caller : Caller)
      → (callers : List Caller)
      → ThreadStep program
          (at_node (ret value) (caller :: callers))
          (at_node (root (caller value)) callers)

open ThreadStep

end Rattle.Machine
