-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Program.antt

module

public import Rattle.Logic.Semantics.Denotation.Denotation
public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Denotation.Platform
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node
public import Rattle.Logic.Semantics.Trees.Tree

@[expose] public section
namespace Rattle.Denotation

open Invocation
open Room
open Rattle.Language
open Rattle.Trees
open Rattle.Trees.Node

-- A whole program, and the tree that each call enters.
structure Program : Type where
  declarations : Declarations
  functions : FunctionId → Option Language.Function
  statics : List Static
  system_calls : (name : String) → Option SystemCall
  -- What a function with no MIR does. Foreign code is any tree, so it can use memory and call back.
  -- If it reads the bits of a `maybe_nan`'s NaN, its tree has to choose them.
  foreign
    : FunctionId
      → (arguments : List Value) → (result : Concrete) → Tree (Op ⊕ₛ Call) Value

-- In a standalone program, calling a function with no MIR faults.
def no_foreign_code : FunctionId → List Value → Concrete → Tree (Op ⊕ₛ Call) Value
  | _, _, _ => node Node.fault

def tree_for (program : Program)
    : Option Language.Function → Invocation → Tree (Op ⊕ₛ Call) Value
  | (some f), (call callee arguments result) =>
      denotation program.declarations f callee.generic_args arguments result
  | none, (call callee arguments result) =>
      reserving true Room.for_frame (program.foreign callee.id arguments result)

-- The callee's tree.
def enter (program : Program) : Invocation → Tree (Op ⊕ₛ Call) Value
  | call callee arguments result =>
      tree_for program (program.functions callee.id) (call callee arguments result)

end Rattle.Denotation
