-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/machine/src/Statics.antt

module

public import Rattle.Logic.Semantics.Denotation.Context
public import Rattle.Logic.Semantics.Denotation.Expressions
public import Rattle.Logic.Semantics.Denotation.Program
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Layout
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Memory.Memory
public import Rattle.Logic.Semantics.Memory.Result
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Machine

open Rattle.Denotation
open Rattle.Language
open Rattle.Language.Constant
open Rattle.Language.Constants
open Rattle.Language.Value
open Rattle.Language.Values
open Rattle.Language.Provenance
open Rattle.Language.Byte
open Rattle.Memory
open Rattle.Memory.BlockKind
open Rattle.Memory.Result
open Rattle.Trees

-- The memory that a program starts with. It has one block for each static.
-- Where the linker and loader put each static, and each function and table that one points to.
structure Placement (target : Target) : Type where
  of_static : StaticId → Nat
  of_nans : StaticId → Nat
  of_function : (inside : StaticId) → Callee → Choice (nonzero_addresses target)
  of_table
    : (inside : StaticId) → (witness : Concrete) → Choice (nonzero_addresses target)

def position_of : StaticId → List Static → Option BlockId
  | _, [] => none
  | id, (first :: rest) =>
      cond (eqb first.id id) (some 0)
        (Language.bind (position_of id rest) fun later => some (later + 1))

mutual
  def value_of_constant (program : Program)
      (placement : Placement program.declarations.target) (inside : StaticId)
      (context : Context)
      : Constant → Option Value
    | Constant.scalar_constant ty bits => scalar_value context ty bits
    | Constant.aggregate_constant ty variant constants =>
        Language.bind (concrete context ty)
          fun own =>
            Language.bind (values_of_constants program placement inside context constants)
              fun fields => some (Value.aggregate own variant fields)
    | Constant.repeat_constant ty count element =>
        Language.bind (concrete context ty)
          fun own =>
            Language.bind (value_of_constant program placement inside context element)
              fun value => some (Value.aggregate own 0 (to_values («repeat» count value)))
    | Constant.function_constant id indices =>
        Language.bind (traverse (lookup context.environment) indices)
          fun arguments =>
            let callee : Callee := { id := id, generic_args := arguments };
            some
              (pointer_to (fun origin => Provenance.to_function origin callee)
                (placement.of_function inside callee).1)
    | Constant.table_constant index =>
        Language.bind (lookup context.environment index)
          fun witness =>
            some
              (pointer_to (fun origin => Provenance.to_table origin witness)
                (placement.of_table inside witness).1)
    | Constant.static_constant id offset =>
        Language.bind (position_of id program.statics)
          fun position =>
            some (ptr (pointer_into position (placement.of_static id + offset)))

  def values_of_constants (program : Program)
      (placement : Placement program.declarations.target) (inside : StaticId)
      (context : Context)
      : Constants → Option Values
    | Constants.no_constants => some Values.no_values
    | Constants.next_constant first rest =>
        Language.bind (value_of_constant program placement inside context first)
          fun value =>
            Language.bind (values_of_constants program placement inside context rest)
              fun values => some (Values.next_value value values)
end

def add_static (program : Program) (placement : Placement program.declarations.target)
    (contents : Static → Context → Layout → Option Bytes)
    : Static → Memory → Result Memory
  | item, memory => do
      require (all (fun old => not (holds_static item.id old)) memory)
      let environment ←
        required
          (instantiate program.declarations
            ({ parameter_count := 0, terms := item.terms }) [])
      let context : Context :=
        { declarations := program.declarations, environment := environment }
      let layout ← required (type_layout context item.type)
      let bytes ← required (contents item context layout)
      let addresses := range (placement.of_static item.id) layout.size
      let block :=
        new_block (static item.id) addresses (overwrite addresses bytes fun _ => uninit)
      let allocated ←
        allocate program.declarations.target ({ block with writable := item.writable })
          layout.align memory
      done allocated.2

def add_statics (program : Program) (placement : Placement program.declarations.target)
    (contents : Static → Context → Layout → Option Bytes)
    : List Static → Memory → Result Memory
  | [], memory => done memory
  | (item :: rest), memory =>
      add_static program placement contents item memory
      >>= fun larger => add_statics program placement contents rest larger

-- The first pass only checks the placement, since a static may point to a later one.
def initial_memory (program : Program) (placement : Placement program.declarations.target)
    : Result Memory := do
  let _ ←
    add_statics program placement (fun _ _ _ => some fun _ => uninit) program.statics []
  add_statics program placement
    (fun item context layout =>
      Language.bind (value_of_constant program placement item.id context item.initial)
        (layout.encode (placement.of_nans item.id)))
    program.statics []

end Rattle.Machine
