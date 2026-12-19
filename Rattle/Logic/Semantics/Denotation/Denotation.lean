-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Denotation.antt

module

public import Rattle.Logic.Semantics.Denotation.Bulk
public import Rattle.Logic.Semantics.Denotation.Constants
public import Rattle.Logic.Semantics.Denotation.Context
public import Rattle.Logic.Semantics.Denotation.Expressions
public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Denotation.Tables
public import Rattle.Logic.Semantics.Denotation.Vectors
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node
public import Rattle.Logic.Semantics.Trees.Tree

@[expose] public section
namespace Rattle.Denotation

open Transfer
open Held
open Builtin
open Request
open AtomicOp
open Invocation
open Room
open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.Statement
open Rattle.Language.BinaryOp
open Rattle.Language.Arms
open Rattle.Language.Intrinsic
open Rattle.Language.Rvalue
open Rattle.Language.Body
open Rattle.Language.AbortKind
open Rattle.Language.Concrete
open Rattle.Trees
open Rattle.Trees.Node
open Rattle.Trees.Arity

-- What one function means: a tree in which each call is left as an operation.
--
-- A value of the wrong type faults, as does reading a local that was never assigned.
def or_fault {A : Type} : Option A → Tree (Op ⊕ₛ Call) A
  | some a => Trees.pure a
  | none => node Node.fault

def aborting {A : Type} : AbortKind → Tree (Op ⊕ₛ Call) A
  | kind => node (op (Sum.inl (Builtin.abort kind)) Empty.elim)

def reserving {A : Type}
    : (needed : Bool) → Room → Tree (Op ⊕ₛ Call) A → Tree (Op ⊕ₛ Call) A
  | true, room, next => node (op (Sum.inl (Builtin.reserve room)) fun _ => next)
  | false, _, next => next

def run_action : Option Action → Tree (Op ⊕ₛ Call) Value
  | some action => node (map_children or_fault action)
  | none => node Node.fault

-- An update, as a load and a loop of compare-exchanges. It need never end while other threads keep
-- changing the value.
def by_tries
    : Target → Language.Ordering → (Bytes → Bytes) → Pointer
      → (size : Nat) → Tree (Op ⊕ₛ Call) Bytes
  | target, order, change, pointer, size =>
      trigger (E := Op ⊕ₛ Call)
        (Sum.inl
          (Builtin.on_world (Request.atomic order AtomicOp.atomic_load pointer size)))
      >>= iterate (A := Bytes) (B := Bytes)
            fun guess => do
              let expected ← or_fault (read_number target.endianness size guess)
              let found ←
                trigger (E := Op ⊕ₛ Call)
                  (Sum.inl
                    (Builtin.on_world
                      (Request.atomic order (AtomicOp.update_if expected change) pointer
                        size)))
              let n ← or_fault (read_number target.endianness size found)
              Trees.pure (cond (eqb n expected) (Sum.inr found) (Sum.inl found))

-- A `fetch`'s update is a loop, unless the target has an instruction for it.
def run_fetch : Target → BinaryOp → Option Action → Tree (Op ⊕ₛ Call) Value
  | target,
    how,
    (some
      (op
        (Sum.inl
          (Builtin.on_world (Request.atomic order (AtomicOp.update change) pointer size)))
        result)) =>
      cond (target.has_fetch how size)
        (trigger (E := Op ⊕ₛ Call)
          (Sum.inl
            (Builtin.on_world
              (Request.atomic order (AtomicOp.update change) pointer size))))
        (by_tries target order change pointer size)
      >>= fun (old : Bytes) => or_fault (result old)
  | _, _, _ => node Node.fault

-- Adding and subtracting are one step on every target.
def run_rvalue : Target → Rvalue → Option Action → Tree (Op ⊕ₛ Call) Value
  | _, (Rvalue.intrinsic (Intrinsic.fetch (BinaryOp.add _) _ _) _), action =>
      run_action action
  | _, (Rvalue.intrinsic (Intrinsic.fetch (BinaryOp.sub _) _ _) _), action =>
      run_action action
  | target, (Rvalue.intrinsic (Intrinsic.fetch how _ _) _), action =>
      run_fetch target how action
  | _, _, action => run_action action

-- A value that is about to become bytes needs bits for its NaNs, if it has any without.
def choose_nans : Option Value → Tree (Op ⊕ₛ Call) Nat
  | value =>
      cond (holds_of value has_nan) (node (Node.choose Arity.ω Trees.pure)) (Trees.pure 0)

def run_transfer : Transfer → Tree (Op ⊕ₛ Call) Value
  | Transfer.loading «from» size next =>
      node
        (op (Sum.inl (on_memory (load «from» size 1)))
          fun bytes => run_transfer (next bytes))
  | Transfer.«finally» action => run_action action

def run_actions : List (Option Action) → Tree (Op ⊕ₛ Call) (List Value)
  | [] => Trees.pure []
  | first :: rest => do
      let value ← run_action first
      let values ← run_actions rest
      Trees.pure (value :: values)

def load_constant : Context → Ty → Held → Tree (Op ⊕ₛ Call) Value
  | context, _, (Held.by_table n) => Trees.pure (usize_value context n)
  | context, ty, (Held.by_static id) =>
      trigger (E := Op ⊕ₛ Call) (Sum.inl (on_memory (MemoryOp.find_static id)))
      >>= fun pointer =>
            run_action (load_from context ty pointer)

-- How control leaves a statement.
inductive Flow : Type where
  | normally : Locals → Flow
  | exiting : (depth : Nat) → Locals → Flow
  | returning : Value → Flow

open Flow

-- Runs `rest` unless control is leaving for somewhere else.
def and_then : (rest : Locals → Tree (Op ⊕ₛ Call) Flow) → Flow → Tree (Op ⊕ₛ Call) Flow
  | rest, (Flow.normally locals) => rest locals
  | _, flow => Trees.pure flow

def after_block : Flow → Flow
  | Flow.exiting 0 locals => Flow.normally locals
  | (Flow.exiting (Nat.succ depth) locals) => Flow.exiting depth locals
  | flow => flow

-- A loop either goes round again (`inl`) or is left (`inr`).
def after_iteration : Flow → Locals ⊕ Flow
  | Flow.normally locals => Sum.inl locals
  | Flow.exiting 0 locals => Sum.inl locals
  | (Flow.exiting (Nat.succ depth) locals) => Sum.inr (Flow.exiting depth locals)
  | returning value => Sum.inr (returning value)

def of_trait : Declarations → TraitId → (witness : Concrete) → Option Concrete
  | declarations, trait, (Concrete.witness_of id arguments) =>
      Language.bind (declarations.impls id)
        fun impl =>
          Language.bind (instantiate declarations impl.generics (from_args arguments))
            fun _ => only_if (eqb impl.trait trait) (Concrete.witness_of id arguments)
  | _, _, _ => none

def with_terms : Context → (witness : Concrete) → List Term → Context
  | context, witness, terms =>
      {
        context with
          environment :=
            add_terms context.declarations.target
              (part_of context.declarations context.declarations.limits.max_type_depth)
              terms (context.environment ++ [some witness])
      }

-- Every term has a value, and every local has a layout.
def can_enter : Context → List Ty → Bool
  | context, types =>
      all is_some context.environment
      && all (fun ty => is_some (type_layout context ty)) types

def total_size : Context → List Ty → Nat
  | _, [] => 0
  | context, (ty :: rest) =>
      (match (type_layout context ty) with
        | some layout => layout.size + total_size context rest
        | none => 0)

def only_first : (count : Nat) → Locals → Locals
  | count, locals, «local» => cond (ltb «local» count) (locals «local») none

-- A scope's variables lose their values, since next time they may have other types.
def after_scope : (outer_count : Nat) → Flow → Flow
  | count, (Flow.normally locals) => Flow.normally (only_first count locals)
  | count, (Flow.exiting depth locals) => Flow.exiting depth (only_first count locals)
  | _, flow => flow

def write (context : Context) (types : List Ty) : Locals → Local → Value → Option Locals
  | locals, target, value =>
      Language.bind types[target]?
        fun ty => only_if (has_type context value ty) (update locals target value)

def finish_with (context : Context) (types : List Ty)
    : Locals → Local → Value → Tree (Op ⊕ₛ Call) Flow
  | locals, target, value =>
      or_fault
        (Language.bind (write context types locals target value)
          fun changed => some (Flow.normally changed))

mutual
  def run_statement
      : (context : Context)
        → (types : List Ty)
        → Statement → Locals → Tree (Op ⊕ₛ Call) Flow
    | context, types, (Statement.assign target rvalue), locals =>
        run_rvalue context.declarations.target rvalue (evaluate context locals rvalue)
        >>= finish_with context types locals target
    | context, _, (Statement.store place source), locals =>
        choose_nans (read context locals source)
        >>= fun nans =>
              run_action (store_action context locals place source nans)
              >>= fun _ => Trees.pure (Flow.normally locals)
    | context, types, (Statement.vector target operation), locals => do
        let nans ←
          choose_nans (Language.bind (becomes_bytes operation) (read context locals))
        let plan ←
          or_fault
            (Language.bind types[target]?
              fun ty => plan_for context locals ty nans operation)
        let lanes ← run_actions plan.lanes
        finish_with context types locals target (plan.result lanes)
    | context, types, (Statement.bulk target operation sources), locals => do
        let transfer ←
          or_fault
            (Language.bind (traverse (read context locals) sources)
              (bulk_transfer context operation))
        run_transfer transfer >>= finish_with context types locals target
    | context, types, (Statement.call target name arguments), locals => do
        let callee ←
          cond (callee_too_deep context locals name) (aborting AbortKind.type_overflow)
            (or_fault (read_callee context locals name))
        let values ← or_fault (traverse (read context locals) arguments)
        let result ← or_fault (Language.bind types[target]? (concrete context))
        trigger (E := Op ⊕ₛ Call) (Sum.inr (Invocation.call callee values result))
        >>= finish_with context types locals target
    | context, types, (Statement.read_constant target source trait index), locals => do
        let witness ←
          cond (part_too_deep context locals source) (aborting AbortKind.type_overflow)
            (or_fault (read_generic context locals source))
        let held ← or_fault (constant_of context.declarations witness trait index)
        let ty ← or_fault types[target]?
        load_constant context ty held >>= finish_with context types locals target
    -- The storage is freed however the body is left.
    | context, types, (Statement.with_storage target ty body), locals => do
        let pointer ← run_action (begin_storage context ty)
        let inner ← or_fault (write context types locals target pointer)
        let flow ← run_body context types body inner
        run_action (end_storage context ty pointer) >>= fun _ => Trees.pure flow
    | context,
      types,
      (Statement.with_witness table trait terms variables body),
      locals => do
        let witness ←
          or_fault
            (Language.bind (Language.bind (read context locals table) as_witness)
              (of_trait context.declarations trait))
        let inner := with_terms context witness terms
        reserving true Room.for_tables
          (cond (can_enter inner (types ++ variables))
            (reserving true (Room.for_scope (total_size inner variables))
              (run_body inner (types ++ variables) body locals
                >>= fun flow =>
                      reserving true Room.end_of_scope
                        (Trees.pure (after_scope (List.length types) flow))))
            (aborting AbortKind.type_overflow))
    | context, types, (Statement.cond condition on_true on_false), locals => do
        let holds ← or_fault (Language.bind (read context locals condition) as_bool)
        cond holds (run_body context types on_true locals)
          (run_body context types on_false locals)
    | context, types, (Statement.switch source arms), locals => do
        let bits ← or_fault (Language.bind (read context locals source) as_bits)
        run_arms context types arms bits locals
    | context, types, (block body), locals =>
        run_body context types body locals >>= fun flow => Trees.pure (after_block flow)
    | context, types, (Statement.loop body), locals =>
        iterate
          (fun current =>
            run_body context types body current
            >>= fun flow => Trees.pure (after_iteration flow))
          locals
    | _, _, (exit depth), locals => Trees.pure (Flow.exiting depth locals)
    | context, _, (Statement.«return» source), locals =>
        or_fault
          (Language.bind (read context locals source) fun value => some (returning value))
    | _, _, (label _), locals => Trees.pure (Flow.normally locals)
    | _, _, (Statement.abort kind), _ => aborting kind
    | _, _, Statement.unreachable, _ => node Node.fault

  def run_body
      : (context : Context) → (types : List Ty) → Body → Locals → Tree (Op ⊕ₛ Call) Flow
    | _, _, Body.skip, locals => Trees.pure (Flow.normally locals)
    | context, types, (Body.seq first rest), locals =>
        reserving (is_some (late_method first)) Room.for_tables
          (run_statement context types first locals)
        >>= and_then (run_body context types rest)

  def run_arms
      : (context : Context)
        → (types : List Ty)
        → Arms → (bits : Nat) → Locals → Tree (Op ⊕ₛ Call) Flow
    | context, types, (Arms.arm keys body rest), bits, locals =>
        cond (is_some (find (eqb bits) keys)) (run_body context types body locals)
          (run_arms context types rest bits locals)
    | context, types, (Arms.otherwise body), _, locals =>
        run_body context types body locals
end

-- A body has to end by returning a value of the right type.
def returned_value : Context → Ty → Flow → Option Value
  | context, ty, (returning value) => only_if (has_type context value ty) value
  | _, _, _ => none

def run_function
    : Context → Language.Function → (arguments : List Value) → Tree (Op ⊕ₛ Call) Value
  | context, f, arguments => do
      let locals ←
        or_fault
          (only_if (have_types context arguments f.parameters) (fun i => arguments[i]?))
      let flow ← run_body context (local_types f) f.body locals
      or_fault (returned_value context f.result flow)

def check_result : Context → Language.Function → (expected : Concrete) → Option Unit
  | context, f, expected =>
      Language.bind (concrete context f.result)
        fun own => only_if (same_type own expected) ()

def context_of
    : Declarations → Language.Function → (generic_args : List Concrete) → Option Context
  | declarations, f, generic_args =>
      Language.bind (instantiate declarations f.generics generic_args)
        fun environment =>
          some ({ declarations := declarations, environment := environment })

-- Every term has a value, and every local has a layout.
def can_start : Context → Language.Function → Bool
  | context, f => can_enter context (f.result :: local_types f)

-- Once the terms have values, an ill-typed call goes on to its fault even if the function can't
-- start. So compiled code may trust its arguments before it has laid out its locals.
def goes_on
    : Context → Language.Function → (arguments : List Value) → (result : Concrete) → Bool
  | context, f, arguments, result =>
      let is_well_typed :=
        holds_of (concrete context f.result) (fun own => same_type own result)
        && have_types context arguments f.parameters;
      can_start context f || all is_some context.environment && not is_well_typed

-- A function first reserves its frame, and then builds its tables if it has any.
def prologue : Language.Function → Tree (Op ⊕ₛ Call) Value → Tree (Op ⊕ₛ Call) Value
  | f, next =>
      reserving true Room.for_frame (reserving (builds_tables f) Room.for_tables next)

-- A generic function has one tree for each list of generic arguments. So shared and specialized
-- code have the same specification.
def denotation
    : Declarations → Language.Function
      → (generic_args : List Concrete)
        → (arguments : List Value)
        → (result : Concrete)
        → Tree (Op ⊕ₛ Call) Value
  | declarations, f, generic_args, arguments, result =>
      prologue f do
        let context ← or_fault (context_of declarations f generic_args)
        cond (goes_on context f arguments result)
          (or_fault (check_result context f result)
            >>= fun _ => run_function context f arguments)
          (aborting AbortKind.type_overflow)

end Rattle.Denotation
