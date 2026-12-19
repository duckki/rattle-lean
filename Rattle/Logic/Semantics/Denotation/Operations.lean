-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Operations.antt

module

public import Rattle.Logic.Semantics.Denotation.Platform
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Denotation

open Rattle.Integers
open Rattle.Language
open Rattle.Trees

-- The operations that a function's tree can perform. They form two signatures: `Op`, whose members
-- are `Builtin`s, and `Call`, whose members are `Invocation`s.
-- Every atomic read acquires, and every atomic write releases.
inductive AtomicOp : Type where
  | atomic_load : AtomicOp
  | atomic_store : (new : Bytes) → AtomicOp
  | swap : (new : Bytes) → AtomicOp
  | compare_exchange : (expected : Nat) → (new : Bytes) → AtomicOp
  | update : ((old : Bytes) → Bytes) → AtomicOp
  -- A compare-exchange whose new bytes come from those that it found, so a pointer keeps their
  -- provenance.
  | update_if : (expected : Nat) → ((old : Bytes) → Bytes) → AtomicOp

open AtomicOp

-- All but a store answer what they read.
def AtomicAnswer : AtomicOp → Type
  | atomic_store _ => Unit
  | _ => Bytes

-- An operation on the state that threads share.
inductive Request : Type where
  | plain : MemoryOp → Request
  | remap_pages : Pointer → (size new_size : Nat) → Request
  | find_thread_local : StaticId → (size align : Nat) → Request
  | atomic : Language.Ordering → AtomicOp → Pointer → (size : Nat) → Request
  | fence : Request
  -- A futex. If the `u32` holds `expected`, the thread sleeps until it is woken. It may also wake
  -- up for no reason, and it must if it has a timeout.
  | wait : Pointer → (expected : Nat) → (has_timeout : Bool) → Request
  | wake : (address : Nat) → (count : Option Nat) → Request  -- `none` wakes them all
  | await_reply
    : OpenCall → Request  -- where the machine leaves a thread after a `system_call`

open Request

def RequestAnswer : Request → Type
  | Request.plain o => MemoryAnswer o
  | remap_pages _ _ _ => Option Pointer
  | Request.atomic _ o _ _ => AtomicAnswer o
  | Request.find_thread_local _ _ _ => Pointer
  | Request.await_reply _ => ℤ
  | _ => Unit

-- The caller says what type it expects back, since that can change how arguments are passed.
inductive Invocation : Type where
  | call : Callee → (arguments : List Value) → (result : Concrete) → Invocation
deriving _root_.Repr, BEq, DecidableEq

open Invocation

inductive Room : Type where
  | for_frame : Room
  | for_tables : Room  -- `Tables.antt` says when
  | for_scope : (size : Nat) → Room  -- stack for a `with_witness`'s variables
  | end_of_scope : Room  -- gives that back, and never aborts

open Room

inductive Builtin : Type where
  | abort : AbortKind → Builtin
  | on_world : Request → Builtin
  -- Does nothing, or aborts for lack of stack or of room for witness tables.
  | reserve : Room → Builtin
  -- The size is what the thread asks of the backend, in bytes, and 0 means the default.
  | spawn : Invocation → (stack_size : Nat) → Builtin
  | system_call : (name : String) → (operands : List Value) → Builtin

open Builtin

def BuiltinAnswer : Builtin → Type
  | abort _ => Empty
  | Builtin.on_world request => RequestAnswer request
  | Builtin.reserve _ => Unit
  | spawn _ _ => Bool  -- whether the thread started
  | system_call _ _ => ℤ

def on_memory : MemoryOp → Builtin
  | o => Builtin.on_world (Request.plain o)

abbrev Op : Signature := { Operation := Builtin, Answer := BuiltinAnswer }

-- A call is answered by the value that the callee returns.
abbrev Call : Signature := { Operation := Invocation, Answer := fun _ => Value }

end Rattle.Denotation
