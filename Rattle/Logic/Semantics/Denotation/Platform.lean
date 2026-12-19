-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Platform.antt

module

public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Denotation

open Rattle.Integers
open Rattle.Language
open Rattle.Language.IntTy

-- How a platform describes its system calls. MIR knows none of them, and nothing about files.
-- What a system call asks, with its whole buffers.
structure SystemRequest : Type where
  name : String
  arguments : List Nat
  sent : List (List Nat)  -- the bytes of each buffer that it reads
deriving _root_.Repr, BEq, DecidableEq

-- A request with its reply.
structure Exchange : Type where
  request : SystemRequest
  received
    : List (List Nat)  -- what it wrote at the start of each buffer that it may fill
  result : ℤ
deriving _root_.Repr, BEq, DecidableEq

-- A run's trace is a list of these. So compiled code can't just pretend to have been refused.
inductive Event : Type where
  | requested : (thread : Nat) → SystemRequest → Event
  | replied : (thread : Nat) → Exchange → Event
  | map_refused : (size : Nat) → Event
  | spawn_refused : (stack_size : Nat) → Event
deriving _root_.Repr, BEq, DecidableEq

open Event

def is_refusal : Event → Bool
  | Event.map_refused _ => true
  | Event.spawn_refused _ => true
  | _ => false

def calls_in : List Event → List Event := without is_refusal

structure Buffer : Type where
  start : Pointer
  size : Nat
deriving _root_.Repr, BEq, DecidableEq

-- What a call's operands stand for.
structure Footprint : Type where
  arguments : List Nat
  sent : List Buffer
  filled : List Buffer
deriving _root_.Repr, BEq, DecidableEq

structure SystemCall : Type where
  -- A call first loads these two, which the trace doesn't show. For most calls they are empty.
  header : (operands : List Value) → Buffer
  list : (header : Bytes) → (operands : List Value) → Buffer
  -- The call is undefined if its operands have no footprint, or if it doesn't accept what is sent.
  footprint : (header list : Bytes) → (operands : List Value) → Option Footprint
  accepts : (sent : List (List Nat)) → Bool
  -- Only for a real exit. Its request ends the program, with its one argument as the status.
  exits : Bool
  -- What the platform may reply, given the trace so far.
  allows : (trace : List Event) → Exchange → Bool
  -- It may always give a reply that fills no buffer, such as an error.
  can_answer
    : (trace : List Event)
      → (request : SystemRequest)
      → ∃ result : ℤ,
          fits i32 result = true
          ∧ allows trace { request := request, received := [], result := result } = true

-- A call that waits for its reply.
structure OpenCall : Type where
  row : SystemCall
  request : SystemRequest
  filled : List Buffer

end Rattle.Denotation
