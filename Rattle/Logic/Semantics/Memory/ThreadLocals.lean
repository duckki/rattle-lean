-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/memory/src/ThreadLocals.antt

module

public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Memory.Memory
public import Rattle.Logic.Semantics.Memory.Result

@[expose] public section
namespace Rattle.Memory

open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.Byte
open Rattle.Language.Provenance
open BlockKind
open Result

-- Each thread's own statics, and what it does with them when it ends.
def is_copy_of : StaticId → ThreadId → Block → Bool
  | id, me, block =>
      (match block.kind with
        | thread_local own owner => eqb own id && eqb owner me
        | _ => false)

-- The thread's copy, which is made at `address` if it has none yet.
def own_copy
    : Target → ThreadId → StaticId
      → (size align address : Nat) → Memory → Result (Pointer × Memory)
  | target, me, id, size, align, address, memory =>
      (match (find_block (is_copy_of id me) 0 memory) with
        | some found => done (pointer_into found.1 found.2.addresses.start, memory)
        | none =>
            allocate target
              (new_block (thread_local id me) (range address size)
                fun _ => byte 0 Provenance.no_provenance) align memory)

-- A thread that has returned frees its copies, in any order.
def cleanup : ThreadId → BlockId → Block → Option MemoryOp
  | me, id, block =>
      (match block.kind with
        | thread_local _ owner =>
            only_if (eqb owner me && block.live)
              (MemoryOp.free_thread_local (pointer_into id block.addresses.start)
                block.addresses.size)
        | _ => none)

end Rattle.Memory
