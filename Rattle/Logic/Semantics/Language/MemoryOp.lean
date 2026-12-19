-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/MemoryOp.antt

module

public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

-- What a function can ask of memory. The `memory` library says what each operation does.
inductive MemoryOp : Type where
  | load : Pointer → (size align : Nat) → MemoryOp
  | store : Pointer → (size align : Nat) → Bytes → MemoryOp
  | allocate_stack : (size align : Nat) → MemoryOp
  | free_stack : Pointer → (size : Nat) → MemoryOp
  | free_thread_local : Pointer → (size : Nat) → MemoryOp
  -- Zeroed pages from the platform. An allocator is a library over these.
  | map_pages : (size : Nat) → MemoryOp
  | unmap_pages : Pointer → (size : Nat) → MemoryOp
  | expose : Pointer → MemoryOp
  | find_exposed : (address : Nat) → MemoryOp
  | find_static : StaticId → MemoryOp

open MemoryOp

def MemoryAnswer : MemoryOp → Type
  | load _ _ _ => Bytes
  | MemoryOp.allocate_stack _ _ => Pointer
  | map_pages _ => Option Pointer
  | MemoryOp.find_exposed _ => Pointer
  | MemoryOp.find_static _ => Pointer
  | _ => Unit

end Rattle.Language
