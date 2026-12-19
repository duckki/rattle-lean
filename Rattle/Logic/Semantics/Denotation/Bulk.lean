-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Bulk.antt

module

public import Rattle.Logic.Semantics.Denotation.Context
public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Operators
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Denotation

open Rattle.Integers
open Rattle.Integers.ℤ
open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.BulkOp
open Rattle.Language.IntTy
open Rattle.Language.Endianness
open Rattle.Language.Byte
open Rattle.Language.Value
open Rattle.Language.Provenance

-- Copying, filling and comparing runs of bytes, as plain loads and stores at any alignment. A copy
-- keeps provenance and uninitialized bytes.
-- Some loads, and then one action.
inductive Transfer : Type where
  | loading : Pointer → (size : Nat) → (Bytes → Transfer) → Transfer
  | «finally» : Option Action → Transfer

open Transfer

def storing : Pointer → (size : Nat) → Bytes → Transfer
  | to, size, bytes =>
      Transfer.«finally» (performs (on_memory (store to size 1 bytes)) fun _ => some unit)

-- The first byte that differs decides, but every byte has to be initialized.
def comparing : (size : Nat) → (left right : Bytes) → Option Action
  | size, left, right => do
      let a ← read_number Endianness.big_endian size left
      let b ← read_number Endianness.big_endian size right
      gives (int IntTy.i8 (ordering (ℤ.pos a) (ℤ.pos b)))

def transfer_of : BulkOp → Pointer → Value → (size : Nat) → Option Transfer
  | BulkOp.copy_bytes, to, (ptr «from»), size =>
      some (Transfer.loading «from» size (storing to size))
  | BulkOp.copy_nonoverlapping, to, (ptr «from»), size =>
      only_if (not (overlap (range to.address size) (range «from».address size)))
        (Transfer.loading «from» size (storing to size))
  | BulkOp.fill_bytes, to, value, size =>
      Language.bind (as_number IntTy.u8 value)
        fun n => some (storing to size fun _ => byte n Provenance.no_provenance)
  | BulkOp.compare_bytes, left, (ptr right), size =>
      some
        (Transfer.loading left size
          fun a =>
            Transfer.loading right size fun b => Transfer.«finally» (comparing size a b))
  | _, _, _, _ => none

def bulk_transfer : Context → BulkOp → List Value → Option Transfer
  | context, op, [ptr first, second, size] =>
      Language.bind (as_usize context size) (transfer_of op first second)
  | _, _, _ => none

end Rattle.Denotation
