-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Intrinsics.antt

module

public import Rattle.Logic.Semantics.Denotation.Context
public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Layout
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Operators
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Denotation

open Request
open AtomicOp
open Invocation
open Builtin
open Rattle.Integers
open Rattle.Integers.ℤ
open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.Intrinsic
open Rattle.Language.IntTy
open Rattle.Language.Concrete
open Rattle.Language.Value
open Rattle.Language.Byte
open Rattle.Language.Provenance
open Rattle.Trees
open Rattle.Trees.Arity

-- The intrinsics.
def null : Pointer := { address := 0, provenance := Provenance.no_provenance }

-- A function pointer works only at the address that it was made with.
def as_callee : Value → Option Callee
  | .ptr ⟨address, Provenance.to_function origin callee⟩ =>
      only_if (eqb address origin) callee
  | _ => none

-- This is the only kind of pointer that foreign code can call.
def as_c_callee : Value → Option Callee
  | .ptr ⟨address, Provenance.to_c_function origin id⟩ =>
      only_if (eqb address origin) ({ id := id, generic_args := [] })
  | _ => none

def in_one_block : Provenance → Provenance → Bool
  | (Provenance.to_block a), (Provenance.to_block b) => eqb a b
  | _, _ => false

-- Atomics work on integers, Booleans and pointers, up to the target's size.
def atomic_layout (context : Context) : Ty → Option Layout
  | ty =>
      Language.bind (concrete context ty)
        ((fun
          | scalar Ty.unit => none
          | scalar (Ty.float _) => none
          | scalar (Ty.maybe_nan _) => none
          | scalar known_type =>
              Language.bind (scalar_layout context.declarations.target known_type)
                fun layout =>
                  only_if (leb layout.size context.declarations.target.max_atomic_size)
                    layout
          | _ => none))

def atomically (_context : Context)
    : Language.Ordering → Layout → Pointer
      → (o : AtomicOp) → (AtomicAnswer o → Option Value) → Option Action
  | order, layout, pointer, o =>
      performs (Builtin.on_world (Request.atomic order o pointer layout.size))

-- On a pointer, the operator changes the address by a `usize` and keeps the provenance.
def fetched (context : Context) : BinaryOp → (old operand : Value) → Option Value
  | op, (ptr pointer), value => do
      let address ←
        Language.bind (binary_value op (usize_value context pointer.address) value)
          (as_usize context)
      some (ptr ({ pointer with address := address }))
  | op, old, value => binary_value op old value

def moved_by (context : Context) : Pointer → (bytes : ℤ) → Pointer
  | pointer, bytes =>
      {
        pointer with
          address :=
            modulo (ℤ.pos pointer.address +ℤ bytes)
              (address_space context.declarations.target)
      }

def as_word (context : Context) : Value → Option ℤ
  | int ty n =>
      only_if (eqb_IntTy (unsigned_of ty) (unsigned_word context.declarations.target)) n
  | _ => none

def as_struct (context : Context) : Concrete → Option Concrete
  | Concrete.instance_of id arguments =>
      Language.bind (context.declarations.types id)
        fun definition =>
          only_if (eqb (List.length definition.variants) 1)
            (Concrete.instance_of id arguments)
  | _ => none

def waiting (_context : Context)
    : Pointer → (expected : Value) → (has_timeout : Bool) → Option Action
  | pointer, value, has_timeout => do
      let expected ← as_number IntTy.u32 value
      performs (Builtin.on_world (wait pointer expected has_timeout)) fun _ => some unit

def updating (context : Context)
    : BinaryOp → Language.Ordering → Ty → Pointer → Value → Option Action
  | op, order, ty, pointer, value => do
      let layout ← atomic_layout context ty
      let change :=
        fun (old : Bytes) =>
          Language.bind
            (Language.bind (layout.decode old) fun it => fetched context op it value)
            (layout.encode 0)
      -- Trying it on zero checks the operand's type, and rules out a `non_null`. After that it fails
      -- only on invalid bytes, which fault when they are decoded as the result.
      let _ ← cond (can_fetch op) (change fun _ => byte 0 Provenance.no_provenance) none
      atomically context order layout pointer
        (update
          fun old =>
            (match (change old) with
              | some new => new
              | none => fun _ => uninit)) layout.decode

def intrinsic_action (context : Context) : Intrinsic → List Value → Option Action
  | (wide op pair), operands => do
      let ty ← Language.bind (concrete context pair) (as_struct context)
      let fields ← wide_values op operands
      gives (Value.aggregate ty 0 (to_values fields))
  | Intrinsic.funnel_shl, operands => funnel_value true operands >>= gives
  | Intrinsic.funnel_shr, operands => funnel_value false operands >>= gives
  | (Intrinsic.select ty), [Value.bool condition, a, b] =>
      cond (has_type context a ty && has_type context b ty) (gives (cond condition a b))
        none
  -- An array of this type, with the value in every element.
  | (Intrinsic.«repeat» ty), [value] =>
      Language.bind (concrete context ty)
        ((fun
          | Concrete.array_of element count =>
              Language.bind (layout_of context.declarations element)
                fun layout =>
                  Language.bind (layout.encode 0 value)
                    fun _ =>
                      gives
                        (Value.aggregate (Concrete.array_of element count) 0
                          (to_values (Language.«repeat» count value)))
          | _ => none))
  -- As if the value were stored, and then loaded at another type of its size.
  | (Intrinsic.transmute «from» to), [value] => do
      let old ← type_layout context «from»
      let new ← type_layout context to
      let result :=
        fun (nans : Nat) =>
          cond (eqb old.size new.size) (Language.bind (old.encode nans value) new.decode)
            none
      cond (has_nan value) (some (Node.choose Arity.ω result)) (result 0 >>= gives)
  -- These three are hints to a backend.
  | (Intrinsic.black_box ty), [value] =>
      cond (has_type context value ty) (gives value) none
  | Intrinsic.prefetch, [ptr _] => gives unit
  | Intrinsic.spin_loop, [] => gives unit
  -- These two count bytes, as an `isize`, and neither shows where a block is.
  | offset, [ptr pointer, int ty bytes] =>
      cond (eqb_IntTy ty (signed_word context.declarations.target))
        (gives (ptr (moved_by context pointer bytes))) none
  | Intrinsic.distance, [ptr to, ptr «from» ] =>
      let ty := signed_word context.declarations.target;
      cond (in_one_block to.provenance «from».provenance || eqb to.address «from».address)
        (gives (int ty (wrap ty (difference to.address «from».address)))) none
  | Intrinsic.addr, [ptr pointer] => gives (usize_value context pointer.address)
  -- A pointer may hold any address. Only an access has to be inside its block.
  | Intrinsic.with_addr, [ptr pointer, value] => do
      let address ← as_usize context value
      gives (ptr ({ pointer with address := address }))
  | Intrinsic.expose_provenance, [ptr pointer] =>
      performs (on_memory (MemoryOp.expose pointer))
        fun _ => some (usize_value context pointer.address)
  | Intrinsic.with_exposed_provenance, [value] => do
      let address ← as_usize context value
      performs (on_memory (MemoryOp.find_exposed address))
        fun pointer => some (ptr pointer)
  | Intrinsic.map_pages, [value] => do
      let size ← as_usize context value
      performs (on_memory (map_pages size))
        ((fun
          | some pointer => some (ptr pointer)
          | none => some (ptr null)))
  | Intrinsic.unmap_pages, [ptr pointer, value] => do
      let size ← as_usize context value
      performs (on_memory (unmap_pages pointer size)) fun _ => some unit
  | Intrinsic.remap_pages, [ptr pointer, old, new] => do
      let size ← as_usize context old
      let new_size ← as_usize context new
      performs (Builtin.on_world (remap_pages pointer size new_size))
        ((fun
          | some moved => some (ptr moved)
          | none => some (ptr null)))
  | (Intrinsic.atomic_load order ty), [ptr pointer] => do
      let layout ← atomic_layout context ty
      atomically context order layout pointer atomic_load layout.decode
  | (Intrinsic.atomic_store order ty), [ptr pointer, value] => do
      let layout ← atomic_layout context ty
      let new ← layout.encode 0 value
      atomically context order layout pointer (atomic_store new) fun _ => some unit
  -- These three give the old value.
  | (Intrinsic.swap order ty), [ptr pointer, value] => do
      let layout ← atomic_layout context ty
      let new ← layout.encode 0 value
      atomically context order layout pointer (swap new) layout.decode
  | (Intrinsic.compare_exchange order ty), [ptr pointer, old_value, new_value] => do
      let layout ← atomic_layout context ty
      let expected ←
        Language.bind (layout.encode 0 old_value)
          (read_number context.declarations.target.endianness layout.size)
      let new ← layout.encode 0 new_value
      atomically context order layout pointer (compare_exchange expected new)
        layout.decode
  | (Intrinsic.fetch op order ty), [ptr pointer, value] =>
      updating context op order ty pointer value
  | Intrinsic.fence, [] => performs (Builtin.on_world fence) fun _ => some unit
  -- A thread's function takes one pointer and returns `()`. Joining is left to a library.
  | Intrinsic.spawn, [entry, ptr argument, stack_size] => do
      let callee ← as_callee entry
      let size ← as_number IntTy.u64 stack_size
      performs (spawn (call callee [ptr argument] (scalar Ty.unit)) size)
        fun started => some (Value.bool started)
  | Intrinsic.wait, [ptr pointer, expected] => waiting context pointer expected false
  -- The machine has no clock, so it ignores the timeout's length. Zero is a hint to let other
  -- threads run.
  | Intrinsic.wait, [ptr pointer, expected, nanoseconds] =>
      Language.bind (as_number IntTy.u64 nanoseconds)
        fun _ => waiting context pointer expected true
  | Intrinsic.wake, [ptr pointer] =>
      performs (Builtin.on_world (wake pointer.address none)) fun _ => some unit
  -- The count is unsigned, so a backend may have to clamp it.
  | Intrinsic.wake, [ptr pointer, value] => do
      let count ← as_number IntTy.u32 value
      performs (Builtin.on_world (wake pointer.address (some count))) fun _ => some unit
  -- The result is an `isize`. `Platform.antt` has the rest.
  | (Intrinsic.system_call name), operands =>
      let ty := signed_word context.declarations.target;
      performs (system_call name operands) fun result => some (int ty result)
  | _, _ => none

end Rattle.Denotation
