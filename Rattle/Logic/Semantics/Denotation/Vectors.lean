-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Vectors.antt

module

public import Rattle.Logic.Semantics.Denotation.Context
public import Rattle.Logic.Semantics.Denotation.Expressions
public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Denotation.Sha256
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Operators
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Denotation

open Rattle.Integers
open Rattle.Integers.ℤ
open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.VectorOp
open Rattle.Language.Mask
open Rattle.Language.Ty (simd array)
open Rattle.Language.Rvalue
open Rattle.Language.Intrinsic
open Rattle.Language.IntTy
open Rattle.Language.Concrete
open Rattle.Language.Value
open Rattle.Trees
open Rattle.Trees.Node

-- What the operations on vectors mean. Most are a list of scalar actions, one for each lane.
structure Plan : Type where
  lanes : List (Option Action)
  result : List Value → Value  -- from what those actions give

def just : Value → Option Plan
  | value => some ({ lanes := [], result := fun _ => value })

def just_words : List Nat → Option Plan
  | words =>
      just
        (Value.aggregate
          (Concrete.simd_of (scalar (Ty.int IntTy.u32)) (List.length words)) 0
          (to_values (List.map (fun n => int IntTy.u32 (ℤ.pos n)) words)))

def for_lanes : (count : Nat) → ((lane : Nat) → Option Action) → List (Option Action)
  | 0, _ => []
  | (Nat.succ count), action =>
      action 0 :: for_lanes count fun lane => action (Nat.succ lane)

structure Vector : Type where
  lane_type : Ty
  values : List Value

def as_vector : Value → Option Vector
  | (Value.aggregate (Concrete.simd_of (scalar ty) _) _ values) =>
      some ({ lane_type := ty, values := from_values values })
  | _ => none

-- A lane of a vector that has `count` of them. Anything else stands for itself.
def lane_of : (count lane : Nat) → Value → Option Value
  | count, lane, value =>
      (match (as_vector value) with
        | some it => cond (eqb (List.length it.values) count) it.values[lane]? none
        | none => some value)

def as_index : Value → Option Nat
  | (int _ (ℤ.pos n)) => some n
  | _ => none

def top_bit : Value → Option Bool
  | int ty n => some (leb (2 ^ (width ty - 1)) (to_bits ty n))
  | _ => none

def as_all_ones : Ty → Action → Option Action
  | (Ty.int ty), (Node.ret (Value.bool holds)) =>
      gives (int ty (from_bits ty (cond holds (2 ^ width ty - 1) 0)))
  | _, _ => none

def fold_from : BinaryOp → Value → List Value → Option Value
  | _, so_far, [] => some so_far
  | operator, so_far, (next :: rest) =>
      Language.bind (binary_value operator so_far next)
        fun value => fold_from operator value rest

-- The operand, if any, whose NaNs need bits.
def becomes_bytes : VectorOp → Option Operand
  | VectorOp.reinterpret source => some source
  | VectorOp.masked_store _ _ source => some source
  | VectorOp.scatter _ _ source => some source
  | _ => none

def bitmask : List Bool → Nat
  | [] => 0
  | first :: rest => cond first 1 0 + 2 * bitmask rest

def read_vector (context : Context) (locals : Locals) (_destination : Ty) (_nans : Nat)
    : Operand → Option Vector
  | source => Language.bind (read context locals source) as_vector

def read_lane (context : Context) (locals : Locals) (_destination : Ty) (_nans : Nat)
    : Operand → (count lane : Nat) → Option Value
  | source, count, lane => Language.bind (read context locals source) (lane_of count lane)

def read_lane_as (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : Ty → Operand → (count lane : Nat) → Option Value
  | ty, source, count, lane =>
      Language.bind (read_lane context locals destination nans source count lane)
        fun value => only_if (has_type context value ty) value

def is_active (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : Mask → (count lane : Nat) → Option Bool
  | (Mask.true_lanes source), count, lane =>
      Language.bind (read_lane context locals destination nans source count lane) as_bool
  | (Mask.top_bits source), count, lane =>
      Language.bind (read_lane context locals destination nans source count lane) top_bit
  | (Mask.set_bits source), _, lane =>
      Language.bind (read context locals source)
        ((fun
          | int ty (ℤ.pos bits) =>
              only_if (not (is_signed ty) && ltb lane (width ty))
                (eqb (bits / 2 ^ lane % 2) 1)
          | _ => none))
  | (Mask.first_lanes source), _, lane =>
      Language.bind (Language.bind (read context locals source) as_index)
        fun active => some (ltb lane active)

def in_lane (context : Context) (locals : Locals) (_destination : Ty) (_nans : Nat)
    : Rvalue → (count lane : Nat) → Option Action
  | rvalue, count, lane =>
      cond (works_on_lanes rvalue)
        (evaluate context
          (fun «local» => Language.bind (locals «local») (lane_of count lane)) rvalue)
        none

-- Where a lane is in memory. It only has to be aligned as a scalar is.
def lane_pointer (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : (is_scattered : Bool)
      → (pointer : Operand)
      → (count lane size : Nat)
      → Option Pointer
  | true, source, count, lane, _ =>
      Language.bind (read_lane context locals destination nans source count lane)
        as_pointer
  | false, source, _, lane, size =>
      Language.bind (Language.bind (read context locals source) as_pointer)
        fun first => some (offset_by first (lane * size))

-- Makes a vector of the destination's type.
def build (context : Context) (_locals : Locals) (destination : Ty) (_nans : Nat)
    : ((lane_type : Ty) → (count lane : Nat) → Option Action) → Option Plan
  | action =>
      Language.bind (concrete context destination)
        ((fun
          | Concrete.simd_of (scalar ty) count =>
              some
                ({
                  lanes := for_lanes count (action ty count),
                  result :=
                    fun values =>
                      Value.aggregate (Concrete.simd_of (scalar ty) count) 0
                        (to_values values)
                })
          | _ => none))

def shuffled (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : (first second : Operand) → ((count lane : Nat) → Option Nat) → Option Plan
  | first, second, index_for =>
      build context locals destination nans
        fun _ count lane => do
          let a ← read_vector context locals destination nans first
          let b ← read_vector context locals destination nans second
          let index ← index_for count lane
          cond (same_type (scalar a.lane_type) (scalar b.lane_type))
            ((a.values ++ b.values)[index]? >>= gives) none

def loads (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : (is_scattered : Bool) → Mask → (pointer fallback : Operand) → Option Plan
  | is_scattered, mask, pointer, fallback =>
      build context locals destination nans
        fun ty count lane => do
          let active ← is_active context locals destination nans mask count lane
          let other ← read_lane_as context locals destination nans ty fallback count lane
          let layout ← type_layout context ty
          let address ←
            lane_pointer context locals destination nans is_scattered pointer count lane
              layout.size
          cond active
            (performs (on_memory (load address layout.size layout.align)) layout.decode)
            (gives other)

def stores (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : (is_scattered : Bool) → Mask → (pointer source : Operand) → Option Plan
  | is_scattered, mask, pointer, source => do
      let it ← read_vector context locals destination nans source
      let layout ← type_layout context it.lane_type
      let count := List.length it.values
      let lanes :=
        for_lanes count
          fun lane => do
            let active ← is_active context locals destination nans mask count lane
            let address ←
              lane_pointer context locals destination nans is_scattered pointer count lane
                layout.size
            let bytes ←
              Language.bind it.values[lane]?
                (layout.encode (nans / 256 ^ (lane * layout.size)))
            cond active
              (performs (on_memory (store address layout.size layout.align bytes))
                fun _ => some unit)
              (gives unit)
      some ({ lanes := lanes, result := fun _ => unit })

def read_numbers (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : IntTy → Operand → Option (List Nat)
  | ty, source =>
      Language.bind (read_vector context locals destination nans source)
        fun it => traverse (as_number ty) it.values

def read_words (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : (count : Nat) → Operand → Option (List Nat)
  | count, source =>
      Language.bind (read_numbers context locals destination nans IntTy.u32 source)
        fun words => only_if (eqb (List.length words) count) words

def plan_for (context : Context) (locals : Locals) (destination : Ty) (nans : Nat)
    : VectorOp → Option Plan
  | VectorOp.each_lane rvalue =>
      build context locals destination nans
        fun _ => in_lane context locals destination nans rvalue
  | VectorOp.all_ones_if test =>
      build context locals destination nans
        fun ty count lane =>
          Language.bind (in_lane context locals destination nans test count lane)
            (as_all_ones ty)
  | VectorOp.lane_indices =>
      build context locals destination nans
        fun ty _ lane =>
          (match ty with
            | Ty.int own => gives (int own (ℤ.pos lane))
            | _ => none)
  | VectorOp.select mask on_true on_false =>
      build context locals destination nans
        fun ty count lane => do
          let active ← is_active context locals destination nans mask count lane
          let a ← read_lane_as context locals destination nans ty on_true count lane
          let b ← read_lane_as context locals destination nans ty on_false count lane
          gives (cond active a b)
  | VectorOp.fold operator start source => do
      let it ← read_vector context locals destination nans source
      let first ← read context locals start
      let total ← fold_from operator first it.values
      some
        ({
          lanes := [gives_in (binary_mode operator) total],
          result := fun values => List.getD values 0 unit
        })
  | VectorOp.get_lane source position => do
      let it ← read_vector context locals destination nans source
      let index ← Language.bind (read context locals position) as_index
      it.values[index]? >>= just
  | VectorOp.set_lane source position new =>
      build context locals destination nans
        fun ty count lane => do
          let index ← Language.bind (read context locals position) as_index
          let old ← read_lane_as context locals destination nans ty source count lane
          let value ← read context locals new
          cond (ltb index count) (gives (cond (eqb lane index) value old)) none
  | VectorOp.shuffle first second indices =>
      shuffled context locals destination nans first second
        fun count lane => cond (eqb (List.length indices) count) indices[lane]? none
  | VectorOp.shuffle_by first second indices =>
      shuffled context locals destination nans first second
        fun count lane =>
          Language.bind (read_lane context locals destination nans indices count lane)
            as_index
  | VectorOp.swizzle block table indices =>
      build context locals destination nans
        fun _ count lane => do
          let it ← read_vector context locals destination nans table
          let index ←
            Language.bind (read_lane context locals destination nans indices count lane)
              as_index
          let nothing ←
            (match it.lane_type with
              | Ty.int own => some (int own (ℤ.pos 0))
              | _ => none)
          let entries ←
            (match block with
              | some size =>
                  only_if (eqb (List.length it.values) count && eqb (count % size) 0)
                    (List.take size (List.drop (lane / size * size) it.values))
              | none => some it.values)
          gives (List.getD entries index nothing)
  | VectorOp.to_bitmask mask => do
      let active ←
        Language.bind (read_vector context locals destination nans mask)
          fun it =>
            traverse (B := Bool)
              ((fun
                | Value.bool holds => some holds
                | other => top_bit other))
              it.values
      cond (leb (List.length active) 64) (just (int IntTy.u64 (ℤ.pos (bitmask active))))
        none
  | VectorOp.to_bools mask =>
      build context locals destination nans
        fun _ count lane =>
          Language.bind (is_active context locals destination nans mask count lane)
            fun active => gives (Value.bool active)
  | VectorOp.from_array source =>
      Language.bind (read context locals source)
        ((fun
          | Value.aggregate (Concrete.array_of lane count) _ values =>
              just (Value.aggregate (Concrete.simd_of lane count) 0 values)
          | _ => none))
  | VectorOp.to_array source =>
      Language.bind (read context locals source)
        ((fun
          | Value.aggregate (Concrete.simd_of lane count) _ values =>
              just (Value.aggregate (Concrete.array_of lane count) 0 values)
          | _ => none))
  | VectorOp.reinterpret source => do
      let it ← read_vector context locals destination nans source
      let old ← type_layout context (simd it.lane_type (List.length it.values))
      let new ← type_layout context destination
      let value ← read context locals source >>= old.encode nans >>= new.decode
      cond (eqb old.size new.size && is_some (as_vector value)) (just value) none
  | VectorOp.masked_load mask pointer fallback =>
      loads context locals destination nans false mask pointer fallback
  | VectorOp.gather mask pointers fallback =>
      loads context locals destination nans true mask pointers fallback
  | VectorOp.masked_store mask pointer source =>
      stores context locals destination nans false mask pointer source
  | VectorOp.scatter mask pointers source =>
      stores context locals destination nans true mask pointers source
  | VectorOp.sha256_rounds state words => do
      let variables ← read_words context locals destination nans 8 state
      let sums ← read_words context locals destination nans 4 words
      just_words (rounds variables sums)
  | VectorOp.sha256_schedule words =>
      Language.bind (read_words context locals destination nans 16 words)
        fun earlier => just_words (schedule earlier)

end Rattle.Denotation
