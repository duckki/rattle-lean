-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Decodes packed MIR according to rattle/compiler/mir/specs/Meaning.antt.

module

public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Tools.MIR.Reader

@[expose] public section
namespace Rattle.Codec
open Language

-- compiler/mir/src/ty.rt:14 (IntTy)
def getIntTy : Parser IntTy := do
  match ← byte with
  | 0 => return .u8
  | 1 => return .u16
  | 2 => return .u32
  | 3 => return .u64
  | 4 => return .u128
  | 5 => return .i8
  | 6 => return .i16
  | 7 => return .i32
  | 8 => return .i64
  | 9 => return .i128
  | tag => failureAt s!"invalid IntTy tag {tag}"

-- compiler/mir/src/ty.rt:58 (Format)
def getFormat : Parser Ieee.Format := do
  match ← byte with
  | 0 => return .binary32
  | 1 => return .binary64
  | tag => failureAt s!"invalid Format tag {tag}"

-- compiler/mir/src/operator.rt:18 (Mode)
def getMode : Parser Mode := do
  match ← byte with
  | 0 => return .strict
  | 1 => return .wrapping
  | 2 => return .saturating
  | 3 => return .any_nan
  | tag => failureAt s!"invalid Mode tag {tag}"

-- compiler/mir/src/operator.rt:26 (Rounding)
def getRounding : Parser Ieee.Rounding := do
  match ← byte with
  | 0 => return .toward_zero
  | 1 => return .toward_negative
  | 2 => return .toward_positive
  | 3 => return .ties_away
  | 4 => return .ties_even
  | tag => failureAt s!"invalid Rounding tag {tag}"

-- compiler/mir/src/operator.rt:35 (UnaryOp)
def getUnaryOp : Parser UnaryOp := do
  match ← byte with
  | 0 => return .neg
  | 1 => return .not
  | 2 => return .abs (← getMode)
  | 3 => return .leading_zeros
  | 4 => return .trailing_zeros
  | 5 => return .count_ones
  | 6 => return .swap_bytes
  | 7 => return .reverse_bits
  | 8 => return .is_nan
  | 9 => return .canonical
  | 10 => return .sqrt (← getMode)
  | 11 => return .to_whole (← getMode) (← getRounding)
  | tag => failureAt s!"invalid UnaryOp tag {tag}"

-- compiler/mir/src/operator.rt:51 (BinaryOp)
def getBinaryOp : Parser BinaryOp := do
  match ← byte with
  | 0 => return .add (← getMode)
  | 1 => return .sub (← getMode)
  | 2 => return .mul (← getMode)
  | 3 => return .div (← getMode)
  | 4 => return .rem (← getMode)
  | 5 => return .min (← getMode)
  | 6 => return .max (← getMode)
  | 7 => return .minimum (← getMode)
  | 8 => return .maximum (← getMode)
  | 9 => return .copy_sign
  | 10 => return .bit_and
  | 11 => return .bit_or
  | 12 => return .bit_xor
  | 13 => return .bit_nand
  | 14 => return .shl (← getMode)
  | 15 => return .shr (← getMode)
  | 16 => return .rotate_left
  | 17 => return .rotate_right
  | 18 => return .bit_deposit
  | 19 => return .bit_extract
  | 20 => return .carryless_mul
  | 21 => return .eq
  | 22 => return .ne
  | 23 => return .lt
  | 24 => return .le
  | 25 => return .gt
  | 26 => return .ge
  | 27 => return .three_way
  | tag => failureAt s!"invalid BinaryOp tag {tag}"

-- compiler/mir/src/operator.rt:84 (WideOp)
def getWideOp : Parser WideOp := do
  match ← byte with
  | 0 => return .overflowing_add
  | 1 => return .overflowing_sub
  | 2 => return .overflowing_mul
  | 3 => return .widening_mul
  | 4 => return .widening_carryless_mul
  | tag => failureAt s!"invalid WideOp tag {tag}"

-- compiler/mir/src/operator.rt:93 (BulkOp)
def getBulkOp : Parser BulkOp := do
  match ← byte with
  | 0 => return .copy_bytes
  | 1 => return .copy_nonoverlapping
  | 2 => return .fill_bytes
  | 3 => return .compare_bytes
  | tag => failureAt s!"invalid BulkOp tag {tag}"

-- compiler/mir/src/operator.rt:101 (Ordering)
def getOrdering : Parser Language.Ordering := do
  match ← byte with
  | 0 => return .acquire_release
  | 1 => return .seq_cst
  | tag => failureAt s!"invalid Ordering tag {tag}"

-- compiler/mir/src/body.rt:30 (AbortKind)
def getAbortKind : Parser AbortKind := do
  match ← byte with
  | 0 => return .user_abort
  | 1 => return .stack_overflow
  | 2 => return .heap_overflow
  | 3 => return .type_overflow
  | 4 => return .table_overflow
  | tag => failureAt s!"invalid AbortKind tag {tag}"

-- compiler/mir/src/ty.rt:66 (Ty)
def getTy : Parser Ty := do
  match ← byte with
  | 0 => return .unit
  | 1 => return .bool
  | 2 => return .usize
  | 3 => return .isize
  | 4 => return .raw_pointer
  | 5 => return .non_null
  | 6 => return .int (← getIntTy)
  | 7 => return .float (← getFormat)
  | 8 => return .maybe_nan (← getFormat)
  | 9 => return .generic (← u32)
  | tag => failureAt s!"invalid Ty tag {tag}"

-- compiler/mir/src/ty.rt:82 (Term)
def getTerm : Parser Term := do
  match ← byte with
  | 0 => return .type_term (← getTy)
  | 1 => return .type_term (.array (← getTy) (← word64))
  | 2 => return .type_term (.simd (← getTy) (← u32))
  | 3 => return .type_term (.maybe_uninit (← getTy))
  | 4 => return .named_term (← word64) (← packed u32)
  | 5 => return .const_term (← word64)
  | 6 => return .array_term (← u32) (← u32)
  | 7 => return .simd_term (← u32) (← u32)
  | 8 => return .impl_term (← word64) (← packed u32)
  | 9 => return .part_term (← u32) (← u32)
  | 10 => return .apply_term (← u32) (← packed u32)
  | tag => failureAt s!"invalid Term tag {tag}"

-- Meaning.name_of maps each byte to one character.
def getSystemCall : Parser String := do
  let bytes ← takeBytes (← word32)
  return String.ofList (bytes.data.toList.map fun b => Char.ofNat b.toNat)

-- compiler/mir/src/operator.rt:107 (Intrinsic)
def getIntrinsic : Parser Intrinsic := do
  match ← byte with
  | 0 => return .wide (← getWideOp) (← getTy)
  | 1 => return .funnel_shl
  | 2 => return .funnel_shr
  | 3 => return .select (← getTy)
  | 4 => return .repeat (← getTy)
  | 5 => return .black_box (← getTy)
  | 6 => return .transmute (← getTy) (← getTy)
  | 7 => return .prefetch
  | 8 => return .spin_loop
  | 9 => return .offset
  | 10 => return .distance
  | 11 => return .addr
  | 12 => return .with_addr
  | 13 => return .expose_provenance
  | 14 => return .with_exposed_provenance
  | 15 => return .map_pages
  | 16 => return .unmap_pages
  | 17 => return .atomic_load (← getOrdering) (← getTy)
  | 18 => return .atomic_store (← getOrdering) (← getTy)
  | 19 => return .swap (← getOrdering) (← getTy)
  | 20 => return .compare_exchange (← getOrdering) (← getTy)
  | 21 => return .fetch (← getBinaryOp) (← getOrdering) (← getTy)
  | 22 => return .fence
  | 23 => return .spawn
  | 24 => return .wait
  | 25 => return .wake
  | 26 => return .system_call (← getSystemCall)
  | 27 => return .remap_pages
  | tag => failureAt s!"invalid Intrinsic tag {tag}"

-- compiler/mir/src/rvalue.rt:16 (Operand)
def getOperand : Parser Operand := do
  match ← byte with
  | 0 => return .copy (← u32)
  | 1 => return .constant (← getTy) (← word64)
  | 2 => return .constant (← getTy) (← wide)
  | tag => failureAt s!"invalid Operand tag {tag}"

-- compiler/mir/src/rvalue.rt:42 (Projection)
def getProjection : Parser (Place → Place) := do
  match ← byte with
  | 0 =>
      let variant ← u32
      let index ← u32
      return fun place => .field_of place variant index
  | 1 =>
      let index ← getOperand
      return fun place => .element_of place index
  | 2 =>
      let count ← getOperand
      return fun place => .further place count
  | 3 => return .unaligned
  | tag => failureAt s!"invalid Projection tag {tag}"

def getPlace : Parser Place := do
  let base := Place.deref (← getOperand) (← getTy)
  return (← packed getProjection).foldl (fun place project => project place) base

-- compiler/mir/src/rvalue.rt:60 (GenericArg)
def getGenericArg : Parser GenericArg := do
  match ← byte with
  | 0 => return .known (← u32)
  | 1 => return .from_table (← getOperand)
  | 2 => return .table_part (← getOperand) (← u32)
  | tag => failureAt s!"invalid GenericArg tag {tag}"

-- compiler/mir/src/rvalue.rt:67 (FunctionRef)
def getFunctionRef : Parser FunctionRef := do
  match ← byte with
  | 0 => return .function (← word64) (← packed getGenericArg)
  | 1 => return .method (← getGenericArg) (← word64) (← u32) (← packed getGenericArg)
  | 2 => return .indirect (← getOperand)
  | 3 => return .indirect_c (← getOperand)
  | tag => failureAt s!"invalid FunctionRef tag {tag}"

-- compiler/mir/src/rvalue.rt:77 (Rvalue)
def getRvalue : Parser Rvalue := do
  match ← byte with
  | 0 => return .operand (← getOperand)
  | 1 => return .unary (← getUnaryOp) (← getTy) (← getOperand)
  | 2 => return .binary (← getBinaryOp) (← getTy) (← getOperand) (← getOperand)
  | 3 =>
      return .mul_add (← getMode) (← getTy) (← getOperand) (← getOperand) (← getOperand)
  | 4 => return .cast (← getTy) (← getTy) (← getOperand)
  | 5 => return .truncating_cast (← getTy) (← getTy) (← getOperand)
  | 6 => return .saturating_cast (← getTy) (← getTy) (← getOperand)
  | 7 => return .bit_cast (← getTy) (← getTy) (← getOperand)
  | 8 => return .rounding_cast (← getMode) (← getTy) (← getTy) (← getOperand)
  | 9 => return .choose_bits (← getFormat) (← getOperand)
  | 10 => return .construct (← getTy) (← u32) (← packed getOperand)
  | 11 => return .extract (← getOperand) (← u32) (← u32)
  | 12 => return .variant_of (← getOperand)
  | 13 => return .load (← getPlace)
  | 14 => return .address_of (← getPlace)
  | 15 => return .variant_at (← getPlace)
  | 16 => return .size_of (← getTy)
  | 17 => return .align_of (← getTy)
  | 18 => return .size_from (← getGenericArg)
  | 19 => return .align_from (← getGenericArg)
  | 20 => return .const_value (← u32)
  | 21 => return .is_same (← getGenericArg) (← getGenericArg)
  | 22 => return .function_pointer (← getFunctionRef)
  | 23 => return .c_function_pointer (← word64)
  | 24 => return .table_pointer (← u32)
  | 25 => return .static_pointer (← word64)
  | 26 => return .thread_local_pointer (← word64)
  | 27 => return .intrinsic (← getIntrinsic) (← packed getOperand)
  | tag => failureAt s!"invalid Rvalue tag {tag}"

-- compiler/mir/src/rvalue.rt:112 (Mask)
def getMask : Parser Mask := do
  match ← byte with
  | 0 => return .true_lanes (← getOperand)
  | 1 => return .top_bits (← getOperand)
  | 2 => return .set_bits (← getOperand)
  | 3 => return .first_lanes (← getOperand)
  | tag => failureAt s!"invalid Mask tag {tag}"

-- compiler/mir/src/rvalue.rt:120 (VectorOp)
def getVectorOp : Parser VectorOp := do
  match ← byte with
  | 0 => return .each_lane (← getRvalue)
  | 1 => return .all_ones_if (← getRvalue)
  | 2 => return .lane_indices
  | 3 => return .select (← getMask) (← getOperand) (← getOperand)
  | 4 => return .fold (← getBinaryOp) (← getOperand) (← getOperand)
  | 5 => return .get_lane (← getOperand) (← getOperand)
  | 6 => return .set_lane (← getOperand) (← getOperand) (← getOperand)
  | 7 => return .shuffle (← getOperand) (← getOperand) (← packed u32)
  | 8 => return .shuffle_by (← getOperand) (← getOperand) (← getOperand)
  | 9 => return .swizzle (← optionalField u32) (← getOperand) (← getOperand)
  | 10 => return .to_bools (← getMask)
  | 11 => return .to_bitmask (← getOperand)
  | 12 => return .from_array (← getOperand)
  | 13 => return .to_array (← getOperand)
  | 14 => return .reinterpret (← getOperand)
  | 15 => return .masked_load (← getMask) (← getOperand) (← getOperand)
  | 16 => return .gather (← getMask) (← getOperand) (← getOperand)
  | 17 => return .masked_store (← getMask) (← getOperand) (← getOperand)
  | 18 => return .scatter (← getMask) (← getOperand) (← getOperand)
  | 19 => return .sha256_rounds (← getOperand) (← getOperand)
  | 20 => return .sha256_schedule (← getOperand)
  | tag => failureAt s!"invalid VectorOp tag {tag}"

end Rattle.Codec
