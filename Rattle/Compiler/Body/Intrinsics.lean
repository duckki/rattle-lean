-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/compiler/body/specs/Intrinsics.antt

module

public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rattle.Typed

open Language (Ty Local Operand TermIndex TraitId UnaryOp BinaryOp WideOp AbortKind)
open scoped Language

inductive OnLanes where
  | from_array
  | to_array
  | splat
  | cast
  | swizzle
  | select
  | select_bits
  | to_bitmask
  | each_mul_add
  | shuffle
  | each_unary (op : UnaryOp)
  | each_binary (op : BinaryOp)
  | compare (op : BinaryOp)
  | fold (op : BinaryOp)

inductive Intrinsic where
  | size_of
  | align_of
  | uninit
  | retype
  | forget
  | load
  | store
  | drop_in_place
  | bit_cast
  | truncating_cast
  | saturating_cast
  | rounding_cast
  | choose_bits
  | mul_add
  | load_unaligned
  | store_unaligned
  | select_one
  | reread
  | hide
  | table_of
  | is_same
  | size_from
  | align_from
  | drop_from
  | inputs
  | abort (kind : AbortKind)
  | unary (op : UnaryOp)
  | binary (op : BinaryOp)
  | wide (op : WideOp)
  | atomic (op : Ty → Language.Intrinsic)
  | bulk (op : Language.BulkOp)
  | of_mir (op : Language.Intrinsic)
  | on_lanes (op : OnLanes)

-- rattle/compiler/base/specs/Item.antt
def input_bounds_id : Language.StaticId := 2001

def nothing : Language.Rvalue := .operand (.constant .unit 0)

def has_atomics : Ty → Bool
  | .unit | .float _ | .maybe_nan _ | .generic _ | .int .u128 | .int .i128 => false
  | _ => true

def if_typed : Language.Intrinsic → Option Language.Intrinsic
  | .fetch _ _ .raw_pointer | .fetch _ _ .non_null | .fetch (.add _) _ .bool => none
  | it => some it

def bits_of : Operand → Option Nat
  | .constant _ bits => some bits
  | _ => none

-- A shuffle's indices are packed in eight-byte words, lowest byte first.
def byte_in (words : List Operand) (position : Nat) : Option Nat := do
  let word ← bits_of (← words[position / 8]?)
  return word / 2 ^ (position % 8 * 8) % 256

def bytes_in (words : List Operand) (count : Nat) : Option (List Nat) := do
  guard (count ≤ words.length * 8)
  (List.range count).mapM (byte_in words)

def vector_op (lane other : Ty) : List Operand → OnLanes → Option Language.VectorOp
  | [a], .from_array => some (.from_array a)
  | [a], .to_array => some (.to_array a)
  | [a], .splat => some (.each_lane (.operand a))
  | [a], .cast => some (.each_lane (.truncating_cast lane other a))
  | [a], .each_unary op => some (.each_lane (.unary op lane a))
  | [a], .to_bitmask => some (.to_bitmask a)
  | [a,b], .each_binary op => some (.each_lane (.binary op lane a b))
  | [a,b], .compare op => some (.all_ones_if (.binary op lane a b))
  | [a,b], .fold op => some (.fold op a b)
  | [a,b], .swizzle => some (.swizzle none a b)
  | [a,b,c], .select => some (.select (.top_bits a) b c)
  | [a,b,c], .select_bits => some (.select (.set_bits a) b c)
  | [a,b,c], .each_mul_add => some (.each_lane (.mul_add .any_nan lane a b c))
  | a :: b :: count :: w :: ws, .shuffle => do
      return .shuffle a b (← bytes_in (w :: ws) (← bits_of count))
  | _, _ => none

-- Each generic argument is available as a type and as a term.
def expand (drop_trait : TraitId) (cursor dest : Local) (op : Intrinsic)
    (args : List (Ty × TermIndex)) (operands : List Operand)
    : Option Language.Body :=
  let gives := fun value => some (Language.Statement.assign dest value ⨾ .skip)
  let drops :=
    fun witness target =>
      some
        (Language.Statement.call dest (.method witness drop_trait 0 []) [target] ⨾ .skip)
  match op, args, operands with
  | .size_of, [(ty,_)], [] => gives (.size_of ty)
  | .align_of, [(ty,_)], [] => gives (.align_of ty)
  | .uninit, [(ty,_)], [] => gives (.operand (.constant ty 0))
  | .retype, _, [value] => gives (.operand value)
  | .forget, _, _ => gives nothing
  | .inputs, _, _ => gives (.static_pointer input_bounds_id)
  | .load, [(ty,_)], [source] => gives (.load (.deref source ty))
  | .store, [(ty,_)], [target,value] =>
      some (.store (.deref target ty) value ⨾ .assign dest nothing ⨾ .skip)
  | .load_unaligned, [(ty,_)], [source] => gives (.load (.unaligned (.deref source ty)))
  | .store_unaligned, [(ty,_)], [target,value] =>
      some (.store (.unaligned (.deref target ty)) value ⨾ .assign dest nothing ⨾ .skip)
  | .select_one, [(ty,_)], [test,a,b] => gives (.intrinsic (.select ty) [test,a,b])
  | .reread, [(src,_),(ty,_)], [value] => gives (.intrinsic (.transmute src ty) [value])
  | .hide, [(ty,_)], [value] => gives (.intrinsic (.black_box ty) [value])
  | .drop_in_place, [_,(_,witness)], [target] => do
      return .assign cursor (.operand target) ⨾ (← drops (.known witness) (.copy cursor))
  | .bit_cast, [(src,_),(ty,_)], [value] => gives (.bit_cast src ty value)
  | .rounding_cast, [(src,_),(ty,_)], [value] =>
      gives (.rounding_cast .strict src ty value)
  | .choose_bits, (.maybe_nan format,_) :: _, [value] => gives (.choose_bits format value)
  | .size_from, _, [table] => gives (.size_from (.table_part table 0))
  | .align_from, _, [table] => gives (.align_from (.table_part table 0))
  | .drop_from, _, [table,target] => drops (.table_part table 1) target
  | .truncating_cast, [(src,_),(ty,_)], [value] => gives (.truncating_cast src ty value)
  | .saturating_cast, [(src,_),(ty,_)], [value] => gives (.saturating_cast src ty value)
  | .mul_add, [(ty,_)], [a,b,c] => gives (.mul_add .strict ty a b c)
  | .table_of, [_,(_,witness)], [] => gives (.table_pointer witness)
  | .is_same, _, [a,b] => gives (.is_same (.from_table a) (.from_table b))
  | .abort kind, _, _ => some (.abort kind ⨾ .skip)
  | .unary op, [(ty,_)], [value] => gives (.unary op ty value)
  | .binary op, [(ty,_)], [a,b] => gives (.binary op ty a b)
  | .wide op, _ :: (pair,_) :: _, xs => gives (.intrinsic (.wide op pair) xs)
  | .atomic op, [(ty,_)], xs => do
      guard (has_atomics ty)
      gives (.intrinsic (← if_typed (op ty)) xs)
  | .bulk op, _, [a,b,size] => some (.bulk dest op [a,b,size] ⨾ .skip)
  | .of_mir op, _, xs => gives (.intrinsic op xs)
  | .on_lanes it, (lane,_) :: (other,_) :: _, xs => do
      return .vector dest (← vector_op lane other xs it) ⨾ .skip
  | _, _, _ => none

end Rattle.Typed
