-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Value.antt

module

public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Types

@[expose] public section
namespace Rattle.Language

open Rattle.Ieee
open Rattle.Ieee.Format
open Rattle.Integers
open Rattle.Integers.ℤ
open IntTy
open Concrete

-- The values that a program computes with.
def width : IntTy → Nat
  | IntTy.u8 => 8
  | IntTy.u16 => 16
  | IntTy.u32 => 32
  | IntTy.u64 => 64
  | IntTy.u128 => 128
  | IntTy.i8 => 8
  | IntTy.i16 => 16
  | IntTy.i32 => 32
  | IntTy.i64 => 64
  | IntTy.i128 => 128

def is_signed : IntTy → Bool
  | IntTy.u8 => false
  | IntTy.u16 => false
  | IntTy.u32 => false
  | IntTy.u64 => false
  | IntTy.u128 => false
  | _ => true

def unsigned_of : IntTy → IntTy
  | IntTy.u8 => IntTy.u8
  | IntTy.u16 => IntTy.u16
  | IntTy.u32 => IntTy.u32
  | IntTy.u64 => IntTy.u64
  | IntTy.u128 => IntTy.u128
  | IntTy.i8 => IntTy.u8
  | IntTy.i16 => IntTy.u16
  | IntTy.i32 => IntTy.u32
  | IntTy.i64 => IntTy.u64
  | IntTy.i128 => IntTy.u128

def min_value : IntTy → ℤ
  | ty => cond (is_signed ty) (negative (2 ^ (width ty - 1))) (ℤ.pos 0)

def max_value : IntTy → ℤ
  | ty => ℤ.pos (cond (is_signed ty) (2 ^ (width ty - 1)) (2 ^ width ty) - 1)

def fits : IntTy → ℤ → Bool
  | ty, n => leb_ℤ (min_value ty) n && leb_ℤ n (max_value ty)

-- Two's complement.
def to_bits : IntTy → ℤ → Nat
  | ty, n => modulo n (2 ^ width ty)

def from_bits : IntTy → Nat → ℤ
  | ty, bits => cond (fits ty (ℤ.pos bits)) (ℤ.pos bits) (difference bits (2 ^ width ty))

def eqb_IntTy : IntTy → IntTy → Bool
  | a, b => eqb (width a) (width b) && beq (is_signed a) (is_signed b)

-- The integer type of a float's bits.
def bits_type : Ieee.Format → IntTy
  | Format.binary32 => IntTy.u32
  | Format.binary64 => IntTy.u64

def eqb_Format : Ieee.Format → Ieee.Format → Bool
  | a, b => eqb_IntTy (bits_type a) (bits_type b)

structure Callee : Type where
  id : FunctionId
  generic_args : List Concrete
  deriving _root_.Repr, BEq, DecidableEq

def same_callee : Callee → Callee → Bool
  | a, b =>
      same_type (Concrete.witness_of a.id (to_args a.generic_args)) (Concrete.witness_of b.id (to_args b.generic_args))

-- Names one allocation. Ids are never reused, though addresses are.
abbrev BlockId : Type := Nat

-- What a pointer may be used for. `origin` is the address that it was made with.
inductive Provenance : Type where
  | no_provenance : Provenance
  | to_block : BlockId → Provenance
  | to_function : (origin : Nat) → Callee → Provenance
  | to_c_function : (origin : Nat) → FunctionId → Provenance
  | to_table : (origin : Nat) → (witness : Concrete) → Provenance
  deriving _root_.Repr, BEq, DecidableEq

open Provenance

structure Pointer : Type where
  address : Nat
  provenance : Provenance
  deriving _root_.Repr, BEq, DecidableEq

-- A stored pointer's provenance travels with each of its bytes.
inductive Byte : Type where
  | uninit : Byte
  | byte : (number : Nat) → Provenance → Byte
  deriving _root_.Repr, BEq, DecidableEq

open Byte

mutual
  inductive Value : Type where
    | unit : Value
    | bool : Bool → Value
    | int : IntTy → ℤ → Value
    | float : Ieee.Format → (bits : Nat) → Value
    | maybe_nan : Ieee.Format → (bits : Option Nat) → Value  -- `none` is its NaN
    | ptr : Pointer → Value
    | any_bytes : Concrete → List Byte → Value  -- a `maybe_uninit` of that type
    | aggregate : Concrete → (variant : Nat) → Values → Value
    deriving _root_.Repr, BEq, DecidableEq

  inductive Values : Type where
    | no_values : Values
    | next_value : Value → Values → Values
    deriving _root_.Repr, BEq, DecidableEq
end

open Value Values

-- Whether a value has a NaN with no bits anywhere in it.
mutual
  def has_nan : Value → Bool
    | maybe_nan _ none => true
    | Value.aggregate _ _ fields => have_nan fields
    | _ => false

  def have_nan : Values → Bool
    | Values.no_values => false
    | Values.next_value first rest => has_nan first || have_nan rest
end

def to_values : List Value → Values
  | [] => Values.no_values
  | first :: rest => Values.next_value first (to_values rest)

def from_values : Values → List Value
  | Values.no_values => []
  | Values.next_value first rest => first :: from_values rest

end Rattle.Language
