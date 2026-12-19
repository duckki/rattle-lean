-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Operators.antt

module

public import Rattle.Logic.Semantics.Ieee.Arithmetic
public import Rattle.Logic.Semantics.Ieee.Bits
public import Rattle.Logic.Semantics.Ieee.Compare
public import Rattle.Logic.Semantics.Ieee.Convert
public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Bits
public import Rattle.Logic.Semantics.Language.Floats
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

open Rattle.Ieee
open Rattle.Integers
open Rattle.Integers.ℤ
open UnaryOp (
  abs leading_zeros trailing_zeros count_ones swap_bytes reverse_bits canonical
)
open BinaryOp
open Mode
open IntTy
open WideOp
open Value
open Provenance

-- What the operators compute. `none` is undefined behavior, which a function's proof rules out.
--
-- A strict operator is undefined if an integer overflows, is divided by zero, or is shifted by a
-- negative amount or by its width or more. So is a plain cast that would change the number.
-- `Floats.antt` says what happens at a NaN.
-- An exact result, which has to fit its type.
def exact : IntTy → ℤ → Option Value
  | ty, n => only_if (fits ty n) (int ty n)

-- A result that is truncated to its type's width.
def wrap : IntTy → ℤ → ℤ
  | ty, n => from_bits ty (to_bits ty n)

def clamp : IntTy → ℤ → ℤ
  | ty, n => cond (fits ty n) n (cond (ltb_ℤ n (ℤ.pos 0)) (min_value ty) (max_value ty))

def int_result : Mode → IntTy → ℤ → Option Value
  | strict, ty, n => exact ty n
  | wrapping, ty, n => some (int ty (wrap ty n))
  | Mode.saturating, ty, n => some (int ty (clamp ty n))
  | Mode.any_nan, _, _ => none

def bitwise : (Nat → Nat → Nat) → IntTy → ℤ → ℤ → ℤ
  | f, ty, a, b => from_bits ty (f (to_bits ty a) (to_bits ty b))

-- Both `MIN / -1` and `MIN % -1` overflow.
def quotient : Mode → IntTy → ℤ → ℤ → Option Value
  | mode, ty, a, b => cond (eqb_ℤ b (ℤ.pos 0)) none (int_result mode ty (a /ℤ b))

def shift : Mode → IntTy → (amount : ℤ) → (Nat → ℤ) → Option Value
  | strict, ty, (ℤ.pos amount), f => only_if (ltb amount (width ty)) (int ty (f amount))
  | wrapping, ty, amount, f => some (int ty (f (modulo amount (width ty))))
  | _, _, _, _ => none

def rotated : IntTy → ℤ → (to_the_right : ℤ) → Value
  | ty, a, amount =>
      int ty
        (from_bits ty
          (rotated_right (width ty) (to_bits ty a) (modulo amount (width ty))))

def ordering : ℤ → ℤ → ℤ
  | a, b => cond (ltb_ℤ a b) (ℤ.negsuc 0) (ℤ.pos (cond (ltb_ℤ b a) 1 0))

def comparison : BinaryOp → ℤ → ℤ → Option Value
  | BinaryOp.eq, a, b => some (Value.bool (eqb_ℤ a b))
  | BinaryOp.ne, a, b => some (Value.bool (not (eqb_ℤ a b)))
  | BinaryOp.lt, a, b => some (Value.bool (ltb_ℤ a b))
  | BinaryOp.le, a, b => some (Value.bool (leb_ℤ a b))
  | BinaryOp.gt, a, b => some (Value.bool (ltb_ℤ b a))
  | BinaryOp.ge, a, b => some (Value.bool (leb_ℤ b a))
  | BinaryOp.three_way, a, b => some (int IntTy.i8 (ordering a b))
  | _, _, _ => none

def int_binary : BinaryOp → IntTy → ℤ → ℤ → Option Value
  | (BinaryOp.add mode), ty, a, b => int_result mode ty (a +ℤ b)
  | (BinaryOp.sub mode), ty, a, b => int_result mode ty (a -ℤ b)
  | (BinaryOp.mul mode), ty, a, b => int_result mode ty (a *ℤ b)
  | (BinaryOp.div mode), ty, a, b => quotient mode ty a b
  | (BinaryOp.rem mode), ty, a, b =>
      bind (quotient mode ty a b) fun _ => some (int ty (a %ℤ b))
  | (BinaryOp.min strict), ty, a, b => some (int ty (cond (ltb_ℤ b a) b a))
  | (BinaryOp.max strict), ty, a, b => some (int ty (cond (ltb_ℤ a b) b a))
  | bit_and, ty, a, b => some (int ty (bitwise Nat.land ty a b))
  | bit_or, ty, a, b => some (int ty (bitwise Nat.lor ty a b))
  | bit_xor, ty, a, b => some (int ty (bitwise Nat.xor ty a b))
  | BinaryOp.bit_nand, ty, a, b =>
      some (int ty (bitwise (fun x y => 2 ^ width ty - 1 - Nat.land x y) ty a b))
  | (BinaryOp.shl mode), ty, a, b =>
      shift mode ty b fun amount => wrap ty (a *ℤ ℤ.pos (2 ^ amount))
  | (BinaryOp.shr mode), ty, a, b =>
      shift mode ty b fun amount => floor_div a (2 ^ amount)
  | BinaryOp.rotate_left, ty, a, b => some (rotated ty a (neg_ℤ b))
  | BinaryOp.rotate_right, ty, a, b => some (rotated ty a b)
  | BinaryOp.bit_deposit, ty, a, b =>
      some (int ty (bitwise (deposited (width ty)) ty a b))
  | BinaryOp.bit_extract, ty, a, b =>
      some (int ty (bitwise (extracted (width ty)) ty a b))
  | BinaryOp.carryless_mul, ty, a, b =>
      some (int ty (bitwise (carryless_product (width ty)) ty a b))
  | op, _, a, b => comparison op a b

def bool_binary : BinaryOp → Bool → Bool → Option Bool
  | bit_and, a, b => some (a && b)
  | bit_or, a, b => some (a || b)
  | bit_xor, a, b => some (Bool.xor a b)
  | BinaryOp.bit_nand, a, b => some (not (a && b))
  | BinaryOp.eq, a, b => some (beq a b)
  | BinaryOp.ne, a, b => some (Bool.xor a b)
  | BinaryOp.lt, a, b => some (not a && b)
  | BinaryOp.le, a, b => some (not a || b)
  | BinaryOp.gt, a, b => some (a && not b)
  | BinaryOp.ge, a, b => some (a || not b)
  | _, _, _ => none

def extreme : (wants_least : Bool) → Ieee.Float → Ieee.Float → Ieee.Float
  | wants_least, x, y =>
      let is_less := Ieee.lt x y || Ieee.eq x y && is_sign_negative x;
      cond (Ieee.is_nan x || Ieee.is_nan y) canonical_nan
        (cond (beq is_less wants_least) x y)

def float_binary : BinaryOp → FloatTy → Ieee.Float → Ieee.Float → Option Value
  | (BinaryOp.add mode), ty, x, y => float_result mode ty (Ieee.add ty.format x y)
  | (BinaryOp.sub mode), ty, x, y => float_result mode ty (Ieee.sub ty.format x y)
  | (BinaryOp.mul mode), ty, x, y => float_result mode ty (Ieee.mul ty.format x y)
  | (BinaryOp.div mode), ty, x, y => float_result mode ty (Ieee.div ty.format x y)
  | (BinaryOp.rem mode), ty, x, y => float_result mode ty (Ieee.rem ty.format x y)
  | (BinaryOp.min mode), ty, x, y =>
      float_result mode ty (cond (Ieee.is_nan x || Ieee.lt y x) y x)
  | (BinaryOp.max mode), ty, x, y =>
      float_result mode ty (cond (Ieee.is_nan x || Ieee.lt x y) y x)
  | (BinaryOp.minimum mode), ty, x, y => float_result mode ty (extreme true x y)
  | (BinaryOp.maximum mode), ty, x, y => float_result mode ty (extreme false x y)
  | BinaryOp.eq, _, x, y => some (Value.bool (Ieee.eq x y))
  | BinaryOp.ne, _, x, y => some (Value.bool (Ieee.ne x y))
  | BinaryOp.lt, _, x, y => some (Value.bool (Ieee.lt x y))
  | BinaryOp.le, _, x, y => some (Value.bool (Ieee.le x y))
  | BinaryOp.gt, _, x, y => some (Value.bool (Ieee.lt y x))
  | BinaryOp.ge, _, x, y => some (Value.bool (Ieee.le y x))
  | _, _, _, _ => none

def is_shift : BinaryOp → Bool
  | BinaryOp.shl _ => true
  | BinaryOp.shr _ => true
  | BinaryOp.rotate_left => true
  | BinaryOp.rotate_right => true
  | _ => false

def binary_value : BinaryOp → Value → Value → Option Value
  | op, (int ty a), (int right_ty b) =>
      cond (is_shift op || eqb_IntTy ty right_ty) (int_binary op ty a b) none
  | op, (Value.bool a), (Value.bool b) =>
      bind (bool_binary op a b) fun c => some (Value.bool c)
  | op, (ptr a), (ptr b) => comparison op (ℤ.pos a.address) (ℤ.pos b.address)
  -- Only a `float` always has a sign to give.
  | BinaryOp.copy_sign, a, (float format bits) =>
      bind (as_float a)
        fun (ty, x) =>
          only_if (eqb_Format ty.format format)
            (float_value ty (with_sign (is_sign_negative (of_bits format bits)) x))
  | op, a, b =>
      bind (as_float a)
        fun (left, x) =>
          bind (as_float b)
            fun (right, y) =>
              bind (common_type left right) fun ty => float_binary op ty x y

def mul_add_value : Mode → (a b c : Value) → Option Value
  | mode, a, b, c => do
      let x ← as_float a
      let y ← as_float b
      let z ← as_float c
      let ty ← bind (common_type x.1 y.1) (common_type z.1)
      float_result mode ty (Ieee.mul_add ty.format x.2 y.2 z.2)

def float_unary : UnaryOp → FloatTy → Ieee.Float → Option Value
  | UnaryOp.neg, ty, x => some (float_value ty (Ieee.neg x))
  | (UnaryOp.abs strict), ty, x => some (float_value ty (with_sign false x))
  | UnaryOp.canonical, ty, x =>
      some (float_value ({ ty with is_maybe_nan := false }) (canonicalize x))
  | (UnaryOp.sqrt mode), ty, x => float_result mode ty (Ieee.sqrt ty.format x)
  | (UnaryOp.to_whole mode way), ty, x =>
      float_result mode ty (Ieee.to_whole way ty.format x)
  | UnaryOp.is_nan, _, x => some (Value.bool (Ieee.is_nan x))
  | _, _, _ => none

def count_bits : IntTy → ℤ → ((bits place : Nat) → Bool) → Option Value
  | ty, a, test => some (int ty (ℤ.pos (count_places (width ty) (test (to_bits ty a)))))

def unary_value : UnaryOp → Value → Option Value
  | UnaryOp.neg, (int ty a) => exact ty (neg_ℤ a)
  | (UnaryOp.abs mode), (int ty a) =>
      cond (is_signed ty) (int_result mode ty (ℤ.pos (magnitude a))) none
  | UnaryOp.not, (int ty a) =>
      some (int ty (from_bits ty (2 ^ width ty - 1 - to_bits ty a)))
  | UnaryOp.leading_zeros, (int ty a) =>
      count_bits ty a fun bits place => eqb (bits / 2 ^ place) 0
  | UnaryOp.trailing_zeros, (int ty a) =>
      count_bits ty a fun bits place => eqb (bits % 2 ^ (place + 1)) 0
  | UnaryOp.count_ones, (int ty a) => count_bits ty a bit_at
  | UnaryOp.swap_bytes, (int ty a) =>
      some (int ty (from_bits ty (bytes_swapped (width ty) (to_bits ty a))))
  | UnaryOp.reverse_bits, (int ty a) =>
      some (int ty (from_bits ty (bits_reversed (width ty) (to_bits ty a))))
  | UnaryOp.not, (Value.bool a) => some (Value.bool (not a))
  | op, a => bind (as_float a) fun (ty, x) => float_unary op ty x

def as_integer : IntTy → Value → Option ℤ
  | ty, (int own n) => only_if (eqb_IntTy own ty) n
  | _, _ => none

def carry_in : List Value → Option ℤ
  | [] => some (ℤ.pos 0)
  | [Value.bool carry] => some (ℤ.pos (cond carry 1 0))
  | _ => none

def with_overflow : IntTy → ℤ → Option (List Value)
  | ty, n => some [int ty (wrap ty n), Value.bool (not (fits ty n))]

-- The low half, which is unsigned, and then the high one.
def halves : IntTy → ℤ → Option (List Value)
  | ty, n =>
      some
        [int (unsigned_of ty) (ℤ.pos (to_bits ty n)), int ty (floor_div n (2 ^ width ty))]

-- A sum or a difference may take a carry too, and a widening product two more numbers to add.
def int_wide : WideOp → IntTy → (a b : ℤ) → (more : List Value) → Option (List Value)
  | WideOp.overflowing_add, ty, a, b, more =>
      bind (carry_in more) fun c => with_overflow ty (a +ℤ b +ℤ c)
  | WideOp.overflowing_sub, ty, a, b, more =>
      bind (carry_in more) fun c => with_overflow ty (a -ℤ b -ℤ c)
  | WideOp.overflowing_mul, ty, a, b, [] => with_overflow ty (a *ℤ b)
  | WideOp.widening_mul, ty, a, b, [] => halves ty (a *ℤ b)
  | WideOp.widening_mul, ty, a, b, [third, fourth] =>
      bind (as_integer ty third)
        fun c => bind (as_integer ty fourth) fun d => halves ty (a *ℤ b +ℤ c +ℤ d)
  | WideOp.widening_carryless_mul, ty, a, b, [] =>
      halves ty (ℤ.pos (carryless_product (2 * width ty) (to_bits ty a) (to_bits ty b)))
  | _, _, _, _, _ => none

def wide_values : WideOp → List Value → Option (List Value)
  | op, (int ty a :: second :: more) =>
      bind (as_integer ty second) fun b => int_wide op ty a b more
  | _, _ => none

-- Shifts `high` and `low` as one number, by less than the width of one. A shift to the left gives
-- the high half, and one to the right the low half.
def funnel_value : (to_the_left : Bool) → List Value → Option Value
  | to_the_left, [int ty high, second, int _ amount] =>
      bind (as_integer ty second)
        fun low =>
          let both := to_bits ty high * 2 ^ width ty + to_bits ty low;
          shift strict ty amount
            fun n => wrap ty (ℤ.pos (both / 2 ^ cond to_the_left (width ty - n) n))
  | _, _ => none

def binary_mode : BinaryOp → Mode
  | BinaryOp.add mode => mode
  | BinaryOp.sub mode => mode
  | BinaryOp.mul mode => mode
  | BinaryOp.div mode => mode
  | BinaryOp.rem mode => mode
  | BinaryOp.min mode => mode
  | BinaryOp.max mode => mode
  | BinaryOp.minimum mode => mode
  | BinaryOp.maximum mode => mode
  | _ => strict

def unary_mode : UnaryOp → Mode
  | UnaryOp.sqrt mode => mode
  | UnaryOp.to_whole mode _ => mode
  | _ => strict

-- ---- Casts. Each takes the type to cast to, with `usize` and `isize` resolved.
-- Loses nothing, so it takes no NaN. Between a float and an integer the number is whole, isn't -0,
-- and is at most 2 ^ 24 or 2 ^ 53 in magnitude.
def cast_value : Ty → Value → Option Value
  | (Ty.int ty), (int _ a) => exact ty a
  | (Ty.int ty), (Value.bool a) => some (int ty (ℤ.pos (cond a 1 0)))
  | (Ty.int ty), value =>
      bind (as_float value)
        fun («from», x) => cond (whole «from».format x) (exact ty (to_signed 64 x)) none
  | to, (int _ a) =>
      bind (as_float_type to)
        fun ty =>
          cond (in_float ty.format a) (float_result strict ty (of_int ty.format a)) none
  | to, value =>
      bind (as_float_type to)
        fun ty =>
          bind (as_float value)
            fun (_, x) =>
              cond (Ieee.eq (rounded ty.format x) x) (float_result strict ty x) none

-- Keeps an integer's low bits, or drops a float's fraction. What is left of a float has to fit.
def truncated_value : Ty → Value → Option Value
  | (Ty.int ty), (int _ a) => some (int ty (wrap ty a))
  | to, (Value.bool a) => cast_value to (Value.bool a)
  | (Ty.int ty), value =>
      bind (as_float value)
        fun (_, x) => cond (Ieee.is_nan x) none (exact ty (to_signed (width ty + 1) x))
  | _, _ => none

-- Drops a float's fraction, and stops at the ends of the range. A NaN gives 0.
def saturated_value : Ty → Value → Option Value
  | (Ty.int ty), (int _ a) => int_result Mode.saturating ty a
  | (Ty.int ty), value =>
      bind (as_float value)
        fun (_, x) => int_result Mode.saturating ty (to_signed (width ty) x)
  | _, _ => none

-- From an integer or a float to the nearest float. This is how any `float` becomes a `maybe_nan`.
def rounded_value : Mode → Ty → Value → Option Value
  | Mode.any_nan, (Ty.maybe_nan _), _ => none
  | mode, to, (int _ a) =>
      bind (as_float_type to) fun ty => float_result mode ty (of_int ty.format a)
  | mode, to, value =>
      bind (as_float_type to)
        fun ty =>
          bind (as_float value) fun (_, x) => float_result mode ty (rounded ty.format x)

-- Between a `float` and its bits.
def reinterpreted_value : Ty → Value → Option Value
  | (Ty.int ty), (float format bits) =>
      only_if (eqb_IntTy ty (bits_type format)) (int ty (ℤ.pos bits))
  | (Ty.float format), (int ty (ℤ.pos bits)) =>
      only_if (eqb_IntTy ty (bits_type format)) (float format bits)
  | _, _ => none

def constant_value : Ty → (bits : Nat) → Option Value
  | Ty.unit, bits => only_if (eqb bits 0) unit
  | Ty.bool, bits => only_if (ltb bits 2) (Value.bool (eqb bits 1))
  | (Ty.int ty), bits => only_if (ltb bits (2 ^ width ty)) (int ty (from_bits ty bits))
  | (Ty.float format), bits => only_if (is_pattern format bits) (float format bits)
  | (Ty.maybe_nan format), bits =>
      only_if (is_pattern format bits) (forget_nan format bits)
  | Ty.raw_pointer, bits =>
      some (ptr ({ address := bits, provenance := Provenance.no_provenance }))
  | _, _ => none

end Rattle.Language
