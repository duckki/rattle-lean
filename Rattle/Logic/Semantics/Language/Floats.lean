-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Floats.antt

module

public import Rattle.Logic.Semantics.Ieee.Bits
public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

open Rattle.Ieee
open Mode
open Value

-- How MIR's two kinds of float relate to IEEE 754's values.
--
-- Processors agree on every result except which NaN they give. So strict arithmetic is undefined
-- if it gives a `float` NaN, and gives a NaN with no bits as a `maybe_nan`. Both are deterministic.
-- Bits are chosen only by `any_nan` arithmetic, by `choose_bits`, and when that NaN becomes bytes.
structure FloatTy : Type where
  format : Ieee.Format
  is_maybe_nan : Bool

def as_float_type : Ty → Option FloatTy
  | Ty.float format => some ({ format := format, is_maybe_nan := false })
  | Ty.maybe_nan format => some ({ format := format, is_maybe_nan := true })
  | _ => none

def as_float : Value → Option (FloatTy × Ieee.Float)
  | float format bits =>
      some ({ format := format, is_maybe_nan := false }, of_bits format bits)
  | maybe_nan format number =>
      some
        (
          { format := format, is_maybe_nan := true },
          (match number with
            | some bits => of_bits format bits
            | none => canonical_nan)
        )
  | _ => none

-- Operands have one format. If either is a `maybe_nan`, so is the result.
def common_type : FloatTy → FloatTy → Option FloatTy
  | a, b =>
      only_if (eqb_Format a.format b.format)
        ({ a with is_maybe_nan := a.is_maybe_nan || b.is_maybe_nan })

-- For a result whose every bit the standard fixes, even in a NaN.
def float_value (ty : FloatTy) : Ieee.Float → Value
  | x =>
      let bits := Ieee.to_bits ty.format x;
      cond ty.is_maybe_nan (maybe_nan ty.format (only_if (not (Ieee.is_nan x)) bits))
        (float ty.format bits)

-- For the result of arithmetic. With `any_nan` it is a `maybe_nan`, whose bits are chosen next.
def float_result : Mode → FloatTy → Ieee.Float → Option Value
  | strict, ty, x => only_if (ty.is_maybe_nan || not (Ieee.is_nan x)) (float_value ty x)
  | Mode.any_nan, ty, x => some (float_value ({ ty with is_maybe_nan := true }) x)
  | _, _, _ => none

def float_size : Ieee.Format → Nat
  | format => width (bits_type format) / 8

def is_pattern : Ieee.Format → (bits : Nat) → Bool
  | format, bits => ltb bits (256 ^ float_size format)

-- The `maybe_nan` that a pattern stands for.
def forget_nan : Ieee.Format → (bits : Nat) → Value
  | format, bits => maybe_nan format (only_if (not (nan_bits format bits)) bits)

-- A choice's low bits if they are a NaN's, and otherwise the canonical NaN's. So any NaN can come
-- out, even a signaling one, and a backend needs no instruction to go between the two types.
def some_nan : Ieee.Format → (choice : Nat) → Nat
  | format, choice =>
      let bits := choice % 256 ^ float_size format;
      cond (nan_bits format bits) bits (Ieee.to_bits format canonical_nan)

end Rattle.Language
