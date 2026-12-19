-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/ieee/src/Float.antt

module

public import Rattle.Logic.Semantics.Integers.Integer

@[expose] public section
namespace Rattle.Ieee

open Rattle.Integers
open Rattle.Integers.ℤ

-- The values of IEEE 754's binary formats.
-- `nan negative quiet payload`, `inf negative`, or `fin negative m e`, which is m * 2 ^ e. Zero
-- keeps its sign. One type serves every format.
inductive Float : Type where
  | nan : Bool → Bool → Nat → Float
  | inf : Bool → Float
  | fin : Bool → Nat → ℤ → Float
  deriving _root_.Repr, BEq, DecidableEq

open Rattle.Ieee.Float

-- The standard leaves open which NaN an operation gives. The operations here give this one.
def canonical_nan : Float := Float.nan false true 0

inductive Format : Type where
  | binary32 : Format
  | binary64 : Format
  deriving _root_.Repr, BEq, DecidableEq

open Format

-- The precision: how many binary digits a significand has, with its leading one.
def prec : Format → Nat
  | Format.binary32 => 24
  | Format.binary64 => 53

-- Every finite value is below 2 ^ (emax + 1).
def emax : Format → Nat
  | Format.binary32 => 127
  | Format.binary64 => 1023

-- The smallest positive value is 2 ^ -low.
def low : Format → Nat
  | f => emax f + prec f - 2

-- 2 ^ e is the fraction up e / down e.
def up : ℤ → Nat
  | ℤ.pos k => 2 ^ k
  | ℤ.negsuc _ => 1

def down : ℤ → Nat
  | ℤ.pos _ => 1
  | ℤ.negsuc k => 2 ^ Nat.succ k

def is_nan : Float → Bool
  | Float.nan _ _ _ => true
  | Float.inf _ => false
  | Float.fin _ _ _ => false

def neg : Float → Float
  | Float.nan s q p => Float.nan (not s) q p
  | Float.inf s => Float.inf (not s)
  | Float.fin s m e => Float.fin (not s) m e

def with_sign : Bool → Float → Float
  | t, (Float.nan _ q p) => Float.nan t q p
  | t, (Float.inf _) => Float.inf t
  | t, (Float.fin _ m e) => Float.fin t m e

def is_sign_negative : Float → Bool
  | Float.nan s _ _ => s
  | Float.inf s => s
  | Float.fin s _ _ => s

def canonicalize : Float → Float
  | Float.nan _ _ _ => canonical_nan
  | Float.inf s => Float.inf s
  | Float.fin s m e => Float.fin s m e

end Rattle.Ieee
