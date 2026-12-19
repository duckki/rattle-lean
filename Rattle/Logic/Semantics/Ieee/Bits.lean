-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/ieee/src/Bits.antt

module

public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Ieee.Round

@[expose] public section
namespace Rattle.Ieee

open Rattle.Ieee.Float

-- Bit patterns: the sign, the exponent's field, and the digits below the hidden leading one.
-- The weight of the hidden digit, which is also that of the exponent's field.
def hid : Format → Nat
  | f => 2 ^ (prec f - 1)

-- The exponent's field of an infinity or a NaN.
def ones : Format → Nat
  | f => 2 * emax f + 1

-- The weight of the sign.
def top : Format → Nat
  | f => hid f * Nat.succ (ones f)

-- The weight of the digit that makes a NaN quiet.
def quiet : Format → Nat
  | f => 2 ^ (prec f - 2)

-- An exponent's field of 0 counts as 1, with no hidden digit.
def of_fields : Format → Bool → Nat → Nat → Float
  | f, s, 0, t => odd (prec f) s t 0 (low f)
  | f, s, (Nat.succ x), t =>
      cond (eqb (Nat.succ x) (ones f))
        (cond (eqb t 0) (Float.inf s) (Float.nan s (leb (quiet f) t) (t % quiet f)))
        (odd (prec f) s (hid f + t) x (low f))

def of_bits : Format → Nat → Float
  | f, b => of_fields f (leb (top f) b) (b % top f / hid f) (b % hid f)

-- Whether a pattern is a NaN's.
def nan_bits : Format → Nat → Bool
  | f, b => eqb (b % top f / hid f) (ones f) && not (eqb (b % hid f) 0)

def to_bits : Format → Float → Nat
  | f, (Float.nan s q p) => cond s (top f) 0 + (ones f * hid f + (cond q (quiet f) 0 + p))
  | f, (Float.inf s) => cond s (top f) 0 + ones f * hid f
  | f, (Float.fin s m e) =>
      let n := m * up e * 2 ^ low f / down e;
      let k := size n - prec f;
      cond s (top f) 0 + k * hid f + n / 2 ^ k

end Rattle.Ieee
