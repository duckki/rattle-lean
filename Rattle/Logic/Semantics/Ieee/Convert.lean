-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/ieee/src/Convert.antt

module

public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Ieee.Round
public import Rattle.Logic.Semantics.Integers.Integer

@[expose] public section
namespace Rattle.Ieee

open Rattle.Ieee.Float
open Rattle.Integers
open Rattle.Integers.ℤ

-- Conversions between formats, and to and from integers.
def of_int : Format → ℤ → Float
  | f, (ℤ.pos n) => round f false n 1
  | f, (ℤ.negsuc n) => round f true (Nat.succ n) 1

def rounded : Format → Float → Float
  | _, (Float.nan _ _ _) => canonical_nan
  | _, (Float.inf s) => Float.inf s
  | f, (Float.fin s m e) => round f s (m * up e) (down e)

-- Rounds toward zero, and saturates at -2 ^ h and 2 ^ h - 1.
def to_signed : Nat → Float → ℤ
  | _, (Float.nan _ _ _) => ℤ.pos 0
  | h, (Float.inf s) => cond s (neg_ℤ (ℤ.pos (2 ^ h))) (ℤ.pos (2 ^ h - 1))
  | h, (Float.fin s m e) =>
      cond s (neg_ℤ (ℤ.pos (min (m * up e / down e) (2 ^ h))))
        (ℤ.pos (min (m * up e / down e) (2 ^ h - 1)))

-- A whole number of magnitude at most 2 ^ prec, other than -0. Up to there a format has no gaps.
def whole : Format → Float → Bool
  | _, (Float.nan _ _ _) => false
  | _, (Float.inf _) => false
  | f, (Float.fin s m e) =>
      eqb (m * up e % down e) 0
      && leb (m * up e / down e) (2 ^ prec f)
      && not (s && eqb m 0)

-- Whether an integer's magnitude is at most 2 ^ prec.
def in_float : Format → ℤ → Bool
  | f, (ℤ.pos n) => leb n (2 ^ prec f)
  | f, (ℤ.negsuc n) => ltb n (2 ^ prec f)

end Rattle.Ieee
