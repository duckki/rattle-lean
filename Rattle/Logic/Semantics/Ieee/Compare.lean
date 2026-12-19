-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/ieee/src/Compare.antt

module

public import Rattle.Logic.Semantics.Ieee.Float

@[expose] public section
namespace Rattle.Ieee

open Rattle.Ieee.Float

-- Comparisons. The two zeros are equal, and with a NaN only `ne` is true.
-- ±a < ±b.
def below : Bool → Nat → Bool → Nat → Bool
  | false, a, false, b => ltb a b
  | false, _, true, _ => false
  | true, a, false, b => ltb 0 (a + b)
  | true, a, true, b => ltb b a

-- ±a = ±b.
def level : Bool → Nat → Bool → Nat → Bool
  | s, a, t, b => eqb a b && (beq s t || eqb a 0)

def lt : Float → Float → Bool
  | (Float.nan _ _ _), _ => false
  | (Float.inf _), (Float.nan _ _ _) => false
  | (Float.inf s), (Float.inf t) => s && not t
  | (Float.inf s), (Float.fin _ _ _) => s
  | (Float.fin _ _ _), (Float.nan _ _ _) => false
  | (Float.fin _ _ _), (Float.inf t) => not t
  | (Float.fin s m e), (Float.fin t n d) =>
      below s (m * up e * down d) t (n * up d * down e)

def eq : Float → Float → Bool
  | (Float.nan _ _ _), _ => false
  | (Float.inf _), (Float.nan _ _ _) => false
  | (Float.inf s), (Float.inf t) => beq s t
  | (Float.inf _), (Float.fin _ _ _) => false
  | (Float.fin _ _ _), (Float.nan _ _ _) => false
  | (Float.fin _ _ _), (Float.inf _) => false
  | (Float.fin s m e), (Float.fin t n d) =>
      level s (m * up e * down d) t (n * up d * down e)

def le : Float → Float → Bool
  | x, y => lt x y || eq x y

def ne : Float → Float → Bool
  | x, y => not (eq x y)

end Rattle.Ieee
