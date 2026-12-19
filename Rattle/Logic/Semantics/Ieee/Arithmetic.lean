-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/ieee/src/Arithmetic.antt

module

public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Ieee.Round
public import Rattle.Logic.Semantics.Integers.Integer

@[expose] public section
namespace Rattle.Ieee

open Rattle.Ieee.Float
open Rattle.Integers
open Rattle.Integers.ℤ

-- Arithmetic. Each result is exact and then rounded once.
-- The sign of a product or a quotient.
def unlike : Bool → Bool → Bool
  | s, t => not (beq s t)

-- ±a / c + ±b / c. An exact zero is negative only if both terms are.
def sum : Format → Bool → Nat → Bool → Nat → Nat → Float
  | f, s, a, t, b, c =>
      cond (beq s t) (round f s (a + b) c)
        (cond (ltb a b) (round f t (b - a) c) (round f (s && ltb b a) (a - b) c))

def add : Format → Float → Float → Float
  | _, (Float.nan _ _ _), _ => canonical_nan
  | _, (Float.inf _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.inf s), (Float.inf t) => cond (beq s t) (Float.inf s) canonical_nan
  | _, (Float.inf s), (Float.fin _ _ _) => Float.inf s
  | _, (Float.fin _ _ _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.fin _ _ _), (Float.inf t) => Float.inf t
  | f, (Float.fin s m e), (Float.fin t n d) =>
      sum f s (m * up e * down d) t (n * up d * down e) (down e * down d)

def sub : Format → Float → Float → Float
  | f, x, y => add f x (neg y)

def mul : Format → Float → Float → Float
  | _, (Float.nan _ _ _), _ => canonical_nan
  | _, (Float.inf _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.inf s), (Float.inf t) => Float.inf (unlike s t)
  | _, (Float.inf s), (Float.fin t n _) =>
      cond (eqb n 0) canonical_nan (Float.inf (unlike s t))
  | _, (Float.fin _ _ _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.fin s m _), (Float.inf t) =>
      cond (eqb m 0) canonical_nan (Float.inf (unlike s t))
  | f, (Float.fin s m e), (Float.fin t n d) =>
      round f (unlike s t) (m * up e * (n * up d)) (down e * down d)

def div : Format → Float → Float → Float
  | _, (Float.nan _ _ _), _ => canonical_nan
  | _, (Float.inf _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.inf _), (Float.inf _) => canonical_nan
  | _, (Float.inf s), (Float.fin t _ _) => Float.inf (unlike s t)
  | _, (Float.fin _ _ _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.fin s _ _), (Float.inf t) => Float.fin (unlike s t) 0 (ℤ.pos 0)
  | f, (Float.fin s m e), (Float.fin t n d) =>
      cond (eqb n 0) (cond (eqb m 0) canonical_nan (Float.inf (unlike s t)))
        (round f (unlike s t) (m * up e * down d) (n * up d * down e))

-- C's `fmod`, which is exact and has x's sign. It isn't the standard's `remainder`.
def rem : Format → Float → Float → Float
  | _, (Float.nan _ _ _), _ => canonical_nan
  | _, (Float.inf _), _ => canonical_nan
  | _, (Float.fin _ _ _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.fin s m e), (Float.inf _) => Float.fin s m e
  | f, (Float.fin s m e), (Float.fin _ n d) =>
      cond (eqb n 0) canonical_nan
        (round f s (m * up e * down d % (n * up d * down e)) (down e * down d))

-- The whole part of the square root of an n below 4 ^ k.
def root_below : Nat → Nat → Nat
  | 0, _ => 0
  | (Nat.succ k), n =>
      let r := 2 * root_below k (n / 4);
      cond (leb ((r + 1) * (r + 1)) n) (r + 1) r

-- Twice the square root of n if that is whole, and otherwise the nearest odd number.
def root_twice : Nat → Nat
  | n =>
      let r := root_below (size n) n;
      2 * r + cond (eqb (r * r) n) 0 1

-- The root is taken to 2271 binary places, plus one bit that is set if it is inexact. No value of
-- a format, or midpoint of two, lies between that and the real root.
def sqrt : Format → Float → Float
  | _, (Float.nan _ _ _) => canonical_nan
  | _, (Float.inf false) => Float.inf false
  | _, (Float.inf true) => canonical_nan
  | _, (Float.fin s 0 _) => Float.fin s 0 (ℤ.pos 0)
  | _, (Float.fin true (Nat.succ _) _) => canonical_nan
  | f, (Float.fin false (Nat.succ m) e) =>
      round f false (root_twice (Nat.succ m * up e * 2 ^ 4542 / down e)) (2 ^ 2272)

-- x * y + z.
def mul_add : Format → Float → Float → Float → Float
  | _, (Float.nan _ _ _), _, _ => canonical_nan
  | f, (Float.inf s), y, z => add f (mul f (Float.inf s) y) z
  | _, (Float.fin _ _ _), (Float.nan _ _ _), _ => canonical_nan
  | f, (Float.fin s m e), (Float.inf t), z =>
      add f (mul f (Float.fin s m e) (Float.inf t)) z
  | _, (Float.fin _ _ _), (Float.fin _ _ _), (Float.nan _ _ _) => canonical_nan
  | _, (Float.fin _ _ _), (Float.fin _ _ _), (Float.inf u) => Float.inf u
  | f, (Float.fin s m e), (Float.fin t n d), (Float.fin u k g) =>
      sum f (unlike s t) (m * up e * (n * up d) * down g) u (k * up g * (down e * down d))
        (down e * down d * down g)

-- Four ways from a fraction to a whole number.
def ratio_floor : Nat → Nat → Nat
  | n, d => n / d

def ratio_ceil : Nat → Nat → Nat
  | n, d => (n + d - 1) / d

def ratio_round_half_up : Nat → Nat → Nat
  | n, d => (2 * n + d) / (2 * d)

def closest : Nat → Nat → Nat
  | a, b => nearest (a / b) (compare (a % b * 2) b)

-- Rounds the magnitude by p, or by q if the number is negative.
def round_with : (Nat → Nat → Nat) → (Nat → Nat → Nat) → Format → Float → Float
  | _, _, _, (Float.nan _ _ _) => canonical_nan
  | _, _, _, (Float.inf s) => Float.inf s
  | p, _, f, (Float.fin false m e) => round f false (p (m * up e) (down e)) 1
  | _, q, f, (Float.fin true m e) => round f true (q (m * up e) (down e)) 1

inductive Rounding : Type where
  | toward_zero : Rounding
  | toward_negative : Rounding
  | toward_positive : Rounding
  | ties_away : Rounding
  | ties_even : Rounding
deriving _root_.Repr, BEq, DecidableEq

open Rounding

def to_whole : Rounding → Format → Float → Float
  | Rounding.toward_zero => round_with ratio_floor ratio_floor
  | Rounding.toward_negative => round_with ratio_floor ratio_ceil
  | Rounding.toward_positive => round_with ratio_ceil ratio_floor
  | Rounding.ties_away => round_with ratio_round_half_up ratio_round_half_up
  | Rounding.ties_even => round_with closest closest

end Rattle.Ieee
