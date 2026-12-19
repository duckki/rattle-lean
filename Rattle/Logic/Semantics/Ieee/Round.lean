-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/ieee/src/Round.antt

module

public import Rattle.Logic.Semantics.Ieee.Float
public import Rattle.Logic.Semantics.Integers.Integer

@[expose] public section
namespace Rattle.Ieee

open Rattle.Ieee.Float
open Rattle.Integers
open Rattle.Integers.ℤ

-- Rounding a fraction to the nearest value of a format, with ties to even. Every operation works
-- out its exact result and then calls `round`, which is the last definition here.
def minus : Nat → Nat → ℤ
  | a, b => cond (leb b a) (ℤ.pos (a - b)) (ℤ.negsuc (b - Nat.succ a))

-- The number of binary digits of an n below 2 ^ (2 ^ k).
def span : Nat → Nat → Nat
  | 0, n => n
  | (Nat.succ k), n =>
      let s := cond (ltb n (2 ^ (2 ^ k))) 0 (2 ^ k);
      s + span k (n / 2 ^ s)

-- The first k from j on with n below 2 ^ (2 ^ k). `b` says whether j is one.
def climb : Nat → Bool → Nat → Nat → Nat
  | 0, _, j, _ => j
  | (Nat.succ _), true, j, _ => j
  | (Nat.succ d), false, j, n => climb d (ltb n (2 ^ (2 ^ Nat.succ j))) (Nat.succ j) n

-- The number of binary digits of n.
def size : Nat → Nat
  | n => span (climb n (ltb n 2) 0 n) n

-- q or q + 1, by how twice the remainder compares with the divisor.
def nearest : Nat → Ordering → Nat
  | q, Ordering.lt => q
  | q, Ordering.eq => q + q % 2
  | q, Ordering.gt => Nat.succ q

def under : Nat → Nat → Nat
  | 0, t => Nat.succ t
  | (Nat.succ _), _ => 0

def count_trailing_zeros : Nat → Nat → Nat
  | 0, _ => 0
  | (Nat.succ k), n => under (n % 2) (count_trailing_zeros k (n / 2))

-- q * 2 ^ k / 2 ^ l, written with an odd significand. q has at most d digits.
def odd : Nat → Bool → Nat → Nat → Nat → Float
  | _, s, 0, _, _ => Float.fin s 0 (ℤ.pos 0)
  | d, s, (Nat.succ q), k, l =>
      let t := count_trailing_zeros d (Nat.succ q);
      Float.fin s (Nat.succ q / 2 ^ t) (minus (k + t) l)

-- q * 2 ^ k times the format's smallest value, or an infinity if that is too large.
def units : Format → Bool → Nat → Nat → Float
  | f, s, q, k =>
      cond (ltb (q * 2 ^ k) (2 ^ (low f + Nat.succ (emax f))))
        (odd (Nat.succ (prec f)) s q k (low f)) (Float.inf s)

-- The value nearest to num / den, with sign s. In units of the smallest value that is n / den, of
-- which the format keeps `prec` digits and drops k.
def round : Format → Bool → Nat → Nat → Float
  | f, s, num, den =>
      let n := num * 2 ^ low f;
      let k := size (n / den) - prec f;
      let u := den * 2 ^ k;
      units f s (nearest (n / u) (compare (n % u * 2) u)) k

end Rattle.Ieee
