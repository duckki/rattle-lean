-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/denotation/src/Sha256.antt

module

public import Rattle.AnTT.Native

@[expose] public section
namespace Rattle.Denotation

-- Four rounds of SHA-256 and four words of its message schedule (FIPS 180-4, section 6.2.2), on
-- numbers below 2 ^ 32. The definitions are copied from the earlier Rattle's logic.
def add32 : Nat → Nat → Nat
  | x, y => (x + y) % 2 ^ 32

def rotr32 : Nat → Nat → Nat
  | x, n => Nat.lor (x / 2 ^ n) ((x * 2 ^ (32 - n)) % 2 ^ 32)

def not32 : Nat → Nat
  | x => 2 ^ 32 - 1 - x

-- The six functions of section 4.1.2.
def ch : Nat → Nat → Nat → Nat
  | x, y, z => Nat.xor (Nat.land x y) (Nat.land (not32 x) z)

def maj : Nat → Nat → Nat → Nat
  | x, y, z => Nat.xor (Nat.xor (Nat.land x y) (Nat.land x z)) (Nat.land y z)

def big_sigma0 : Nat → Nat
  | x => Nat.xor (Nat.xor (rotr32 x 2) (rotr32 x 13)) (rotr32 x 22)

def big_sigma1 : Nat → Nat
  | x => Nat.xor (Nat.xor (rotr32 x 6) (rotr32 x 11)) (rotr32 x 25)

def small_sigma0 : Nat → Nat
  | x => Nat.xor (Nat.xor (rotr32 x 7) (rotr32 x 18)) (x / 2 ^ 3)

def small_sigma1 : Nat → Nat
  | x => Nat.xor (Nat.xor (rotr32 x 17) (rotr32 x 19)) (x / 2 ^ 10)

-- `kw` is the round's constant plus its word of the schedule.
def temp1 : Nat → Nat → Nat → Nat → Nat → Nat
  | e, f, g, h, kw => add32 (add32 (add32 h (big_sigma1 e)) (ch e f g)) kw

def temp2 : Nat → Nat → Nat → Nat
  | a, b, c => add32 (big_sigma0 a) (maj a b c)

def round_of : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat
  | a, b, c, d, e, f, g, h, kw =>
      [
        add32 (temp1 e f g h kw) (temp2 a b c),
        a,
        b,
        c,
        add32 d (temp1 e f g h kw),
        e,
        f,
        g
      ]

def word : List Nat → Nat → Nat
  | xs, i => List.getD xs i 0

-- `v` is the eight working variables, from a to h.
def round : List Nat → Nat → List Nat
  | v, kw =>
      round_of (word v 0) (word v 1) (word v 2) (word v 3) (word v 4) (word v 5)
        (word v 6) (word v 7) kw

def rounds : List Nat → List Nat → List Nat
  | v, kws =>
      round (round (round (round v (word kws 0)) (word kws 1)) (word kws 2)) (word kws 3)

-- A word of the schedule, from those 2, 7, 15 and 16 before it.
def next : Nat → Nat → Nat → Nat → Nat
  | w2, w7, w15, w16 => add32 (add32 (add32 (small_sigma1 w2) w7) (small_sigma0 w15)) w16

-- The four words that follow sixteen.
def schedule : List Nat → List Nat
  | w =>
      let first := next (word w 14) (word w 9) (word w 1) (word w 0);
      let second := next (word w 15) (word w 10) (word w 2) (word w 1);
      [
        first,
        second,
        next first (word w 11) (word w 3) (word w 2),
        next second (word w 12) (word w 4) (word w 3)
      ]

end Rattle.Denotation
