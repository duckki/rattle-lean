-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/language/src/Bits.antt

module

public import Rattle.AnTT.Native

@[expose] public section
namespace Rattle.Language

-- Counting and moving the bits of a number. Place 0 is the lowest.
def bit_at : (bits place : Nat) → Bool
  | bits, place => eqb (bits / 2 ^ place % 2) 1

def sum_places : (count : Nat) → ((place : Nat) → Nat) → Nat
  | 0, _ => 0
  | (Nat.succ place), term => term place + sum_places place term

-- How many of the places below `count` pass a test.
def count_places : (count : Nat) → ((place : Nat) → Bool) → Nat
  | count, test => sum_places count fun place => cond (test place) 1 0

def from_places (width : Nat) : ((place : Nat) → Bool) → Nat
  | is_set => sum_places width fun place => cond (is_set place) (2 ^ place) 0

def rotated_right (width : Nat) : (bits amount : Nat) → Nat
  | bits, amount => from_places width fun place => bit_at bits ((place + amount) % width)

def bits_reversed (width : Nat) : (bits : Nat) → Nat
  | bits => from_places width fun place => bit_at bits (width - 1 - place)

def bytes_swapped (width : Nat) : (bits : Nat) → Nat
  | bits =>
      from_places width fun place => bit_at bits (width - 8 - place / 8 * 8 + place % 8)

-- The low bits, spread over the places where the mask is set.
def deposited (width : Nat) : (bits mask : Nat) → Nat
  | bits, mask =>
      from_places width
        fun place => bit_at mask place && bit_at bits (count_places place (bit_at mask))

-- The bits where the mask is set, packed into the low places.
def extracted (width : Nat) : (bits mask : Nat) → Nat
  | bits, mask =>
      sum_places width
        fun place =>
          cond (bit_at mask place && bit_at bits place)
            (2 ^ count_places place (bit_at mask)) 0

-- The low bits of a product whose additions are exclusive ors.
def carryless_product (width : Nat) : (a b : Nat) → Nat
  | a, b =>
      (from_places width)
        fun place =>
          eqb (count_places (place + 1) (fun i => bit_at a i && bit_at b (place - i)) % 2)
            1

end Rattle.Language
