-- Modified by Anthropic, 2026-12-14
-- Ported from rattle/logic/semantics/language/src/Bytes.antt

module

public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Types
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rattle.Language

open Endianness
open Byte
open Provenance

-- Sequences of bytes, and the numbers and pointers in them.
-- The byte at each offset. How many of them matter is always said separately.
abbrev Bytes : Type := Nat → Byte

structure Range : Type where
  start : Nat
  size : Nat

def range : (start size : Nat) → Range
  | start, size => { start := start, size := size }

def end_of : Range → Nat
  | r => r.start + r.size

def in_range : Range → Nat → Bool
  | r, n => leb r.start n && ltb n (end_of r)

def is_inside : (inner outer : Range) → Bool
  | inner, outer => leb outer.start inner.start && leb (end_of inner) (end_of outer)

-- An empty range overlaps nothing.
def overlap : Range → Range → Bool
  | a, b => ltb (max a.start b.start) (min (end_of a) (end_of b))

def from_offset : Nat → Bytes → Bytes
  | offset, bytes, i => bytes (offset + i)

def overwrite : Range → (new old : Bytes) → Bytes
  | r, new, old, i =>
      (match (in_range r i) with
        | true => new (i - r.start)
        | false => old i)

def from_list : List Byte → Bytes
  | [], _ => uninit
  | (first :: _), 0 => first
  | (_ :: rest), (Nat.succ i) => from_list rest i

def to_list : (size : Nat) → Bytes → List Byte
  | 0, _ => []
  | (Nat.succ size), bytes => bytes 0 :: to_list size fun i => bytes (Nat.succ i)

-- A number's bytes, least significant first.
def digits : Nat → Provenance → Bytes
  | n, provenance, 0 => byte (n % 256) provenance
  | n, provenance, (Nat.succ i) => digits (n / 256) provenance i

def byte_number : Byte → Option Nat
  | byte n _ => some n
  | _ => none

def read_digits : (size : Nat) → Bytes → Option Nat
  | 0, _ => some 0
  | (Nat.succ size), bytes => do
      let low ← byte_number (bytes 0)
      let high ← read_digits size fun i => bytes (Nat.succ i)
      some (low + 256 * high)

-- Converts between that order and the order in memory, in either direction.
def in_order : Endianness → (size : Nat) → Bytes → Bytes
  | Endianness.little_endian, _, bytes, i => bytes i
  | Endianness.big_endian, size, bytes, i => bytes (size - 1 - i)

def number_bytes : Endianness → (size n : Nat) → Provenance → Bytes
  | order, size, n, provenance => in_order order size (digits n provenance)

-- Reading a number ignores provenance.
def read_number : Endianness → (size : Nat) → Bytes → Option Nat
  | order, size, bytes => read_digits size (in_order order size bytes)

def byte_provenance : Byte → Provenance
  | byte _ provenance => provenance
  | _ => Provenance.no_provenance

-- Two functions or tables can have one address, so equal addresses aren't enough.
def same_provenance : Provenance → Provenance → Bool
  | Provenance.no_provenance, Provenance.no_provenance => true
  | (Provenance.to_block a), (Provenance.to_block b) => eqb a b
  | (Provenance.to_function a f), (Provenance.to_function b g) =>
      eqb a b && same_callee f g
  | (Provenance.to_table a v), (Provenance.to_table b w) => eqb a b && same_type v w
  | (Provenance.to_c_function a f), (Provenance.to_c_function b g) => eqb a b && eqb f g
  | _, _ => false

-- A pointer has a provenance only if all its bytes agree on it.
def read_provenance : (size : Nat) → Bytes → Provenance
  | size, bytes =>
      let first := byte_provenance (bytes 0);
      cond (all_below size fun i => same_provenance (byte_provenance (bytes i)) first)
        first Provenance.no_provenance

end Rattle.Language
