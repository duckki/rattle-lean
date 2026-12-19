-- Binary format references under rattle/
--   compiler/mir/src/bytes.rt
--   compiler/mir/src/pack.rt
--   compiler/mir/src/raw.rt
--   compiler/mir/src/constant.rt
--   compiler/encoding/src/compact.rt
-- Eager bounded ByteArray decoding in place of compiler readers and borrowed
-- views. Validates list lengths, tags, UTF-8, and section boundaries.
-- This code has no AnTT equivalence proof.
-- Adapted to Lean from Rattle, Copyright 2026 Anthropic PBC, Apache-2.0.
module

public import Rattle.Logic.Semantics.Integers.Integer

@[expose] public section
namespace Rattle.Codec

variable {α β : Type}

structure Cursor where
  bytes : ByteArray
  pos : Nat
  stop : Nat

abbrev Parser := StateT Cursor (Except String)

def failureAt (reason : String) : Parser α := do
  throw s!"byte {(← get).pos}: {reason}"

def remaining : Parser Nat := do
  let c ← get
  return c.stop - c.pos

-- A packed item or list may leave unused bytes inside its declared length.
-- The next field always starts at the end of that region.
def bounded (n : Nat) (action : Parser α) : Parser α := do
  let c ← get
  if c.pos + n > c.stop then failureAt s!"truncated {n}-byte field"
  set { c with stop := c.pos + n }
  let x ← action
  set { c with pos := c.pos + n }
  return x

-- Files and checksummed sections must be consumed exactly.
def within (n : Nat) (action : Parser α) : Parser α :=
  bounded n do
    let x ← action
    if (← remaining) != 0 then failureAt "trailing bytes"
    return x

def parse (bytes : ByteArray) (action : Parser α) : Except String α :=
  (within bytes.size action).run' ⟨bytes, 0, bytes.size⟩

def byte : Parser Nat := do
  let c ← get
  if c.pos >= c.stop then failureAt "unexpected end of input"
  set { c with pos := c.pos + 1 }
  return c.bytes[c.pos]!.toNat

def takeBytes (n : Nat) : Parser ByteArray := do
  let c ← get
  if c.pos + n > c.stop then failureAt "truncated bytes"
  set { c with pos := c.pos + n }
  return c.bytes.extract c.pos (c.pos + n)

def number (n : Nat) : Parser Nat := do
  let mut result := 0
  for i in [:n] do
    result := result ||| ((← byte) <<< (8 * i))
  return result

def word64 := number 8
def word32 := number 4

def packedField (action : Parser α) : Parser α := do
  bounded (← word32) action

-- The outer encoding requires the shortest representation.
def compact : Parser Nat := do
  let b ← byte
  if b < 255 then return b
  let n ← word32
  if n < 255 then failureAt "noncanonical compact number"
  return n

-- compiler/mir/specs/Internal/Parser.antt allows either width for small u32s.
def u32 : Parser Nat := do
  let b ← byte
  if b == 255 then word32 else return b

def boolean : Parser Bool := do
  return (← byte) != 0

def signed64 : Parser Integers.ℤ := do
  let negative ← boolean
  let d ← word64
  if d >= 2 ^ 63 then failureAt "signed distance out of bounds"
  return if negative then .negsuc d else .pos d

def wide : Parser Nat := do
  match ← byte with
  | 0 => u32
  | 1 => word64
  | 2 => number 16
  | _ => failureAt "invalid wide integer"

def text (n : Nat) : Parser String := do
  let some name := String.fromUTF8? (← takeBytes n) | failureAt "invalid UTF-8"
  return name

def pair (first : Parser α) (second : Parser β) : Parser (α × β) := do
  return (← first, ← second)

def optionalField (action : Parser α) : Parser (Option α) := do
  match ← byte with
  | 0 => return none
  | 1 => return some (← action)
  | tag => failureAt s!"invalid option tag {tag}"

def many (count : Nat) (action : Parser α) : Parser (List α) := do
  if count > (← remaining) then failureAt "impossible list length"
  let mut xs := []
  for _ in [:count] do
    xs := (← action) :: xs
  return xs.reverse

def packed (action : Parser α) : Parser (List α) := do
  let count ← u32
  if count == 0 then return []
  packedField (many (count - 1) action)

end Rattle.Codec
