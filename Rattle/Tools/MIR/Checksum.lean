-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Checksum and section framing for rattle/compiler/encoding/src/checksum.rt.

module

public import Rattle.Tools.MIR.Reader

@[expose] public section
namespace Rattle.Codec

variable {α : Type}

def seed : UInt64 := 0x8f3ad52c69e41b7d

def mix (state word : UInt64) : UInt64 :=
  let x := state ^^^ (word * 0xd6b14c937e25a8f7)
  ((x <<< 29) ||| (x >>> 35)) * seed

def checksum (bytes : ByteArray) : UInt64 :=
  Id.run do
    let mut lanes := #[seed, seed, seed, seed]
    -- Rattle always hashes a padded final block, including after a full one.
    for block in [:bytes.size / 32 + 1] do
      for lane in [:4] do
        let mut word := 0
        for i in [:8] do
          let index := block * 32 + lane * 8 + i
          if h : index < bytes.size then
            word := word ||| (bytes[index].toUInt64 <<< (8 * i).toUInt64)
        lanes := lanes.modify lane (mix · word)
    return lanes.foldl mix bytes.size.toUInt64

def checked (size : Nat) (action : Parser α) : Parser α := do
  let c ← get
  if size + 8 > (← remaining) then failureAt "truncated checksummed section"
  let sum := checksum (c.bytes.extract c.pos (c.pos + size))
  set { c with pos := c.pos + size }
  if (← word64) != sum.toNat then failureAt "checksum mismatch"
  set c
  let result ← within size action
  modify fun s => { s with pos := s.pos + 8 }
  return result

end Rattle.Codec
