-- Ported from rattle/logic/semantics/denotation/tests/src/Digest.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Language.Layouts

namespace Tests.Denotation.Digest
open Rattle Rattle.Language Rattle.Denotation
open Tests.Language.Layouts

-- SHA-256 of "abc", through MIR's two steps.
def step (operation : VectorOp) (operands : List (List Nat)) : Option (List Nat) := do
  let locals : Nat → Option Value :=
    fun i => do
      let plan ← operands[i]? >>= just_words
      some (plan.result [])
  let plan ← plan_for ⟨declarations x86_64, []⟩ locals .unit 0 operation
  let it ← as_vector (plan.result [])
  Language.traverse (as_number .u32) it.values

def sums : List Nat → List Nat → List Nat
  | a :: left, b :: right => add32 a b :: sums left right
  | _, _ => []

def compress : (constants words state : List Nat) → Option (List Nat)
  | a :: b :: c :: d :: constants, words, state => do
      let next ←
        step (.sha256_rounds (.copy 0) (.copy 1)) [state, sums [a, b, c, d] words]
      let more ← step (.sha256_schedule (.copy 0)) [words]
      compress constants (words.drop 4 ++ more) next
  | _, _, state => some state

def initial : List Nat :=
  [
    0x6a09e667,
    0xbb67ae85,
    0x3c6ef372,
    0xa54ff53a,
    0x510e527f,
    0x9b05688c,
    0x1f83d9ab,
    0x5be0cd19
  ]

def round_constants : List Nat :=
  [
    0x428a2f98,
    0x71374491,
    0xb5c0fbcf,
    0xe9b5dba5,
    0x3956c25b,
    0x59f111f1,
    0x923f82a4,
    0xab1c5ed5,
    0xd807aa98,
    0x12835b01,
    0x243185be,
    0x550c7dc3,
    0x72be5d74,
    0x80deb1fe,
    0x9bdc06a7,
    0xc19bf174,
    0xe49b69c1,
    0xefbe4786,
    0x0fc19dc6,
    0x240ca1cc,
    0x2de92c6f,
    0x4a7484aa,
    0x5cb0a9dc,
    0x76f988da,
    0x983e5152,
    0xa831c66d,
    0xb00327c8,
    0xbf597fc7,
    0xc6e00bf3,
    0xd5a79147,
    0x06ca6351,
    0x14292967,
    0x27b70a85,
    0x2e1b2138,
    0x4d2c6dfc,
    0x53380d13,
    0x650a7354,
    0x766a0abb,
    0x81c2c92e,
    0x92722c85,
    0xa2bfe8a1,
    0xa81a664b,
    0xc24b8b70,
    0xc76c51a3,
    0xd192e819,
    0xd6990624,
    0xf40e3585,
    0x106aa070,
    0x19a4c116,
    0x1e376c08,
    0x2748774c,
    0x34b0bcb5,
    0x391c0cb3,
    0x4ed8aa4a,
    0x5b9cca4f,
    0x682e6ff3,
    0x748f82ee,
    0x78a5636f,
    0x84c87814,
    0x8cc70208,
    0x90befffa,
    0xa4506ceb,
    0xbef9a3f7,
    0xc67178f2
  ]

-- case the_digest
#guard
  ((compress round_constants [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24]
      initial).bind
    fun state => some (sums initial state))
  == some
      [
        0xba7816bf,
        0x8f01cfea,
        0x414140de,
        0x5dae2223,
        0xb00361a3,
        0x96177a9c,
        0xb410ff61,
        0xf20015ad
      ]

end Tests.Denotation.Digest
