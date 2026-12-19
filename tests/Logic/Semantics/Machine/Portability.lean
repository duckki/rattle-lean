-- Ported from rattle/logic/semantics/machine/tests/src/Portability.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Portability
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Language.Layouts

-- Stores a `u64` at the start of a page, and goes on.
def after_storing : Target → Nat → ((page n : Local) → Body) → Program :=
  fun target first rest =>
    program target []
      [fn [] long [.raw_pointer, long, .int .u8]
        fun page n _ =>
          page ≔ .intrinsic .map_pages [word 8]
          ⨾ .store («at» page long) (.constant long first)
          ⨾ rest page n]

def first_byte : Target → Program :=
  fun target =>
    after_storing target 0x0100000000000002
      fun page n =>
        2 ≔ .load («at» page (.int .u8))
        ⨾ n ≔ .cast (.int .u8) long (.copy 2)
        ⨾ .return (.copy n)
        ⨾ .skip

-- case byte_order_shows
#guard
  Ends (first_byte x86_64) [] (.returned (number 2))
  && Ends (first_byte reversed) [] (.returned (number 1))

-- Adds 1 to 255, and replaces the sum by 7 if it is 256.
def counting : Target → Program :=
  fun target =>
    after_storing target 255
      fun page n =>
        n
          ≔ .intrinsic (.fetch (.add .wrapping) .acquire_release long)
              [.copy page, .constant long 1]
        ⨾ n
          ≔ .intrinsic (.compare_exchange .acquire_release long)
              [.copy page, .constant long 256, .constant long 7]
        ⨾ n ≔ .load («at» page long)
        ⨾ .return (.copy n)
        ⨾ .skip

-- case atomics_follow_it
#guard
  Ends (counting x86_64) [] (.returned (number 7))
  && Ends (counting reversed) [] (.returned (number 7))
-- case too_wide_an_atomic_faults
#guard Ends (counting narrow) [] .faulted

-- Reads the variant of a zeroed `(u8, Option<&T>)`'s second field, which needn't be aligned to
-- its size.
def matching : Target → Program :=
  fun target =>
    program target [structType [.int .u8, .named 1], enumType [[], [.non_null]]]
      [fn [] (.int .u32) [.raw_pointer, .int .u32]
        fun page n =>
          page ≔ .intrinsic .map_pages [word 16]
          ⨾ n ≔ .variant_at (.field_of («at» page (.named 0)) 0 1)
          ⨾ .return (.copy n)
          ⨾ .skip]

-- case a_niche_can_be_read
#guard
  [x86_64, narrow, reversed].all
    fun target => Ends (matching target) [] (.returned (.int .u32 (.pos 0)))

end Tests.Machine.Portability
