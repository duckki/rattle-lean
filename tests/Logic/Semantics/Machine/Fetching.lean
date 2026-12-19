-- Ported from rattle/logic/semantics/machine/tests/src/Fetching.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Machine.Threads

namespace Tests.Machine.Fetching
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)

def two_threads (main child : Tests.Machine.Threads.Code) : Program :=
  program x86_64 [] (Tests.Machine.Threads.two_threads main child)

-- `main` fetches with 1 and returns what it found. The child adds 2.
def contended : Target → BinaryOp → Program :=
  fun target op =>
    let plain :=
      two_threads
        (fun x _ _ a _ _ =>
          a ≔ .intrinsic (.fetch op .acquire_release long) [.copy x, .constant long 1]
          ⨾ .return (.copy a)
          ⨾ .skip)
        fun x _ _ a _ _ =>
          a
            ≔ .intrinsic (.fetch (.add .wrapping) .acquire_release long)
                [.copy x, .constant long 2]
          ⨾ .return (.constant .unit 0)
          ⨾ .skip;
    { plain with declarations := { plain.declarations with target } }

-- In each of these the child goes right after `main`'s first access.
-- case a_failed_try_is_repeated
#guard
  scheduled [(0, 0), (0, 0), (1, 0)] (contended x86_64 .bit_or) (.returned (number 2)) []
-- case one_instruction_is_already_done
#guard
  scheduled [(0, 0), (0, 0), (1, 0)]
    (contended ({ x86_64 with has_fetch := fun _ _ => true }) .bit_or)
    (.returned (number 0)) []
-- case so_is_a_subtraction_on_any_target
#guard
  scheduled [(0, 0), (0, 0), (1, 0)] (contended x86_64 (.sub .wrapping))
    (.returned (number 0)) []

-- The same, but `main` does this and then returns the word.
def left_by : ((x a nothing : Local) → Statement) → Program :=
  fun change =>
    two_threads
      (fun x _ _ a _ nothing =>
        change x a nothing
        ⨾ a ≔ .intrinsic (.atomic_load .acquire_release long) [.copy x]
        ⨾ .return (.copy a)
        ⨾ .skip)
      fun x _ _ a _ _ =>
        a
          ≔ .intrinsic (.fetch (.add .wrapping) .acquire_release long)
              [.copy x, .constant long 2]
        ⨾ .return (.constant .unit 0)
        ⨾ .skip

-- An xor with 2 leaves 0 if it comes after the child's addition, and 4 if it comes before.
-- case the_second_try_writes
#guard
  scheduled [(0, 0), (0, 0), (1, 0)]
    (left_by
      fun x a _ =>
        a
        ≔ .intrinsic (.fetch .bit_xor .acquire_release long) [.copy x, .constant long 2])
    (.returned (number 0)) []

-- `x` holds `y`'s address with no provenance. The child stores `y` between the load and the try.
def same_address : (use_result : Bool) → Program :=
  fun use_result =>
    two_threads
      (fun x y _ a _ nothing =>
        a ≔ .intrinsic Intrinsic.addr [.copy y]
        ⨾ nothing
          ≔ .intrinsic (Intrinsic.atomic_store .acquire_release long) [.copy x, .copy a]
        ⨾ 0 ≔ .intrinsic (.fetch .bit_or .acquire_release .raw_pointer) [.copy x, word 0]
        ⨾ 0
          ≔ cond use_result (Rvalue.operand (.copy 0))
              (.intrinsic (.atomic_load .acquire_release .raw_pointer) [.copy x])
        ⨾ a ≔ .load («at» 0 long)
        ⨾ .return (.copy a)
        ⨾ .skip)
      fun x y _ _ _ nothing =>
        nothing
          ≔ .intrinsic (Intrinsic.atomic_store .acquire_release .raw_pointer)
              [.copy x, .copy y]
        ⨾ .return (.constant .unit 0)
        ⨾ .skip

-- case the_result_has_the_provenance_found
#guard
  scheduled [(0, 0), (0, 0), (0, 0), (1, 0)] (same_address true) (.returned (number 0)) []
-- case and_so_do_the_bytes_written
#guard
  scheduled [(0, 0), (0, 0), (0, 0), (1, 0)] (same_address false) (.returned (number 0))
    []

end Tests.Machine.Fetching
