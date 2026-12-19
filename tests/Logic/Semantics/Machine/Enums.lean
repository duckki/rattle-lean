-- Ported from rattle/logic/semantics/machine/tests/src/Enums.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Enums
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Language.Layouts

-- Stores `Some(None)`, and then reads the variant of the outer or the inner option.
def nested_variant : (part : Place → Place) → Program :=
  fun part =>
    program x86_64 types
      [fn [] (.int .u32) [.non_null, .named 3, .named 4, .int .u32]
        fun x inner outer variant =>
          .with_storage x (.named 4)
            (inner ≔ .construct (.named 3) 0 []
              ⨾ outer ≔ .construct (.named 4) 1 [.copy inner]
              ⨾ .store («at» x (.named 4)) (.copy outer)
              ⨾ variant ≔ .variant_at (part («at» x (.named 4)))
              ⨾ .return (.copy variant)
              ⨾ .skip)
          ⨾ .skip]

-- case outer_is_some
#guard Ends (nested_variant fun whole => whole) [] (.returned (.int .u32 (.pos 1)))
-- case inner_is_none
#guard
  Ends (nested_variant fun whole => .field_of whole 1 0) []
    (.returned (.int .u32 (.pos 0)))
-- Types are nominal, so one option's `None` is not another's.
-- case wrong_enum_faults
#guard
  Ends
    (program x86_64 types
      [fn [] .unit [.named 1]
        fun x => x ≔ .construct (.named 2) 0 [] ⨾ .abort .user_abort ⨾ .skip])
    [] .faulted
-- case wrong_variant_faults
#guard
  Ends
    (program x86_64 types
      [fn [] .unit [.named 6, .int .u32]
        fun x field =>
          x ≔ .construct (.named 6) 0 [.constant (.int .u32) 1]
          ⨾ field ≔ .extract (.copy x) 1 0
          ⨾ .abort .user_abort
          ⨾ .skip])
    [] .faulted
-- case uninit_is_a_value
#guard
  Ends
    (program x86_64 []
      [fn [] .unit [.maybe_uninit long]
        fun x =>
          x ≔ .operand (.constant (.maybe_uninit long) 0)
          ⨾ .return (.constant .unit 0)
          ⨾ .skip])
    [] (.returned .unit)

end Tests.Machine.Enums
