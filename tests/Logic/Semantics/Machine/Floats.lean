-- Ported from rattle/logic/semantics/machine/tests/src/Floats.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Floats
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Language.Layouts

def f64 : Ty :=
  .float .binary64

def maybe : Ty :=
  .maybe_nan .binary64

-- Divides by zero, stores the result at `place`, and goes on.
def after_dividing
    : Target
      → (dividend : Nat) → ((place quotient plain bits raw : Local) → Body) → Program :=
  fun target dividend rest =>
    program target []
      [fn [] long [.non_null, maybe, f64, long, .maybe_uninit long]
        fun place quotient plain bits raw =>
          quotient
            ≔ .binary (.div .strict) maybe (.constant maybe dividend) (.constant maybe 0)
          ⨾ .with_storage place maybe
              (.store («at» place maybe) (.copy quotient)
                ⨾ rest place quotient plain bits raw)
          ⨾ .return (.copy bits)
          ⨾ .skip]

def as_an_integer : (place quotient plain bits raw : Local) → Body :=
  fun place _ _ bits _ => bits ≔ .load («at» place long) ⨾ .skip

-- case a_number_has_its_bits
#guard
  [x86_64, narrow, reversed].all
    fun target =>
      Ends (after_dividing target 1 as_an_integer) []
        (.returned (number 0x7ff0000000000000))
-- case a_store_gives_the_nan_some
#guard
  Ends (after_dividing x86_64 0 as_an_integer) [] (.returned (number 0x7ff8000000000000))

def zero_over_zero : Mode → Program :=
  fun mode =>
    program x86_64 []
      [fn [] f64 [f64]
        fun x =>
          x ≔ .binary (.div mode) f64 (.constant f64 0) (.constant f64 0)
          ⨾ .return (.copy x)
          ⨾ .skip]

-- case so_does_any_nan_division
#guard Ends (zero_over_zero .any_nan) [] (.returned (.float .binary64 0x7ff8000000000000))
-- case strict_division_faults
#guard Ends (zero_over_zero .strict) [] .faulted
-- case it_survives_a_copy
#guard
  [x86_64, narrow, reversed].all
    fun target =>
      Ends
        (after_dividing target 0
          fun place quotient plain bits raw =>
            raw ≔ .load («at» place (.maybe_uninit long))
            ⨾ .store («at» place (.maybe_uninit long)) (.copy raw)
            ⨾ quotient ≔ .load («at» place maybe)
            ⨾ plain ≔ .choose_bits .binary64 (.copy quotient)
            ⨾ bits ≔ .bit_cast f64 long (.copy plain)
            ⨾ .skip)
        [] (.returned (number 0x7ff8000000000000))

end Tests.Machine.Floats
