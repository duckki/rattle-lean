-- Ported from rattle/logic/semantics/language/tests/src/Floats.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Language.Floats
open Rattle.Language Rattle.Integers

def f32 : Nat → Value := .float .binary32
def f64 : Nat → Value := .float .binary64
def one := f32 0x3f800000
def signaling_nan := f32 0x7f800001
def bare_nan := Value.maybe_nan .binary32 none

-- case division_by_zero_is_infinite
#guard binary_value (.div .strict) one (f32 0) == some (f32 0x7f800000)

-- case making_a_nan_faults
#guard binary_value (.div .strict) (f32 0) (f32 0) == none

-- case so_does_using_one
#guard binary_value (.add .strict) one signaling_nan == none

-- case maybe_nan_makes_one
#guard
  binary_value (.div .strict) (.maybe_nan .binary32 (some 0))
    (.maybe_nan .binary32 (some 0))
  == some bare_nan

-- case a_maybe_nan_takes_a_float
#guard
  binary_value (.add .strict) signaling_nan (.maybe_nan .binary32 (some 0))
  == some bare_nan

-- case formats_do_not_mix
#guard binary_value (.add .strict) one (f64 0) == none

-- case comparisons_are_total
#guard binary_value .ge signaling_nan one == some (.bool false)

-- case a_nan_differs_from_itself
#guard binary_value .ne bare_nan bare_nan == some (.bool true)

-- case testing_for_a_nan
#guard
  traverse (unary_value .is_nan)
    [bare_nan, signaling_nan, .maybe_nan .binary32 (some 0), f32 0x7f800000]
  == some [.bool true, .bool true, .bool false, .bool false]

-- case negation_keeps_a_payload
#guard unary_value .neg signaling_nan == some (f32 0xff800001)

-- case a_float_has_every_pattern
#guard
  reinterpreted_value (.float .binary32) (.int .u32 (.pos 0x7f800001))
  == some signaling_nan

-- case a_maybe_nan_has_none
#guard reinterpreted_value (.int .u32) (.maybe_nan .binary32 (some 0)) == none

-- case an_integer_at_the_bound
#guard cast_value (.float .binary32) (.int .u32 (.pos (2 ^ 24))) == some (f32 0x4b800000)

-- case an_exact_one_past_it_faults
#guard cast_value (.float .binary32) (.int .u32 (.pos (2 ^ 25))) == none

-- case a_whole_number
#guard cast_value (.int .i8) (f32 0xc3000000) == some (.int .i8 (negative 128))

-- case a_fraction_faults
#guard cast_value (.int .u8) (f32 0x3fc00000) == none

-- case so_does_negative_zero
#guard cast_value (.int .u8) (f32 0x80000000) == none

-- case and_a_nan
#guard cast_value (.float .binary64) signaling_nan == none

-- case a_subnormal_widens
#guard cast_value (.float .binary64) (f32 1) == some (f64 0x36a0000000000000)

-- case an_infinity_narrows
#guard cast_value (.float .binary32) (f64 0x7ff0000000000000) == some (f32 0x7f800000)

-- case a_tenth_does_not
#guard cast_value (.float .binary32) (f64 0x3fb999999999999a) == none

-- case but_it_rounds
#guard
  rounded_value .strict (.float .binary32) (f64 0x3fb999999999999a)
  == some (f32 0x3dcccccd)

-- case rounding_forgets_a_nans_bits
#guard rounded_value .strict (.maybe_nan .binary32) signaling_nan == some bare_nan

-- case but_never_invents_them
#guard rounded_value .strict (.float .binary32) bare_nan == none

-- case a_tie_rounds_to_even
#guard
  rounded_value .strict (.float .binary32) (.int .u32 (.pos (2 ^ 24 + 1)))
  == some (f32 0x4b800000)

-- case truncating_drops_a_fraction
#guard truncated_value (.int .i8) (f32 0xbfc00000) == some (.int .i8 (negative 1))

-- case even_just_below_zero
#guard truncated_value (.int .u8) (f32 0xbf000000) == some (.int .u8 (.pos 0))

-- case but_does_not_saturate
#guard truncated_value (.int .u64) (f32 0x7f800000) == none

-- case or_take_a_nan
#guard truncated_value (.int .u8) signaling_nan == none

-- case copying_a_sign
#guard binary_value .copy_sign signaling_nan (f32 0x80000000) == some (f32 0xff800001)

-- case a_bare_nan_has_no_sign
#guard binary_value .copy_sign one bare_nan == none

-- case the_canonical_nan
#guard unary_value .canonical bare_nan == some (f32 0x7fc00000)

-- case floats_do_not_wrap
#guard binary_value (.add .wrapping) one one == none

-- case min_ignores_a_nan
#guard binary_value (.min .strict) signaling_nan one == some one

-- case of_two_zeros_it_gives_the_first
#guard binary_value (.min .strict) (f32 0) (f32 0x80000000) == some (f32 0)

-- case minimum_keeps_a_nan
#guard binary_value (.minimum .strict) one bare_nan == some bare_nan

-- case and_orders_the_zeros
#guard binary_value (.minimum .strict) (f32 0) (f32 0x80000000) == some (f32 0x80000000)

-- case as_maximum_does
#guard binary_value (.maximum .strict) (f32 0x80000000) (f32 0) == some (f32 0)

-- case the_greater_number
#guard binary_value (.maximum .strict) one (f32 0) == some one

-- case an_infinity_saturates
#guard saturated_value (.int .u8) (f32 0x7f800000) == some (.int .u8 (.pos 255))

-- case and_a_nan_gives_0
#guard saturated_value (.int .i8) bare_nan == some (.int .i8 (.pos 0))

-- case truncating_to_128_bits
#guard truncated_value (.int .u128) (f32 0x7f000000) == some (.int .u128 (.pos (2 ^ 127)))

-- case saturating_at_128_bits
#guard
  saturated_value (.int .u128) (f32 0x7f800000)
  == some (.int .u128 (.pos 0xffffffffffffffffffffffffffffffff))

end Tests.Language.Floats
