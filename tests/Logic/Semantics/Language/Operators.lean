-- Ported from rattle/logic/semantics/language/tests/src/Operators.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Language.Operators
open Rattle.Language Rattle.Integers

-- case add_to_the_limit
#guard
  binary_value (.add .strict) (.int .u8 (.pos 254)) (.int .u8 (.pos 1))
  == some (.int .u8 (.pos 255))

-- case add_overflows
#guard binary_value (.add .strict) (.int .u8 (.pos 255)) (.int .u8 (.pos 1)) == none

-- case sub_below_zero
#guard binary_value (.sub .strict) (.int .u32 (.pos 0)) (.int .u32 (.pos 1)) == none

-- case signed_sub
#guard
  binary_value (.sub .strict) (.int .i8 (negative 1)) (.int .i8 (.pos 127))
  == some (.int .i8 (negative 128))

-- case mul_overflows
#guard
  binary_value (.mul .strict) (.int .u64 (.pos 4294967296)) (.int .u64 (.pos 4294967296))
  == none

-- case signed_mul
#guard
  binary_value (.mul .strict) (.int .i16 (negative 3)) (.int .i16 (negative 4))
  == some (.int .i16 (.pos 12))

-- case div_rounds_toward_zero
#guard
  binary_value (.div .strict) (.int .i32 (negative 7)) (.int .i32 (.pos 2))
  == some (.int .i32 (negative 3))

-- case rem_has_the_left_sign
#guard
  binary_value (.rem .strict) (.int .i32 (negative 7)) (.int .i32 (.pos 2))
  == some (.int .i32 (negative 1))

-- case div_by_zero
#guard binary_value (.div .strict) (.int .u8 (.pos 1)) (.int .u8 (.pos 0)) == none

-- case rem_by_zero
#guard binary_value (.rem .strict) (.int .u8 (.pos 1)) (.int .u8 (.pos 0)) == none

-- case min_div_minus_one
#guard
  binary_value (.div .strict) (.int .i8 (negative 128)) (.int .i8 (negative 1)) == none

-- case min_rem_minus_one
#guard
  binary_value (.rem .strict) (.int .i8 (negative 128)) (.int .i8 (negative 1)) == none

-- case and_of_negative
#guard
  binary_value .bit_and (.int .i8 (negative 2)) (.int .i8 (.pos 7))
  == some (.int .i8 (.pos 6))

-- case or_of_negative
#guard
  binary_value .bit_or (.int .i8 (negative 8)) (.int .i8 (.pos 11))
  == some (.int .i8 (negative 5))

-- case xor_of_negative
#guard
  binary_value .bit_xor (.int .i8 (negative 1)) (.int .i8 (.pos 5))
  == some (.int .i8 (negative 6))

-- case shl_drops_bits
#guard
  binary_value (.shl .strict) (.int .u8 (.pos 129)) (.int .u32 (.pos 1))
  == some (.int .u8 (.pos 2))

-- case shl_into_the_sign
#guard
  binary_value (.shl .strict) (.int .i8 (.pos 1)) (.int .i8 (.pos 7))
  == some (.int .i8 (negative 128))

-- case shr_rounds_down
#guard
  binary_value (.shr .strict) (.int .i8 (negative 7)) (.int .i8 (.pos 1))
  == some (.int .i8 (negative 4))

-- case shift_by_the_width
#guard binary_value (.shr .strict) (.int .u8 (.pos 1)) (.int .u8 (.pos 8)) == none

-- case shift_by_negative
#guard binary_value (.shl .strict) (.int .u8 (.pos 1)) (.int .i32 (negative 1)) == none

-- case signed_order
#guard binary_value .lt (.int .i8 (negative 1)) (.int .i8 (.pos 0)) == some (.bool true)

-- case gt_is_strict
#guard binary_value .gt (.int .u8 (.pos 3)) (.int .u8 (.pos 3)) == some (.bool false)

-- case ge_has_its_direction
#guard binary_value .ge (.int .u8 (.pos 2)) (.int .u8 (.pos 3)) == some (.bool false)

-- case mixed_types
#guard binary_value (.add .strict) (.int .u8 (.pos 1)) (.int .u16 (.pos 1)) == none

-- case false_is_less
#guard binary_value .lt (.bool false) (.bool true) == some (.bool true)

-- case neg_of_min
#guard unary_value .neg (.int .i8 (negative 128)) == none

-- case not_flips_bits
#guard unary_value UnaryOp.not (.int .i8 (.pos 5)) == some (.int .i8 (negative 6))

-- case cast_keeps_the_number
#guard cast_value (.int .i64) (.int .i8 (negative 1)) == some (.int .i64 (negative 1))

-- case cast_never_wraps
#guard cast_value (.int .u8) (.int .i8 (negative 1)) == none

-- case two_is_no_bool
#guard constant_value .bool 2 == none

-- case negative_constant
#guard constant_value (.int .i8) 0xff == some (.int .i8 (negative 1))

-- case eq_sees_the_sign
#guard binary_value .eq (.int .i8 (negative 1)) (.int .i8 (.pos 1)) == some (.bool false)

-- case ne_of_equals
#guard binary_value .ne (.int .u8 (.pos 1)) (.int .u8 (.pos 1)) == some (.bool false)

-- case le_of_equals
#guard binary_value .le (.int .u8 (.pos 1)) (.int .u8 (.pos 1)) == some (.bool true)

-- case true_is_one
#guard cast_value (.int .i8) (.bool true) == some (.int .i8 (.pos 1))

-- case add_wraps
#guard
  binary_value (.add .wrapping) (.int .u8 (.pos 200)) (.int .u8 (.pos 100))
  == some (.int .u8 (.pos 44))

-- case sub_wraps
#guard
  binary_value (.sub .wrapping) (.int .u8 (.pos 0)) (.int .u8 (.pos 1))
  == some (.int .u8 (.pos 255))

-- case mul_wraps_into_the_sign
#guard
  binary_value (.mul .wrapping) (.int .i8 (.pos 100)) (.int .i8 (.pos 2))
  == some (.int .i8 (negative 56))

-- case truncating_keeps_the_low_bits
#guard truncated_value (.int .u8) (.int .i16 (negative 2)) == some (.int .u8 (.pos 254))

-- case widening_extends_the_sign
#guard
  truncated_value (.int .u16) (.int .i8 (negative 1)) == some (.int .u16 (.pos 65535))

-- case division_wraps
#guard
  binary_value (.div .wrapping) (.int .i8 (negative 128)) (.int .i8 (negative 1))
  == some (.int .i8 (negative 128))

-- case sub_saturates
#guard
  binary_value (.sub .saturating) (.int .i8 (negative 100)) (.int .i8 (.pos 100))
  == some (.int .i8 (negative 128))

-- case max_sees_the_sign
#guard
  binary_value (.max .strict) (.int .i8 (negative 1)) (.int .i8 (.pos 1))
  == some (.int .i8 (.pos 1))

-- case abs_of_min_wraps
#guard
  unary_value (.abs .wrapping) (.int .i8 (negative 128)) == some (.int .i8 (negative 128))

-- case counting_leading_zeros
#guard unary_value .leading_zeros (.int .u8 (.pos 20)) == some (.int .u8 (.pos 3))

-- case counting_trailing_zeros
#guard unary_value .trailing_zeros (.int .u8 (.pos 20)) == some (.int .u8 (.pos 2))

-- case zero_is_all_zeros
#guard unary_value .trailing_zeros (.int .u16 (.pos 0)) == some (.int .u16 (.pos 16))

-- case counting_a_negatives_ones
#guard unary_value .count_ones (.int .i8 (negative 2)) == some (.int .i8 (.pos 7))

-- case a_wide_product
#guard
  binary_value (.mul .strict) (.int .u128 (.pos (2 ^ 64))) (.int .u128 (.pos (2 ^ 63)))
  == some (.int .u128 (.pos (2 ^ 127)))

-- case overflows_if_signed
#guard
  binary_value (.mul .strict) (.int .i128 (.pos (2 ^ 64))) (.int .i128 (.pos (2 ^ 63)))
  == none
end Tests.Language.Operators
