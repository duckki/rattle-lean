-- Ported from rattle/logic/semantics/language/tests/src/{Recorded,Cases}.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Language.Recorded
open Rattle.Language

inductive Case where
  | one : UnaryOp → Nat → Case
  | two : BinaryOp → Nat → Nat → Case
  | by_amount : BinaryOp → Nat → Nat → Case
  | funnel : Bool → Nat → Nat → Nat → Case
  | pair : WideOp → List Nat → Case
  | carrying : WideOp → Nat → Nat → Case

def bits_of : Value → Option Nat
  | .int ty n => only_if (fits ty n) (to_bits ty n)
  | .bool b => some (cond b 1 0)
  | _ => none

def single (result : Option Value) := result.map (fun v => [v])

def results (ty : IntTy) (item : Case) : Option (List Value) :=
  let number := fun n => Value.int ty (from_bits ty n)
  match item with
  | .one op a => single (unary_value op (number a))
  | .two op a b => single (binary_value op (number a) (number b))
  | .by_amount op a b => single (binary_value op (number a) (.int .u32 (.pos b)))
  | .funnel left a b n =>
      single (funnel_value left [number a, number b, .int .u32 (.pos n)])
  | .pair op operands => wide_values op (operands.map number)
  | .carrying op a b => wide_values op [number a, number b, .bool true]

def all_agree (ty : IntTy) (cases : List (Case × List Nat)) : Bool :=
  cases.all
    fun (item, expected) => ((results ty item).bind (traverse bits_of)) == some expected

-- case i16_agrees
#guard
  all_agree .i16
    [
      (.one .swap_bytes 0x1b8c, [0x8c1b]),
      (.one .reverse_bits 0x1b8c, [0x31d8]),
      (.one .leading_zeros 0x1b8c, [0x3]),
      (.one .trailing_zeros 0x1b8c, [0x2]),
      (.one .count_ones 0x1b8c, [0x7]),
      (.by_amount .rotate_left 0xf003 19, [0x801f]),
      (.by_amount .rotate_right 0xf003 19, [0x7e00]),
      (.by_amount (.shl .wrapping) 0xf003 19, [0x8018]),
      (.by_amount (.shr .wrapping) 0xf003 19, [0xfe00]),
      (.two .bit_deposit 0xf003 0x1b8c, [0xc]),
      (.two .bit_extract 0xf003 0x1b8c, [0x40]),
      (.two .carryless_mul 0xf003 0x1b8c, [0x6c94]),
      (.funnel true 0xf003 0x1b8c 15, [0x8dc6]),
      (.funnel false 0xf003 0x1b8c 15, [0xe006]),
      (.two .three_way 0xf003 0x1b8c, [0xff]),
      (.pair .overflowing_add [0xf003, 0x1b8c], [0xb8f, 0]),
      (.pair .overflowing_sub [0xf003, 0x1b8c], [0xd477, 0]),
      (.pair .overflowing_mul [0xf003, 0x1b8c], [0x92a4, 1]),
      (.carrying .overflowing_add 0xf003 0x1b8c, [0xb90, 0]),
      (.carrying .overflowing_sub 0xf003 0x1b8c, [0xd476, 0]),
      (.pair .widening_mul [0xf003, 0x1b8c], [0x92a4, 0xfe47]),
      (.pair .widening_mul [0xf003, 0x1b8c, 0x8000, 0x8000], [0x92a4, 0xfe46]),
      (.two (.div .wrapping) 0xf003 0x1b8c, [0x0]),
      (.two (.rem .wrapping) 0xf003 0x1b8c, [0xf003]),
    ]

-- case u32_agrees
#guard
  all_agree .u32
    [
      (.pair .widening_carryless_mul [0x36ee7c87, 0x36ee7c87], [0x15504015, 0x5145454]),
      (.one .swap_bytes 0xbcd2f4d9, [0xd9f4d2bc]),
      (.one .reverse_bits 0xbcd2f4d9, [0x9b2f4b3d]),
      (.one .leading_zeros 0xbcd2f4d9, [0x0]),
      (.one .trailing_zeros 0xbcd2f4d9, [0x0]),
      (.one .count_ones 0xbcd2f4d9, [0x13]),
      (.by_amount .rotate_left 0x36ee7c87 35, [0xb773e439]),
      (.by_amount .rotate_right 0x36ee7c87 35, [0xe6ddcf90]),
      (.by_amount (.shl .wrapping) 0x36ee7c87 35, [0xb773e438]),
      (.by_amount (.shr .wrapping) 0x36ee7c87 35, [0x6ddcf90]),
      (.two .bit_deposit 0x36ee7c87 0xbcd2f4d9, [0xa4d22019]),
      (.two .bit_extract 0x36ee7c87 0xbcd2f4d9, [0x375f1]),
      (.two .carryless_mul 0x36ee7c87 0xbcd2f4d9, [0x742dfe8f]),
      (.funnel true 0x36ee7c87 0xbcd2f4d9 31, [0xde697a6c]),
      (.funnel false 0x36ee7c87 0xbcd2f4d9 31, [0x6ddcf90f]),
      (.two .three_way 0x36ee7c87 0xbcd2f4d9, [0xff]),
      (.pair .overflowing_add [0x36ee7c87, 0xbcd2f4d9], [0xf3c17160, 0]),
      (.pair .overflowing_sub [0x36ee7c87, 0xbcd2f4d9], [0x7a1b87ae, 1]),
      (.pair .overflowing_mul [0x36ee7c87, 0xbcd2f4d9], [0x29963a6f, 1]),
      (.carrying .overflowing_add 0x36ee7c87 0xbcd2f4d9, [0xf3c17161, 0]),
      (.carrying .overflowing_sub 0x36ee7c87 0xbcd2f4d9, [0x7a1b87ad, 1]),
      (.pair .widening_mul [0x36ee7c87, 0xbcd2f4d9], [0x29963a6f, 0x2884679f]),
      (.pair .widening_mul [0x36ee7c87, 0xbcd2f4d9, 0x0, 0x0], [0x29963a6f, 0x2884679f]),
      (.two (.div .wrapping) 0x36ee7c87 0xbcd2f4d9, [0x0]),
      (.two (.rem .wrapping) 0x36ee7c87 0xbcd2f4d9, [0x36ee7c87]),
    ]

end Tests.Language.Recorded
