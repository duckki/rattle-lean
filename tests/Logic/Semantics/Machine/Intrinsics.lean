-- Ported from rattle/logic/semantics/machine/tests/src/Intrinsics.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Intrinsics
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Language.Layouts
open Rattle.Integers (negative)

def byte : Nat → Operand :=
  .constant (.int .u8)

abbrev Example := (first second spare result : Local) → (rest : Body) → Body

-- `first` points to the bytes 1, 2, 3 and then zeros, and `second` to the 2.
def «example» : (spare result : Ty) → Example → Program :=
  fun spare_type ty body =>
    program x86_64 [structType [.int .u8, .bool]]
      [fn [] ty [.raw_pointer, .raw_pointer, spare_type, ty]
        fun first second spare result =>
          first ≔ .intrinsic .map_pages [word 16]
          ⨾ .store («at» first long) (.constant long 0x030201)
          ⨾ second ≔ .intrinsic .offset [.copy first, .constant .isize 1]
          ⨾ body first second spare result (.return (.copy result) ⨾ .skip)]

def Gives : Program → Value → Bool :=
  fun whole value => Ends whole [] (.returned value)

-- Gives the first eight bytes afterwards.
def after_bulk : BulkOp → ((first second : Operand) → List Operand) → Program :=
  fun op operands =>
    «example» .unit long
      fun first second nothing result rest =>
        .bulk nothing op (operands (.copy first) (.copy second))
        ⨾ result ≔ .load («at» first long)
        ⨾ rest

-- case a_copy_may_overlap
#guard
  Gives (after_bulk .copy_bytes fun first second => [second, first, word 3])
    (number 0x03020101)
-- case unless_it_says_not
#guard
  Ends (after_bulk .copy_nonoverlapping fun first second => [second, first, word 2]) []
    .faulted
-- case neighbors_do_not_overlap
#guard
  Gives (after_bulk .copy_nonoverlapping fun first second => [second, first, word 1])
    (number 0x030101)
-- case filling
#guard
  Gives (after_bulk .fill_bytes fun _ second => [second, byte 9, word 3])
    (number 0x09090901)
-- case filling_past_the_end_faults
#guard Ends (after_bulk .fill_bytes fun _ second => [second, byte 9, word 16]) [] .faulted
-- case no_bytes_need_no_block
#guard
  Gives
    (after_bulk .copy_nonoverlapping
      fun _ _ => [.constant .raw_pointer 0, .constant .raw_pointer 1, word 0])
    (number 0x030201)
-- 1, 2, 3 is less than 2, 3, 0, though it is the larger little-endian number.
-- case the_first_byte_decides
#guard
  Gives
    («example» .unit (.int .i8)
      fun first second _ result rest =>
        .bulk result .compare_bytes [.copy first, .copy second, word 3] ⨾ rest)
    (.int .i8 (negative 1))

def after_fetch : BinaryOp → Ty → Operand → Program :=
  fun op ty value =>
    «example» ty long
      fun first _ old result rest =>
        old ≔ .intrinsic (.fetch op .acquire_release ty) [.copy first, value]
        ⨾ result ≔ .load («at» first long)
        ⨾ rest

-- case an_update_wraps_in_its_own_bytes
#guard Gives (after_fetch (.sub .wrapping) (.int .u8) (byte 2)) (number 0x0302ff)
-- case setting_a_bit
#guard Gives (after_fetch .bit_or (.int .u8) (byte 2)) (number 0x030203)
-- case raising_to_a_maximum
#guard Gives (after_fetch (.max .strict) (.int .u8) (byte 9)) (number 0x030209)
-- case a_minimum_may_change_nothing
#guard Gives (after_fetch (.min .strict) (.int .u8) (byte 9)) (number 0x030201)
-- case a_bool_stays_valid
#guard Gives (after_fetch .bit_nand .bool (.constant .bool 1)) (number 0x030200)
-- case a_strict_update_faults
#guard Ends (after_fetch (.add .strict) (.int .u8) (byte 2)) [] .faulted
-- case so_does_another_operand_type
#guard Ends (after_fetch (.add .wrapping) long (byte 2)) [] .faulted
-- case an_updated_pointer_keeps_its_block
#guard
  Gives
    («example» .raw_pointer (.int .u8)
      fun first second old result rest =>
        .store («at» first .raw_pointer) (.copy second)
        ⨾ old
          ≔ .intrinsic (.fetch (.add .wrapping) .acquire_release .raw_pointer)
              [.copy first, word 7]
        ⨾ second ≔ .load («at» first .raw_pointer)
        ⨾ result ≔ .load («at» second (.int .u8))
        ⨾ rest)
    (.int .u8 (.pos 0))
-- case an_element_of_a_slice
#guard
  Gives
    («example» .unit (.int .u16)
      fun first _ _ result rest =>
        result ≔ .load (.further («at» first (.int .u16)) (word 1)) ⨾ rest)
    (.int .u16 (.pos 3))

def reading : ((second : Local) → Place) → Program :=
  fun place =>
    «example» .isize (.int .u16)
      fun _ second _ result rest => result ≔ .load (place second) ⨾ rest

-- case an_odd_address_needs_unaligned
#guard
  Gives (reading fun second => .unaligned («at» second (.int .u16)))
    (.int .u16 (.pos 0x0302))
  && Ends (reading fun second => «at» second (.int .u16)) [] .faulted
-- case a_count_can_be_negative
#guard
  Gives
    («example» .unit (.int .u8)
      fun _ second _ result rest =>
        result
          ≔ .load
              (.further («at» second (.int .u8)) (.constant .isize 0xffffffffffffffff))
        ⨾ rest)
    (.int .u8 (.pos 1))
-- case pointers_compare
#guard
  Gives
    («example» .unit .bool
      fun first second _ result rest =>
        result ≔ .binary .lt .raw_pointer (.copy first) (.copy second) ⨾ rest)
    (.bool true)

def in_two_steps : (middle result : Ty) → Rvalue → (Operand → Rvalue) → Program :=
  fun middle ty one two =>
    «example» middle ty
      fun _ _ it result rest => it ≔ one ⨾ result ≔ two (.copy it) ⨾ rest

-- case a_pair_has_the_carry
#guard
  Gives
    (in_two_steps (.named 0) .bool
      (.intrinsic (.wide .overflowing_add (.named 0)) [byte 200, byte 100])
      fun pair => .extract pair 0 1)
    (.bool true)

def sevens_as : (count : Nat) → Ty → Program :=
  fun count ty =>
    let bytes := Ty.array (.int .u8) count;
    in_two_steps bytes ty (.intrinsic (.repeat bytes) [byte 7])
      fun it => .intrinsic (.transmute bytes ty) [it]

-- case repeating_and_transmuting
#guard Gives (sevens_as 2 (.int .u16)) (.int .u16 (.pos 0x0707))
-- case sizes_must_agree
#guard Ends (sevens_as 3 (.int .u16)) [] .faulted
-- case the_result_must_be_valid
#guard Ends (sevens_as 1 .bool) [] .faulted
-- case selecting
#guard
  Gives
    (in_two_steps .bool (.int .u8) (.binary .lt (.int .u8) (byte 2) (byte 1))
      fun it => .intrinsic (.select (.int .u8)) [it, byte 5, byte 6])
    (.int .u8 (.pos 6))

end Tests.Machine.Intrinsics
