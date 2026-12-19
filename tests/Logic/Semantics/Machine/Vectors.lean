-- Ported from rattle/logic/semantics/machine/tests/src/Vectors.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Vectors
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Language.Layouts (narrow reversed)

def byte : Ty := .int .u8

def bytes (numbers : List Nat) : Rvalue :=
  .construct (.simd byte numbers.length) 0 (numbers.map (.constant byte))

abbrev Example := (a b mask result : Local) → (rest : Body) → Body

-- Starts with a = [1, 200, 3, 7], b = [6, 100, 5, 8] and mask = a < b.
def «example» (ty : Ty) (body : Example) : Program :=
  program x86_64 []
    [fn [] ty [.simd byte 4, .simd byte 4, .simd .bool 4, ty]
      fun a b mask result =>
        a ≔ bytes [1, 200, 3, 7]
        ⨾ b ≔ bytes [6, 100, 5, 8]
        ⨾ .vector mask (.each_lane (.binary .lt byte (.copy a) (.copy b)))
        ⨾ body a b mask result (.return (.copy result) ⨾ .skip)]

def one (operation : Operand → Operand → Operand → VectorOp) : Example :=
  fun a b mask result rest =>
    .vector result (operation (.copy a) (.copy b) (.copy mask)) ⨾ rest

def Gives (ty : IntTy) (numbers : List Nat) (body : Example) : Bool :=
  Ends («example» (.simd (.int ty) numbers.length) body) []
    (.returned
      (.aggregate (.simd_of (.scalar (.int ty)) numbers.length) 0
        (to_values (numbers.map fun n => .int ty (.pos n)))))

def Faults (count : Nat) (body : Example) : Bool :=
  Ends («example» (.simd byte count) body) [] .faulted

-- case splatting
#guard Gives .u8 [9, 9] (one fun _ _ _ => .each_lane (.operand (.constant byte 9)))
-- case adding
#guard
  Gives .u8 [7, 44, 8, 15]
    (one fun a b _ => .each_lane (.binary (.add .wrapping) byte a b))
-- case one_lane_that_overflows_faults
#guard Faults 4 (one fun a b _ => .each_lane (.binary (.add .strict) byte a b))
-- case widening
#guard Gives .u16 [1, 200, 3, 7] (one fun a _ _ => .each_lane (.cast byte (.int .u16) a))
-- case counts_must_agree
#guard Faults 2 (one fun a _ _ => .each_lane (.operand a))
-- case the_minimum
#guard Gives .u8 [1, 100, 3, 7] (one fun a b mask => .select (.true_lanes mask) a b)
-- case as_one_operation
#guard
  Gives .u8 [1, 100, 3, 7] (one fun a b _ => .each_lane (.binary (.min .strict) byte a b))
-- case saturating_lanes
#guard
  Gives .u8 [7, 255, 8, 15]
    (one fun a b _ => .each_lane (.binary (.add .saturating) byte a b))
-- case narrowing
#guard
  Gives .i8 [1, 127, 3, 7]
    (one fun a _ _ => .each_lane (.saturating_cast byte (.int .i8) a))
-- case keeping_lanes_by_bits
#guard
  Gives .u8 [0, 200, 3, 0]
    (one fun a _ _ => .select (.set_bits (.constant byte 6)) a (.constant byte 0))
-- case the_first_lanes
#guard Gives .u8 [1, 200, 3, 8] (one fun a b _ => .select (.first_lanes (word 3)) a b)
-- case selecting_by_top_bits
#guard Gives .u8 [6, 200, 5, 8] (one fun a b _ => .select (.top_bits a) a b)
-- case collecting_them
#guard Ends («example» long (one fun a _ _ => .to_bitmask a)) [] (.returned (number 2))
-- case a_comparison_as_integers
#guard Gives .u8 [255, 0, 255, 255] (one fun a b _ => .all_ones_if (.binary .lt byte a b))
-- case getting_a_lane
#guard
  Ends («example» byte (one fun a _ _ => .get_lane a (word 1))) []
    (.returned (.int .u8 (.pos 200)))
-- case setting_one
#guard Gives .u8 [1, 200, 9, 7] (one fun a _ _ => .set_lane a (word 2) (.constant byte 9))
-- case past_the_end_faults
#guard Faults 4 (one fun a _ _ => .set_lane a (word 4) (.constant byte 9))
-- case a_fixed_shuffle
#guard Gives .u8 [8, 200] (one fun a b _ => .shuffle a b [7, 1])

def looking_up (block : Option Nat) : Example :=
  fun a _ _ result rest =>
    result ≔ bytes [1, 3, 0, 4]
    ⨾ .vector result (.swizzle block (.copy a) (.copy result))
    ⨾ rest

-- case a_swizzle_gives_0_past_the_end
#guard Gives .u8 [200, 7, 1, 0] (looking_up none)
-- case or_past_its_block
#guard Gives .u8 [200, 0, 3, 0] (looking_up (some 2))
-- case a_block_divides_the_count
#guard Faults 4 (looking_up (some 3)) && Faults 4 (looking_up (some 0))

-- Scatter four bytes to these offsets, then gather with 9 in inactive lanes.
def scattering (offsets : List Nat) (bits : Nat) : Program :=
  program x86_64 []
    [fn [] (.simd byte 4)
      [.raw_pointer, .usize, .simd .usize 4, .simd .raw_pointer 4, .simd byte 4, .unit]
      fun page base addresses pointers values nothing =>
        page ≔ .intrinsic .map_pages [word 8]
        ⨾ base ≔ .intrinsic .addr [.copy page]
        ⨾ addresses ≔ .construct (.simd .usize 4) 0 (offsets.map word)
        ⨾ .vector addresses
            (.each_lane (.binary (.add .strict) .usize (.copy addresses) (.copy base)))
        ⨾ .vector pointers
            (.each_lane (.intrinsic .with_addr [.copy page, .copy addresses]))
        ⨾ values ≔ bytes [1, 2, 3, 4]
        ⨾ .vector nothing
            (.scatter (.set_bits (.constant long bits)) (.copy pointers) (.copy values))
        ⨾ .vector values
            (.gather (.set_bits (.constant long bits)) (.copy pointers)
              (.constant byte 9))
        ⨾ .return (.copy values)
        ⨾ .skip]

-- case the_last_lane_wins
#guard
  Ends (scattering [5, 0, 5, 100] 7) []
    (.returned
      (.aggregate (.simd_of (.scalar byte) 4) 0
        (to_values ([3, 2, 3, 9].map fun n => .int .u8 (.pos n)))))
-- case an_active_stray_pointer_faults
#guard Ends (scattering [5, 0, 5, 100] 15) [] .faulted

def picking (indices : List Nat) : Example :=
  fun a b _ result rest =>
    result ≔ bytes indices
    ⨾ .vector result (.shuffle_by (.copy a) (.copy b) (.copy result))
    ⨾ rest

-- case interleaving
#guard Gives .u8 [1, 6, 200, 100, 3, 5, 7, 8] (picking [0, 4, 1, 5, 2, 6, 3, 7])
-- case too_large_an_index_faults
#guard Faults 2 (picking [7, 8])
-- case summing
#guard
  Ends («example» byte (one fun a _ _ => .fold (.add .strict) (.constant byte 0) a)) []
    (.returned (.int .u8 (.pos 211)))
-- case reinterpreting
#guard Gives .u16 [0xc801, 0x0703] (one fun a _ _ => .reinterpret a)
-- case only_at_the_same_size
#guard Faults 2 (one fun a _ _ => .reinterpret a)
-- case a_vector_has_a_lane
#guard
  Ends («example» (.simd byte 0) (one fun _ _ _ => .lane_indices)) []
    (.aborted .type_overflow)
-- case other_rvalues_have_no_lanes
#guard
  Ends («example» (.simd .usize 2) (one fun _ _ _ => .each_lane (.size_of byte))) []
    .faulted
-- case lane_0_is_the_lowest_bit
#guard
  Ends («example» long (one fun _ _ mask => .to_bitmask mask)) [] (.returned (number 13))
-- case a_bitmask_has_at_most_64_lanes
#guard
  Ends
    («example» (.simd .bool 128)
      (one fun _ _ _ => .to_bools (.set_bits (.constant long 0))))
    [] .faulted
-- case extra_bits_are_ignored
#guard
  Gives .u8 [6, 200, 5, 8]
    fun a b mask result rest =>
      .vector mask (.to_bools (.set_bits (.constant long 0xf2)))
      ⨾ .vector result (.select (.true_lanes (.copy mask)) (.copy a) (.copy b))
      ⨾ rest
-- case an_array_has_the_same_lanes
#guard
  Ends («example» (.array byte 4) (one fun a _ _ => .to_array a)) []
    (.returned
      (.aggregate (.array_of (.scalar byte) 4) 0
        (to_values ([1, 200, 3, 7].map fun n => .int .u8 (.pos n)))))

-- Make a vector from the array [3, 4] and sum it.
def through_an_array (back : Operand → VectorOp) : Program :=
  program x86_64 []
    [fn [] byte [.simd byte 2, .array byte 2, byte]
      fun lanes plain sum =>
        plain ≔ .construct (.array byte 2) 0 [.constant byte 3, .constant byte 4]
        ⨾ .vector lanes (back (.copy plain))
        ⨾ .vector sum (.fold (.add .strict) (.constant byte 0) (.copy lanes))
        ⨾ .return (.copy sum)
        ⨾ .skip]

-- case an_array_converts
#guard Ends (through_an_array .from_array) [] (.returned (.int .u8 (.pos 7)))
-- case but_is_no_vector
#guard
  Ends (through_an_array fun it => .each_lane (.operand it)) [] .faulted
  && Ends (through_an_array .reinterpret) [] .faulted
-- case nor_is_a_vector_an_array
#guard
  Ends
    («example» (.array byte 4)
      fun a _ _ result rest =>
        result ≔ .operand (.copy a) ⨾ rest)
    [] .faulted

-- Move two pointers by 16 bytes, store the vector and read through lane 1.
-- case pointer_lanes_keep_provenance
#guard
  Ends
    (program x86_64 []
      [fn [] byte [.raw_pointer, .simd .raw_pointer 2, .simd .usize 2, byte]
        fun page pointers addresses n =>
          page ≔ .intrinsic .map_pages [word 17]
          ⨾ .vector pointers (.each_lane (.operand (.copy page)))
          ⨾ .vector addresses (.each_lane (.intrinsic .addr [.copy pointers]))
          ⨾ .vector addresses
              (.each_lane (.binary (.add .strict) .usize (.copy addresses) (word 16)))
          ⨾ .vector pointers
              (.each_lane (.intrinsic .with_addr [.copy pointers, .copy addresses]))
          ⨾ .store («at» page (.simd .raw_pointer 2)) (.copy pointers)
          ⨾ page ≔ .load (.element_of («at» page (.simd .raw_pointer 2)) (word 1))
          ⨾ n ≔ .load («at» page byte)
          ⨾ .return (.copy n)
          ⨾ .skip])
    [] (.returned (.int .u8 (.pos 0)))

def single : Ty := .float .binary32
def or_nan : Ty := .maybe_nan .binary32

-- Starts with x = [2^24, 1, 1, 0] and y = x, and ends by adding up x.
def on_floats (body : Local → Local → Local → Local → Body → Body) : Program :=
  program x86_64 []
    [fn [] single [.simd single 4, .simd or_nan 4, .simd single 4, .simd .bool 4, single]
      fun x y z mask sum =>
        x
          ≔ .construct (.simd single 4) 0
              ([0x4b800000, 0x3f800000, 0x3f800000, 0].map (.constant single))
        ⨾ .vector y (.each_lane (.cast single or_nan (.copy x)))
        ⨾ body x y z mask
            (.vector sum (.fold (.add .strict) (.constant single 0x80000000) (.copy x))
              ⨾ .return (.copy sum)
              ⨾ .skip)]

-- Each 1 is rounded away. From the other end the sum would be 2^24 + 2.
-- case a_float_sum_is_in_order
#guard
  Ends (on_floats fun _ _ _ _ rest => rest) [] (.returned (.float .binary32 0x4b800000))
-- case the_sum_of_one_nan_faults
#guard
  Ends
    (program x86_64 []
      [fn [] single [.simd single 1, single]
        fun x sum =>
          x ≔ .construct (.simd single 1) 0 [.constant single 0x7f800001]
          ⨾ .vector sum (.fold (.add .strict) (.constant single 0x80000000) (.copy x))
          ⨾ .return (.copy sum)
          ⨾ .skip])
    [] .faulted
-- case a_nan_in_one_lane_faults
#guard
  Ends
    (on_floats
      fun x _ _ _ rest =>
        .vector x (.each_lane (.binary (.div .strict) single (.copy x) (.copy x))) ⨾ rest)
    [] .faulted
-- case with_any_nan_it_reaches_the_sum
#guard
  Ends
    (on_floats
      fun x _ _ _ _ =>
        .vector x (.each_lane (.binary (.div .any_nan) single (.copy x) (.copy x)))
        ⨾ .vector 4 (.fold (.add .any_nan) (.constant single 0) (.copy x))
        ⨾ .return (.copy 4)
        ⨾ .skip)
    [] (.returned (.float .binary32 0x7fc00000))
-- case any_nan_max_gives_a_float
#guard
  Ends
    (on_floats
      fun x _ _ _ _ =>
        .vector 4 (.fold (.max .any_nan) (.constant single 0x7fc00000) (.copy x))
        ⨾ .return (.copy 4)
        ⨾ .skip)
    [] (.returned (.float .binary32 0x4b800000))

-- y / y is [1, 1, 1, NaN]. Select replaces the NaN by 0.
-- case a_maybe_nan_lane_can_be_discarded
#guard
  Ends
    (on_floats
      fun x y z mask rest =>
        .vector y (.each_lane (.binary (.div .strict) or_nan (.copy y) (.copy y)))
        ⨾ .vector mask (.each_lane (.binary .eq or_nan (.copy y) (.copy y)))
        ⨾ .vector z (.each_lane (.choose_bits .binary32 (.copy y)))
        ⨾ .vector x (.select (.true_lanes (.copy mask)) (.copy z) (.copy x))
        ⨾ rest)
    [] (.returned (.float .binary32 0x40400000))

-- Store 5, 6, 7 and so on in the first stored lanes. Load the first loaded
-- lanes, with 1 in the others, and add them all up.
def fill_and_sum : Language.Function :=
  let terms :=
    over 2
      [
        .type_term .bool,
        .type_term .usize,
        .simd_term 0 1,
        .simd_term 2 1,
        .simd_term 3 1
      ]
  generic_fn terms [.raw_pointer, .usize, .usize] (.generic 0)
    [.generic 4, .generic 5, .generic 6, .generic 0, .unit]
    fun p stored loaded values mask indices sum nothing =>
      .vector indices .lane_indices
      ⨾ .vector mask (.each_lane (.binary .lt .usize (.copy indices) (.copy stored)))
      ⨾ .vector values .lane_indices
      ⨾ .vector values
          (.each_lane
            (.binary (.add .strict) (.generic 0) (.copy values)
              (.constant (.generic 0) 5)))
      ⨾ .vector nothing
          (.masked_store (.true_lanes (.copy mask)) (.copy p) (.copy values))
      ⨾ .vector mask (.each_lane (.binary .lt .usize (.copy indices) (.copy loaded)))
      ⨾ .vector values (.each_lane (.operand (.constant (.generic 0) 1)))
      ⨾ .vector values (.masked_load (.true_lanes (.copy mask)) (.copy p) (.copy values))
      ⨾ .vector sum (.fold (.add .strict) (.constant (.generic 0) 0) (.copy values))
      ⨾ .return (.copy sum)
      ⨾ .skip

-- A block with room for only three lanes.
def on_three (target : Target) (ty : IntTy) (count stored loaded : Nat) : Program :=
  program target []
    [
      generic_fn (over 0 [.type_term (.int ty), .const_term count]) [] (.int ty)
        [.raw_pointer, .int ty]
        fun p sum =>
          p ≔ .intrinsic .map_pages [word (3 * width ty / 8)]
          ⨾ .call sum (.function 1 [.known 0, .known 1])
              [.copy p, word stored, word loaded]
          ⨾ .return (.copy sum)
          ⨾ .skip,
      fill_and_sum
    ]

-- case at_128_bits
#guard
  [x86_64, narrow, reversed].all
    fun target =>
      Ends (on_three target .u32 4 3 3) [] (.returned (.int .u32 (.pos 19)))
-- case at_512_bits
#guard Ends (on_three x86_64 .u8 64 3 3) [] (.returned (.int .u8 (.pos 79)))
-- case at_2048_bits
#guard Ends (on_three x86_64 .u64 32 3 3) [] (.returned (number 47))
-- case an_active_lane_past_the_end_faults
#guard
  Ends (on_three x86_64 .u32 4 4 3) [] .faulted
  && Ends (on_three x86_64 .u32 4 3 4) [] .faulted

-- Main writes the second of four bytes while a child stores under a mask.
def beside_a_writer (bits : Nat) : Program :=
  program x86_64 []
    [
      fn [] .unit [.raw_pointer, .non_null, .bool]
        fun page entry started =>
          page ≔ .intrinsic .map_pages [word 4]
          ⨾ entry ≔ .function_pointer (.function 1 [])
          ⨾ started ≔ .intrinsic .spawn [.copy entry, .copy page, .constant (.int .u64) 0]
          ⨾ .store (.element_of («at» page (.array byte 4)) (word 1)) (.constant byte 1)
          ⨾ .return (.constant .unit 0)
          ⨾ .skip,
      fn [.raw_pointer] .unit [.simd .bool 4, .simd byte 4, .unit]
        fun page mask values nothing =>
          .vector mask (.to_bools (.set_bits (.constant long bits)))
          ⨾ .vector values .lane_indices
          ⨾ .vector nothing
              (.masked_store (.true_lanes (.copy mask)) (.copy page) (.copy values))
          ⨾ .return (.copy nothing)
          ⨾ .skip
    ]

-- case an_inactive_lane_does_not_race
#guard ending (beside_a_writer 13) [] [(0, 0), (1, 0)] == some (.returned .unit, [])
-- case an_active_one_does
#guard ending (beside_a_writer 15) [] [(0, 0), (1, 0)] == some (.faulted, [])

end Tests.Machine.Vectors
