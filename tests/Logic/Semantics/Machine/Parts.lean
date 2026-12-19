-- Ported from rattle/logic/semantics/machine/tests/src/Parts.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Language.Layouts
import Logic.Semantics.Machine.Build
import Logic.Semantics.Machine.Deadlock
import Logic.Semantics.Machine.SystemCalls

namespace Tests.Machine.Parts
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program as_c_callee)
open Tests.Language.Layouts (structType)
open Tests.Machine.Deadlock (deadlocks)
open Tests.Machine.SystemCalls (asking)

-- Ring<T, const N> contains a start byte and an array of N items.
def ring : TypeDefinition :=
  ⟨over 2 [.array_term 0 1], [[.int .u8, .generic 2]], default_repr, false⟩

def measure : Language.Function :=
  generic_fn (over 2 [.named_term 0 [0, 1]]) [] .usize [.usize, .usize]
    fun size count =>
      size ≔ .size_of (.generic 2)
      ⨾ count ≔ .const_value 1
      ⨾ size ≔ .binary (.mul .strict) .usize (.copy size) (.copy count)
      ⨾ .return (.copy size)
      ⨾ .skip

-- case const_argument
#guard
  Ends
    (program x86_64 [ring]
      [
        generic_fn (over 0 [.type_term (.int .u16), .const_term 3]) [] .usize [.usize]
          fun n =>
            .call n (.function 1 [.known 0, .known 1]) [] ⨾ .return (.copy n) ⨾ .skip,
        measure
      ])
    [] (.returned (number 24))

-- case generic_associated_type
#guard
  let plain :=
    program x86_64 [ring]
      [generic_fn
        (over 0
          [
            .impl_term 0 [],
            .type_term (.int .u16),
            .part_term 0 0,
            .apply_term 2 [1],
            .part_term 3 0
          ])
        [] .usize [.usize]
        fun n =>
          n ≔ .size_of (.generic 4) ⨾ .return (.copy n) ⨾ .skip]
  let impls : List Impl :=
    [
      ⟨0, over 0 [.impl_term 1 []], [0], [], []⟩,
      ⟨1, over 1 [.const_term 3, .named_term 0 [0, 1]], [2], [], []⟩
    ]
  Ends {plain with declarations := {plain.declarations with impls := fun i => impls[i]?}}
    [] (.returned (number 8))

-- case storage_with_no_layout_aborts
#guard
  Ends
    (program x86_64 [structType [.named 0]]
      [fn [] .unit [.non_null] fun place => .with_storage place (.named 0) .skip ⨾ .skip])
    [] (.aborted .type_overflow)

def compare_ids (trait count : Nat) : Program :=
  let plain :=
    program x86_64 [ring]
      [generic_fn
        (over 0
          [
            .type_term (.int .u8),
            .const_term 1,
            .const_term count,
            .impl_term 0 [0, 1],
            .impl_term 0 [0, 2]
          ])
        [] .bool [.non_null, .bool]
        fun id same =>
          id ≔ .table_pointer 3
          ⨾ same ≔ .is_same (.from_table (.copy id)) (.known 4)
          ⨾ .return (.copy same)
          ⨾ .skip]
  {
    plain with
      declarations :=
        {plain.declarations with impls := fun _ => some ⟨trait, over 2 [], [], [], []⟩}
  }

-- case same_type_id
#guard Ends (compare_ids 0 1) [] (.returned (.bool true))
-- case other_type_id
#guard Ends (compare_ids 0 2) [] (.returned (.bool false))
-- case only_any_compares
#guard Ends (compare_ids 1 1) [] .faulted

-- The Lean runner accepts the foreign computation tree directly.
def call_twice : List Value → Computation
  | [pointer, first] =>
      match as_c_callee pointer with
      | some callee =>
          Trees.node
            (.op (.inr (.call callee [first] (.scalar long)))
              fun second =>
                Trees.node (.op (.inr (.call callee [second] (.scalar long))) Trees.pure))
      | none => Trees.node .fault
  | _ => Trees.node .fault

def calls_out (pointer : Rvalue) : Program :=
  {
    program x86_64 []
        [
          fn [] long [.non_null, long]
            fun f n =>
              f ≔ pointer
              ⨾ .call n (.function 2 []) [.copy f, .constant long 3]
              ⨾ .return (.copy n)
              ⨾ .skip,
          fn [long] long []
            fun n =>
              n ≔ .binary (.mul .strict) long (.copy n) (.copy n)
              ⨾ .return (.copy n)
              ⨾ .skip
        ] with
      foreign := fun _ arguments _ => call_twice arguments
  }

-- case foreign_code_calls_back
#guard Ends (calls_out (.c_function_pointer 1)) [] (.returned (number 81))
-- case foreign_code_cannot_call_a_rattle_pointer
#guard Ends (calls_out (.function_pointer (.function 1 []))) [] .faulted

-- Main sets its copy to 7. The child adds 5 to its own and exits with the result.
def counters : Program :=
  let plain :=
    program x86_64 []
      [
        fn [] (.int .u8) [.non_null, .non_null, .bool, .int .u8]
          fun own entry started n =>
            own ≔ .thread_local_pointer 0
            ⨾ .store («at» own (.int .u8)) (.constant (.int .u8) 7)
            ⨾ entry ≔ .function_pointer (.function 1 [])
            ⨾ started
              ≔ .intrinsic .spawn [.copy entry, .copy own, .constant (.int .u64) 0]
            ⨾ own ≔ .thread_local_pointer 0
            ⨾ n ≔ .load («at» own (.int .u8))
            ⨾ .return (.copy n)
            ⨾ .skip,
        fn [.non_null] .unit [.int .u8]
          fun own n =>
            own ≔ .thread_local_pointer 0
            ⨾ n ≔ .load («at» own (.int .u8))
            ⨾ n ≔ .binary (.add .strict) (.int .u8) (.copy n) (.constant (.int .u8) 5)
            ⨾ .store («at» own (.int .u8)) (.copy n)
            ⨾ n ≔ .intrinsic (.system_call "exit_group") [.copy n]
            ⨾ .skip
      ]
  {
    plain with
      declarations :=
        {
          plain.declarations with
            thread_locals := fun _ => some ⟨[.type_term (.int .u8)], .generic 0⟩
        }
  }

-- case each_thread_has_a_copy
#guard scheduled [(0, 0)] counters (.returned (.int .u8 (.pos 7))) []
-- case a_copy_starts_zeroed
#guard
  scheduled [(0, 0), (1, 0)] counters .stopped [.requested 1 (asking "exit_group" [5] [])]

def signal (wakes : Bool) : Program :=
  program x86_64 []
    [
      fn [] .bool [.raw_pointer, .non_null, .bool, .unit]
        fun flag entry started nothing =>
          flag ≔ .intrinsic .map_pages [word 4]
          ⨾ entry ≔ .function_pointer (.function 1 [])
          ⨾ started ≔ .intrinsic .spawn [.copy entry, .copy flag, .constant (.int .u64) 0]
          ⨾ .cond (.copy started)
              (nothing ≔ .intrinsic .wait [.copy flag, .constant (.int .u32) 0] ⨾ .skip)
              .skip
          ⨾ .return (.copy started)
          ⨾ .skip,
      fn [.raw_pointer] .unit [.unit]
        fun flag nothing =>
          nothing
            ≔ .intrinsic (.atomic_store .acquire_release (.int .u32))
                [.copy flag, .constant (.int .u32) 1]
          ⨾ .cond (.constant .bool (cond wakes 1 0))
              (nothing ≔ .intrinsic .wake [.copy flag, .constant (.int .u32) 1] ⨾ .skip)
              .skip
          ⨾ .return (.copy nothing)
          ⨾ .skip
    ]

-- case a_wait_may_miss_a_store
#guard
  scheduled [(0, 0), (1, 0), (1, 0), (0, 1)] (signal false) (.returned (.bool true)) []
-- case but_not_after_a_wake
#guard Build.ending (signal true) [] [(0, 0), (1, 0), (1, 0), (0, 1)] == none
-- case no_wake_deadlocks
#guard deadlocks (signal false) (first_call (signal false) []) [(0, 50), (1, 50)]
-- case a_wake_unblocks
#guard deadlocks (signal true) (first_call (signal true) []) [(0, 50), (1, 50)] == false

def waits_alone (timeout : List Operand) : Program :=
  program x86_64 []
    [fn [] .unit [.raw_pointer, .unit]
      fun flag nothing =>
        flag ≔ .intrinsic .map_pages [word 4]
        ⨾ nothing ≔ .intrinsic .wait (.copy flag :: .constant (.int .u32) 0 :: timeout)
        ⨾ .return (.constant .unit 0)
        ⨾ .skip]

def is_stuck (whole : Program) : Bool :=
  deadlocks whole (first_call whole []) [(0, 50)]

-- case a_timeout_needs_no_waker
#guard
  is_stuck (waits_alone []) == true
  && is_stuck (waits_alone [.constant long 1000]) == false

def left_of_three (count index : Nat) : List Nat :=
  let sleeper := fun id => Sleeper.mk id 64 false
  (left_asleep count (fun _ => index) ([1, 2, 3].map sleeper)).map fun it => it.thread

-- case a_wake_takes_its_count
#guard
  left_of_three 1 1 == [1, 3]
  && left_of_three 2 9 == [1]
  && left_of_three 0xffffffff 0 == []

end Tests.Machine.Parts
