-- Ported from rattle/logic/semantics/machine/tests/src/Conventions.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Machine.SystemCalls
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Conventions
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program Builtin Room)
open Tests.Machine.SystemCalls (asking whole_call)
open Tests.Language.Layouts (structType)

def through : (pointer : Rvalue) → (target : Operand → FunctionRef) → Program :=
  fun pointer target =>
    program x86_64 []
      [
        fn [] long [.non_null, long]
          fun f n =>
            f ≔ pointer ⨾ .call n (target (.copy f)) [] ⨾ .return (.copy n) ⨾ .skip,
        fn [] long [] (.return (.constant long 7) ⨾ .skip)
      ]

-- case calling_a_c_pointer
#guard Ends (through (.c_function_pointer 1) .indirect_c) [] (.returned (number 7))
-- case a_c_pointer_is_not_rattles
#guard Ends (through (.c_function_pointer 1) .indirect) [] .faulted
-- case a_rattle_pointer_is_not_cs
#guard Ends (through (.function_pointer (.function 1 [])) .indirect_c) [] .faulted

def converting : (pointer : Rvalue) → (target : Operand → FunctionRef) → Program :=
  fun pointer target =>
    program x86_64 []
      [
        fn [] long [.non_null, long]
          fun f n =>
            f ≔ pointer
            ⨾ f ≔ .function_pointer (target (.copy f))
            ⨾ .call n (.indirect (.copy f)) []
            ⨾ .return (.copy n)
            ⨾ .skip,
        fn [] long [] (.return (.constant long 7) ⨾ .skip)
      ]

-- case a_rattle_pointer_is_copied
#guard
  Ends (converting (.function_pointer (.function 1 [])) .indirect) []
    (.returned (number 7))
-- case a_c_pointer_is_not_converted
#guard Ends (converting (.c_function_pointer 1) .indirect_c) [] .faulted

-- Prints "a", and then runs `rest`. Type 0 has no layout.
def prints_first : (unused : Ty) → (rest : Body) → Program :=
  fun unused rest =>
    program x86_64 [structType [.named 0]]
      [fn [] .unit [.non_null, .isize, unused]
        fun buffer count _ =>
          .with_storage buffer (.int .u8)
            (.store («at» buffer (.int .u8)) (.constant (.int .u8) 97)
              ⨾ count
                ≔ .intrinsic (.system_call "write")
                    [.constant (.int .u32) 1, .copy buffer, word 1]
              ⨾ .skip)
          ⨾ rest]

-- case a_local_overflows_at_entry
#guard Ends (prints_first (.named 0) .skip) [] (.aborted .type_overflow)

-- Calls `fn f(_: u8)`, which has these terms and a local with no layout.
def cannot_start : List Term → (argument result : Ty) → Program :=
  fun terms argument result =>
    program x86_64 [structType [.named 0]]
      [
        fn [] .unit [result]
          fun answer =>
            .call answer (.function 1 []) [.constant argument 0]
            ⨾ .return (.constant .unit 0)
            ⨾ .skip,
        generic_fn (over 0 terms) [.int .u8] .unit [.named 0]
          fun _ _ => .return (.constant .unit 0) ⨾ .skip
      ]

-- case a_well_typed_call_aborts
#guard Ends (cannot_start [] (.int .u8) .unit) [] (.aborted .type_overflow)
-- case a_wrong_argument_faults_first
#guard Ends (cannot_start [] long .unit) [] .faulted
-- case so_does_a_wrong_result
#guard Ends (cannot_start [] (.int .u8) long) [] .faulted
-- case but_not_before_a_term_with_no_value
#guard
  Ends (cannot_start [.const_term 0x10000000000000000] long .unit) []
    (.aborted .type_overflow)

def overflows_later : Program :=
  prints_first .unit (.with_storage 0 (.named 0) .skip ⨾ .skip)

-- case storage_overflows_at_first_use
#guard
  scheduled [] overflows_later (.aborted .type_overflow)
    (whole_call (asking "write" [1, 1] [[97]]) [] 1)

def before (operation : Builtin) : Thread :=
  .at_node (.op (.inl operation) fun _ => Trees.pure .unit) []

-- case only_named_operations_run_out
#guard
  [
    before (.reserve .for_frame),
    before (.reserve .for_tables),
    before (.on_world .fence)
  ].map
    runs_out
  == [some .stack_overflow, some .table_overflow, none]

-- Observe the reservation prefix directly in the function's computation tree.
def reserved : Nat → Computation → List Room
  | 0, _ => []
  | count + 1, t =>
      match Trees.root t with
      | .op (.inl (.reserve room)) next => room :: reserved count (next ())
      | _ => []

def reserved_by (terms : List Term) (ty : Ty) : List Room :=
  let whole :=
    program x86_64 []
      [generic_fn (over 0 terms) [] .usize [.usize]
        fun size =>
          size ≔ .size_of ty ⨾ .return (.copy size) ⨾ .skip]
  reserved 9 (Denotation.enter whole (first_call whole []))

-- case plain_code_reserves_only_its_frame
#guard reserved_by [] .usize matches [.for_frame]
-- case generic_code_builds_tables_as_it_starts
#guard reserved_by [.type_term .usize] (.generic 0) matches [.for_frame, .for_tables]

end Tests.Machine.Conventions
