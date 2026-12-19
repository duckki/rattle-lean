-- Ported from rattle/logic/semantics/machine/tests/src/Bare.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Machine.SystemCalls

namespace Tests.Machine.Bare
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Machine.SystemCalls (asking whole_call)

def bare : Target :=
  {
    x86_64 with
      has_system_calls := false,
      has_mapping := false,
      has_threads := false,
      has_thread_locals := false
  }

abbrev Use := (cell p n u : Local) → Statement

-- Adds 1 to a counter on the stack, atomically, and runs one more statement.
def counting : Target → Use → Program :=
  fun target extra =>
    let plain :=
      program target []
        [fn [] long [.raw_pointer, .raw_pointer, .isize, .unit, long]
          fun cell p n u count =>
            .with_storage cell long
              (.store («at» cell long) (.constant long 41)
                ⨾ count
                  ≔ .intrinsic (.fetch (.add .wrapping) .acquire_release long)
                      [.copy cell, .constant long 1]
                ⨾ count ≔ .load («at» cell long)
                ⨾ extra cell p n u
                ⨾ .skip)
            ⨾ .return (.copy count)
            ⨾ .skip];
    {
      plain with
        declarations :=
          { plain.declarations with thread_locals := fun _ => some ⟨[], long⟩ }
    }

-- case the_stack_and_atomics_work
#guard
  Ends (counting bare fun _ _ _ u => u ≔ .intrinsic .fence []) [] (.returned (number 42))

-- Each of these faults there, and runs on x86-64.
def a_system_call : Use :=
  fun _ _ n _ => n ≔ .intrinsic (.system_call "close") [word 3]

-- case a_system_call_faults
#guard
  Ends (counting bare a_system_call) [] .faulted
  && scheduled [] (counting x86_64 a_system_call) (.returned (number 42))
      (whole_call (asking "close" [3] []) [] 0)

def mapping : Use :=
  fun _ p _ _ => p ≔ .intrinsic .map_pages [word 8]

-- case mapping_faults
#guard
  Ends (counting bare mapping) [] .faulted
  && Ends (counting x86_64 mapping) [] (.returned (number 42))

def a_wake : Use :=
  fun cell _ _ u => u ≔ .intrinsic .wake [.copy cell]

-- case a_wake_faults
#guard
  Ends (counting bare a_wake) [] .faulted
  && Ends (counting x86_64 a_wake) [] (.returned (number 42))

def a_thread_local : Use :=
  fun _ p _ _ => p ≔ .thread_local_pointer 0

-- case a_thread_local_faults
#guard
  Ends (counting bare a_thread_local) [] .faulted
  && Ends (counting x86_64 a_thread_local) [] (.returned (number 42))

end Tests.Machine.Bare
