-- Ported from rattle/logic/semantics/machine/tests/src/Coroutines.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Programs
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Coroutines
open Rattle Rattle.Language Rattle.Denotation Tests.Machine.Programs

def sums := Tests.Language.Layouts.enumType [[.int .u32, long, .raw_pointer]]

def resume (saves : Bool) : Language.Function :=
  let field := fun i => Place.field_of (.deref (.copy 0) (.named 0)) 0 i
  let saved : List Saved := if saves then [⟨3,field 2⟩] else []
  let written :=
    fn [.non_null, long] long [.int .u32, .non_null, long]
      (.label 0
        ⨾ .assign 3 (.address_of (field 1))
        ⨾ .loop
            (.assign 4 (.load (.deref (.copy 3) long))
              ⨾ .assign 4 (.binary (.add .strict) long (.copy 4) (.copy 1))
              ⨾ .store (.deref (.copy 3) long) (.copy 4)
              ⨾ Denotation.yield (field 0) 1 saved (.copy 4) .skip)
        ⨾ .skip)
  resumed ⟨written, field 0, 2, 2⟩

def summing (saves moves : Bool) : MIR :=
  let first := if moves then 1 else 0
  let next :=
    fun place step => Statement.call 3 (.function 1 []) [.copy place, .constant long step]
  let outer :=
    fn [] long [.non_null,.non_null,.named 0,long]
      (.with_storage 0 (.named 0)
          (.with_storage 1 (.named 0)
              (.assign 2
                  (.construct (.named 0) 0
                    [.constant (.int .u32) 0, .constant long 0, .constant .raw_pointer 0])
                ⨾ .store (.deref (.copy first) (.named 0)) (.copy 2)
                ⨾ next first 3
                ⨾ .assign 2 (.load (.deref (.copy first) (.named 0)))
                ⨾ .store (.deref (.copy 0) (.named 0)) (.copy 2)
                ⨾ .skip)
            ⨾ next 0 4
            ⨾ next 0 5
            ⨾ .return (.copy 3)
            ⨾ .skip)
        ⨾ .skip)
  {
    exampleMIR [outer, resume saves] with
      declarations := [⟨0,"sums",.type_definition sums⟩]
  }

-- case resumes_inside_a_loop
#guard
  ((summing true false).interpret "@main").toOption == some (.returned (number 12), [])
-- case moving_it_faults
#guard ((summing true true).interpret "@main").toOption == some (.faulted, [])
-- case an_unsaved_local_faults
#guard ((summing false false).interpret "@main").toOption == some (.faulted, [])
end Tests.Machine.Coroutines
