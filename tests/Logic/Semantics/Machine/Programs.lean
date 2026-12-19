-- Ported from rattle/logic/semantics/machine/tests/src/{Programs,Build}.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Linux

namespace Tests.Machine.Programs
open Rattle Rattle.Language Rattle.Machine

def fn (params : List Ty) (result : Ty) (vars : List Ty) (body : Body)
    : Language.Function :=
  ⟨⟨0, []⟩, params, result, vars, body⟩

def exampleMIR (functions : List Language.Function) : MIR :=
  ⟨
    none,
    ⟨128⟩,
    some 0,
    functions.zipIdx.map fun (f, i) => ⟨i, s!"example::{i}", f⟩,
    [],
    []
  ⟩

def long : Ty := .int .u64
def number (n : Nat) : Value := .int .u64 (.pos n)

def factorial (ownId : Nat) : Language.Function :=
  fn [long] long [long]
    (.switch (.copy 0)
        (.arm [0, 1] (.return (.constant long 1) ⨾ .skip) (.otherwise .skip))
      ⨾ .assign 1 (.binary (.sub .strict) long (.copy 0) (.constant long 1))
      ⨾ .call 1 (.function ownId []) [.copy 1]
      ⨾ .assign 1 (.binary (.mul .strict) long (.copy 0) (.copy 1))
      ⨾ .return (.copy 1)
      ⨾ .skip)

def gcd : Language.Function :=
  fn [long, long] long [.bool, long]
    (.block
        (.loop
            (.assign 2 (.binary .ne long (.copy 1) (.constant long 0))
              ⨾ .cond (.copy 2) .skip (.exit 1 ⨾ .skip)
              ⨾ .assign 3 (.binary (.rem .strict) long (.copy 0) (.copy 1))
              ⨾ .assign 0 (.operand (.copy 1))
              ⨾ .assign 1 (.operand (.copy 3))
              ⨾ .skip)
          ⨾ .skip)
      ⨾ .return (.copy 0)
      ⨾ .skip)

def call_moved : Language.Function :=
  fn [.usize] long [.non_null, .usize, long]
    (.assign 1 (.function_pointer (.function 1 []))
      ⨾ .assign 2 (.intrinsic .addr [.copy 1])
      ⨾ .assign 2 (.binary (.add .strict) .usize (.copy 2) (.copy 0))
      ⨾ .assign 1 (.intrinsic .with_addr [.copy 1, .copy 2])
      ⨾ .call 3 (.indirect (.copy 1)) [.constant long 3]
      ⨾ .return (.copy 3)
      ⨾ .skip)

def testProgram (functions : List Language.Function) : Denotation.Program :=
  let p := (exampleMIR functions).program
  {
    p with
      declarations := { p.declarations with any_trait := 0 },
      system_calls := Tests.Machine.Linux.linux
  }

-- Invoke the machine directly so that an absent function reaches the semantics.
def endingOf (functions : List Language.Function) (args : List Value)
    (schedule : Schedule := [])
    : Option Ending := do
  let p := testProgram functions
  let result := (p.functions 0).bind fun f => concrete_type x86_64 [] f.result
  let call := Denotation.Invocation.call ⟨0, []⟩ args (result.getD (.scalar .unit))
  run p 2000 schedule (← start call (initial_memory p (placement p)))

-- case recursion
#guard endingOf [factorial 0] [number 5] == some (.returned (number 120), [])
-- case looping
#guard endingOf [gcd] [number 1071, number 462] == some (.returned (number 21), [])
-- case indirect_call
#guard endingOf [call_moved, factorial 1] [number 0] == some (.returned (number 6), [])
-- case moved_function_pointer_faults
#guard endingOf [call_moved, factorial 1] [number 1] == some (.faulted, [])
-- case wrong_signature_faults
#guard
  endingOf [call_moved, fn [.bool] long [] (.abort .user_abort ⨾ .skip)] [number 0]
  == some (.faulted, [])
-- case wrong_result_type_faults
#guard
  endingOf [call_moved, fn [long] .unit [] (.abort .user_abort ⨾ .skip)] [number 0]
  == some (.faulted, [])
-- case overflow_faults
#guard endingOf [factorial 0] [number 21] == some (.faulted, [])
-- case missing_function_faults
#guard endingOf [] [] == some (.faulted, [])
-- case unassigned_local_faults
#guard endingOf [fn [] long [long] (.return (.copy 0) ⨾ .skip)] [] == some (.faulted, [])
end Tests.Machine.Programs
