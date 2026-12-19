-- Ported from rattle/logic/semantics/machine/tests/src/Build.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Linux

namespace Tests.Machine.Build
open Rattle Rattle.Language Rattle.Machine Rattle.Denotation

scoped infix:30 " ≔ " => Statement.assign

def copy_of (i : Local) : Rvalue := .operand (.copy i)
def «at» (pointer : Local) : Ty → Place := .deref (.copy pointer)
def word : Nat → Operand := .constant .usize
def long : Ty := .int .u64
def number (n : Nat) : Value := .int .u64 (.pos n)

-- Each local is named by its position after the parameters.
def Named : List Ty → Type
  | [] => Body
  | _ :: rest => Local → Named rest

def numbered : (types : List Ty) → Local → Named types → Body
  | [], _, body => body
  | _ :: rest, i, body => numbered rest (i + 1) (body i)

def over (parameter_count : Nat) (terms : List Term) : Generics :=
  ⟨parameter_count, terms⟩

def generic_fn (generics : Generics) (parameters : List Ty) (result : Ty)
    (variables : List Ty) (body : Named (parameters ++ variables))
    : Language.Function :=
  ⟨generics, parameters, result, variables, numbered (parameters ++ variables) 0 body⟩

def fn := generic_fn (over 0 [])

def program (target : Target) (types : List TypeDefinition)
    (functions : List Language.Function)
    : Program :=
  {
    declarations := ⟨target, ⟨128⟩, fun i => types[i]?, fun _ => none, 0, fun _ => none⟩
    functions := fun i => functions[i]?
    statics := []
    system_calls := Tests.Machine.Linux.linux
    foreign := no_foreign_code
  }

def first_call (whole : Program) (arguments : List Value) : Invocation :=
  let result :=
    (whole.functions 0).bind
      fun main =>
        concrete_type whole.declarations.target [] main.result
  .call ⟨0, []⟩ arguments (result.getD (.scalar .unit))

-- Check the execution that witnesses Ends or Scheduled, including its entire trace.
def ending (whole : Program) (arguments : List Value) (schedule : Schedule := [])
    : Option Ending := do
  let state ← start (first_call whole arguments) (initial_memory whole (placement whole))
  run whole 2000 schedule state

def Ends (whole : Program) (arguments : List Value) (outcome : Outcome) : Bool :=
  ending whole arguments == some (outcome, [])

def scheduled (schedule : Schedule) (whole : Program) (outcome : Outcome)
    (trace : List Event)
    : Bool :=
  ending whole [] schedule == some (outcome, trace)

end Tests.Machine.Build
