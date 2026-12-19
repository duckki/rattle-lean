-- Executable clauses of rattle/logic/semantics/machine/tests/src/Deadlock.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Machine.Deadlock
open Rattle Rattle.Denotation Rattle.Machine

def is_idle (world : World) (id : Nat) (thread : Thread) : Bool :=
  cond (is_asleep world id) (is_blocked world id) (has_ended id thread)

def every_thread : (Nat → Thread → Bool) → List Thread → Bool
  | _, [] => true
  | test, first :: rest =>
      test 0 first && every_thread (fun id => test (id + 1)) rest

-- Each turn supplies a thread and a step budget. A sleeping thread stays
-- asleep here so that the test can detect a missing wake.
abbrev Turns := List (Nat × Nat)

def one_turn (whole : Program) (me : Nat) : Nat → State → State
  | count + 1, .running threads world =>
      let current := State.running threads world
      match threads[me]? with
      | none => current
      | some thread =>
          if is_asleep world me then
            current
          else
            match advance whole threads world me 0 thread with
            | some next => one_turn whole me count next
            | none => current
  | _, state => state

def take_turns (whole : Program) : Turns → State → State
  | [], state => state
  | turn :: rest, state => take_turns whole rest (one_turn whole turn.1 turn.2 state)

def all_idle : State → Bool
  | .running threads world => every_thread (is_idle world) threads
  | _ => false

def deadlocks (whole : Program) (invocation : Invocation) (turns : Turns) : Bool :=
  match start invocation (initial_memory whole (placement whole)) with
  | some state => all_idle (take_turns whole turns state)
  | none => false

end Tests.Machine.Deadlock
