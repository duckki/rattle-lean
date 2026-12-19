-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/machine/src/Fairness.antt

module

public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Denotation.Program
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Machine.History
public import Rattle.Logic.Semantics.Machine.Machine
public import Rattle.Logic.Semantics.Machine.Thread
public import Rattle.Logic.Semantics.Machine.World
public import Rattle.Logic.Semantics.Memory.Memory
public import Rattle.Logic.Semantics.Trees.Node

@[expose] public section
namespace Rattle.Machine

open Rattle.Denotation
open Rattle.Denotation.Request
open Rattle.Denotation.Builtin
open Rattle.Language
open State
open StepBy
open Step
open Thread
open Rattle.Memory
open Rattle.Trees
open Rattle.Trees.Node

-- Endless runs, which of them are fair, and termination.
structure Run (program : Program) : Type where
  state : (time : Nat) → State
  step : (time : Nat) → Step program (state time) (state (Nat.succ time))

-- The later writes that an atomic access or a wait passes over.
def passed_over : World → (request : Request) → RequestChoice request → List Message
  | world, (Request.atomic _ _ pointer size), age => latest_writes world pointer size age
  | world, (wait pointer _ _), age => latest_writes world pointer 4 age
  | _, _, _ => []

-- The thread that moves, as it was before.
def mover {program : Program} {before after : State}
    : Step program before after → Option (ThreadId × Thread)
  | Step.schedules _ _ id thread _ _ _ => some (id, thread)
  | _ => none

def missed_writes {program : Program} {before after : State}
    : Step program before after → List Message
  | (Step.schedules _ world _ _ _ _ (StepBy.performs request _ _ choice _ _ _)) =>
      passed_over world request choice
  | _ => []

def access_count : State → Nat
  | State.running _ world => List.length world.history.accesses
  | State.halted _ _ => 0

-- Which threads need never take their next step.
abbrev MayHang : Type := Thread → Bool

-- The usual choice: those that wait for a reply to certain system calls, such as a server's `read`.
def in_calls : ((name : String) → (arguments : List Nat) → Bool) → MayHang
  | test,
    (Thread.at_node (op (Sum.inl (Builtin.on_world (Request.await_reply call))) _) _) =>
      test call.request.name call.request.arguments
  | _, _ => false

-- A sleeper with a timeout counts, so its timeout has to expire.
def is_runnable : MayHang → State → ThreadId → Bool
  | may_hang, (State.running threads world), id =>
      (match threads[id]? with
        | some thread =>
            not
              (cond (is_asleep world id) (is_blocked world id)
                (may_hang thread || has_ended id thread))
        | none => false)
  | _, (State.halted _ _), _ => false

def HasTurn {program : Program} (may_hang : MayHang) (run : Run program)
    : ThreadId → (time : Nat) → Prop
  | id, time =>
      is_runnable may_hang (run.state time) id = true
      → ∃ thread : Thread, mover (run.step time) = some (id, thread)

-- A fair run may still have endless spurious wake-ups, and a wake may pick any sleeper. So a
-- thread can lose the race for a lock forever.
structure IsFair {program : Program} (may_hang : MayHang) (run : Run program) : Prop where
  -- No thread stays runnable without moving.
  to_threads
    : (id : ThreadId)
      → (now : Nat)
      → ∃ later : Nat, now ≤ later ∧ HasTurn may_hang run id later
  -- From some time on, no write that has been made by now is passed over.
  to_writes
    : (now : Nat)
      → ∃ settled : Nat,
          ((time : Nat)
            → settled ≤ time
              → all
                  (fun (write : Message) =>
                    leb (access_count (run.state now)) write.access)
                  (missed_writes (run.step time))
                = true)

def NeverHalts {program : Program} : Run program → Prop
  | run =>
      (time : Nat) → ∃ threads world, run.state time = State.running threads world

-- No run that meets a precondition goes on forever. With `IsFair`, that rules out deadlock too. An
-- abort or a fault counts as ending, so safety is a separate claim.
def Terminates
    : (program : Program) → (main : Invocation) → (Assumed : Run program → Prop) → Prop
  | program, main, Assumed =>
      (run : Run program)
      → Starts program main (run.state 0) → Assumed run → ¬ (NeverHalts run)

end Rattle.Machine
