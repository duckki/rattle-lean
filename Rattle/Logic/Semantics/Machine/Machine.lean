-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/machine/src/Machine.antt

module

public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Denotation.Platform
public import Rattle.Logic.Semantics.Denotation.Program
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Machine.History
public import Rattle.Logic.Semantics.Machine.Statics
public import Rattle.Logic.Semantics.Machine.Thread
public import Rattle.Logic.Semantics.Machine.World
public import Rattle.Logic.Semantics.Memory.Memory
public import Rattle.Logic.Semantics.Memory.Result
public import Rattle.Logic.Semantics.Memory.ThreadLocals
public import Rattle.Logic.Semantics.Trees.Node
public import Rattle.Logic.Semantics.Trees.Tree

@[expose] public section
namespace Rattle.Machine

open Rattle.Denotation
open Rattle.Denotation.Builtin
open Rattle.Denotation.Request
open Rattle.Denotation.Room
open Rattle.Denotation.Event
open Rattle.Integers
open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.AbortKind
open Thread
open Rattle.Memory
open Rattle.Memory.Result
open Rattle.Trees
open Rattle.Trees.Node

-- The machine that runs a program, a step at a time. Compiled code may end only as the machine may.
-- `Fairness.antt` defines termination, and a compiler's theorem says what it keeps of that.
--
-- A program can also be killed, or wait forever in a system call. Unless the machine may fault, its
-- trace must still be one that the machine may have.
inductive Outcome : Type where
  | returned : Value → Outcome
  | stopped : Outcome  -- by the request that ends the trace
  | aborted : AbortKind → Outcome
  | faulted : Outcome  -- undefined behavior, so compiled code may do anything
deriving _root_.Repr, BEq, DecidableEq

open Outcome

-- A thread's id is its position, and `main` runs in thread 0.
inductive State : Type where
  | running : List Thread → World → State
  | halted : Outcome → List Event → State

open State

-- Any thread can end the program, but only `main` does so by returning.
def ending : ThreadId → Thread → Option Outcome
  | id, (Thread.at_node (Node.ret value) []) =>
      cond (eqb id 0) (some (Outcome.returned value)) none
  | _, (Thread.at_node (op (Sum.inl (abort kind)) _) _) => some (Outcome.aborted kind)
  | _, (Thread.at_node Node.fault _) => some Outcome.faulted
  | _, _ => none

-- Only these operations can run out of room. When there is enough is for a backend to promise.
def runs_out : Thread → Option AbortKind
  | (Thread.at_node (op (Sum.inl (Builtin.reserve Room.for_frame)) _) _) =>
      some AbortKind.stack_overflow
  | (Thread.at_node (op (Sum.inl (Builtin.reserve (Room.for_scope _))) _) _) =>
      some AbortKind.stack_overflow
  | (Thread.at_node (op (Sum.inl (Builtin.reserve Room.for_tables)) _) _) =>
      some AbortKind.table_overflow
  | (Thread.at_node
      (op (Sum.inl (Builtin.on_world (Request.plain (MemoryOp.allocate_stack _ _)))) _)
      _) => some AbortKind.stack_overflow
  | (Thread.at_node (op (Sum.inl (Builtin.on_world (Request.find_thread_local _ _ _))) _)
      _) => some AbortKind.stack_overflow
  | _ => none

def is_asleep : World → ThreadId → Bool
  | world, id => any (fun (it : Sleeper) => eqb it.thread id) world.sleepers

-- Asleep with no timeout.
def is_blocked : World → ThreadId → Bool
  | world, id =>
      any (fun (it : Sleeper) => eqb it.thread id && not it.has_timeout) world.sleepers

def awaken : ThreadId → World → World
  | id, world =>
      {
        world with
          sleepers := without (fun (it : Sleeper) => eqb it.thread id) world.sleepers
      }

-- One step of thread `me`.
inductive StepBy (program : Program) (threads : List Thread) (world : World)
    (me : ThreadId)
    : Thread → State → Type where
  | moves
    : {before after : Thread}
      → ThreadStep program before after
        → StepBy program threads world me before
            (running (List.set threads me after) world)
  | halts
    : (thread : Thread)
      → (outcome : Outcome)
      → ending me thread = some outcome
        → StepBy program threads world me thread (halted outcome world.trace)
  | performs
    : (request : Request)
      → (next : RequestAnswer request → Computation)
      → (callers : List Caller)
      → (choice : RequestChoice request)
      → (answer : RequestAnswer request)
      → (after : World)
      → perform program.declarations.target me request choice world = done (answer, after)
        → StepBy program threads world me
            (at_node (op (Sum.inl (on_world request)) next) callers)
            (running (List.set threads me (at_node (root (next answer)) callers)) after)
  | violates
    : (request : Request)
      → (next : RequestAnswer request → Computation)
      → (callers : List Caller)
      → (choice : RequestChoice request)
      → perform program.declarations.target me request choice world = undefined
        → StepBy program threads world me
            (at_node (op (Sum.inl (on_world request)) next) callers)
            (halted faulted world.trace)
  -- A system call's request. Its reply is a later step, so other threads may run in between.
  | calls_platform
    : (name : String)
      → (operands : List Value)
      → (next : ℤ → Computation)
      → (callers : List Caller)
      → (junk : Nat → Nat)
      → (it : OpenCall)
      → (after : World)
      → start_call program.declarations.target me
            (program.system_calls name)
            name operands junk world
          = done (it, after)
        → StepBy program threads world me
            (at_node (op (Sum.inl (system_call name operands)) next) callers)
            (cond it.row.exits (halted stopped after.trace)
              (running
                (List.set threads me
                  (at_node (op (Sum.inl (on_world (await_reply it))) next) callers))
                after))
  | misuses_platform
    : (name : String)
      → (operands : List Value)
      → (next : ℤ → Computation)
      → (callers : List Caller)
      → (junk : Nat → Nat)
      → start_call program.declarations.target me
            (program.system_calls name)
            name operands junk world
          = undefined
        → StepBy program threads world me
            (at_node (op (Sum.inl (system_call name operands)) next) callers)
            (halted faulted world.trace)
  | exhausts
    : {kind : AbortKind}
      → (thread : Thread)
      → runs_out thread = some kind
        → StepBy program threads world me thread (halted (aborted kind) world.trace)
  -- A thread that has returned frees one of its thread locals.
  | cleans_up
    : (value : Value)
      → (id : BlockId)
      → (o : MemoryOp)
      → Language.bind world.memory[id]? (cleanup me id) = some o
        → StepBy program threads world me
            (at_node (ret value) [])
            (running
              (List.set threads me
                (at_node (op (Sum.inl (on_memory o)) fun _ => Trees.pure value) []))
              world)
  -- The new thread has seen all that its parent has.
  | spawns
    : {stack_size : Nat}
      → (invocation : Invocation)
      → (next : Bool → Computation)
      → (callers : List Caller)
      → StepBy program threads world me
          (at_node (op (Sum.inl (spawn invocation stack_size)) next) callers)
          (running
            (List.set threads me (at_node (root (next true)) callers)
              ++ [new_thread invocation])
            ({
              world with
                history :=
                  learn (List.length threads) (world.history.views me) world.history
            }))
  | spawn_fails
    : {stack_size : Nat}
      → (invocation : Invocation)
      → (next : Bool → Computation)
      → (callers : List Caller)
      → StepBy program threads world me
          (at_node (op (Sum.inl (spawn invocation stack_size)) next) callers)
          (running
            (List.set threads me (at_node (root (next false)) callers))
            ({ world with trace := world.trace ++ [spawn_refused stack_size] }))

-- Any thread that is awake may go next.
inductive Step (program : Program) : State → State → Type where
  | schedules
    : (threads : List Thread)
      → (world : World)
      → (me : ThreadId)
      → (thread : Thread)
      → {after : State}
      → threads[me]? = some thread
        → is_asleep world me = false
        → StepBy program threads world me thread after
        → Step program (running threads world) after
  -- A sleeper times out, or wakes up for no reason.
  | wakes_up
    : (threads : List Thread)
      → (world : World)
      → (id : ThreadId)
      → is_asleep world id = true
        → Step program (running threads world) (running threads (awaken id world))
  -- Nothing happens. So a run goes on even if every thread is asleep, or the program has halted.
  | pauses : (state : State) → Step program state state

-- Any number of steps.
inductive Steps (program : Program) : State → State → Type where
  | no_steps : (a : State) → Steps program a a
  | first_step
    : {a b c : State} → Step program a b → Steps program b c → Steps program a c

-- The state that is about to make a program's first call.
def start : Invocation → Result Memory → Option State
  | invocation, (done memory) =>
      some
        (State.running [new_thread invocation]
          ({ memory := memory, history := empty_history, sleepers := [], trace := [] }))
  | _, undefined => some (State.halted Outcome.faulted [])
  | _, impossible => none

def Starts : Program → Invocation → State → Prop
  | program, invocation, state =>
      ∃ placement : Placement program.declarations.target,
        start invocation (initial_memory program placement) = some state

-- Some run of the program ends with this outcome and trace.
def MayEnd : Program → Invocation → Outcome → List Event → Prop
  | program, invocation, outcome, trace =>
      ∃ first : State,
        Starts program invocation first
        ∧ Nonempty (Steps program first (State.halted outcome trace))

def trace_of : State → List Event
  | State.running _ world => world.trace
  | State.halted _ trace => trace

-- Some run has this trace at some point, whether or not it ends.
def MayHaveTrace : Program → Invocation → List Event → Prop
  | program, invocation, trace =>
      ∃ first last : State,
        Starts program invocation first
        ∧ Nonempty (Steps program first last)
        ∧ trace_of last = trace

def has_returned : Thread → Bool
  | (Thread.at_node (Node.ret _) []) => true
  | _ => false

def has_ended : ThreadId → Thread → Bool
  | id, thread => has_returned thread && not (eqb id 0)

-- `main` is blocked, and so is every other thread that hasn't ended. So a program in which one
-- thread keeps running is never deadlocked, even if others wait for each other.
def Deadlocked : State → Prop
  | State.running threads world =>
      ∀ (id : ThreadId) (thread : Thread),
        threads[id]? = some thread
        → cond (is_asleep world id) (is_blocked world id) (has_ended id thread) = true
  | State.halted _ _ => False

def MayDeadlock : Program → Invocation → Prop
  | program, invocation =>
      ∃ first last : State,
        Starts program invocation first
        ∧ Nonempty (Steps program first last)
        ∧ Deadlocked last

end Rattle.Machine
