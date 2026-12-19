-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Executable clauses of rattle/logic/semantics/machine/tests/src/Run.antt.
-- Lean can observe the trees directly, so no proof-carrying scripts are needed.

module

public import Rattle.Logic.Semantics.Machine.Machine

@[expose] public section
namespace Rattle.Machine

open Denotation Language Memory Trees

def next_address (memory : Memory) : Nat :=
  round_up
    (max 1 (largest (fun (old : Block) => cond old.live (end_of old.addresses) 0) memory))
    x86_64.page_size

def memory_choice (memory : Memory) : (o : MemoryOp) → MemoryChoice o
  | .allocate_stack _ _ => next_address memory
  | .map_pages _ => some (next_address memory)
  | .load ..
  | .store ..
  | .free_stack ..
  | .free_thread_local ..
  | .unmap_pages ..
  | .expose ..
  | .find_exposed ..
  | .find_static .. => ()

-- A turn selects a thread and a hint. After the last turn main runs alone.
abbrev Schedule := List (ThreadId × Nat)

def heap_is_full : Nat := 1000

def reply_choice (world : World) (hint : Nat) (it : OpenCall)
    : List (List Nat) × Integers.ℤ :=
  let received := if hint == 0 then [] else [[hint]]
  let is_allowed := fun n => it.row.allows world.trace ⟨it.request, received, .pos n⟩
  (received, .pos (if is_allowed 1 then 1 else if is_allowed 0 then 0 else 2))

def request_choice (world : World) (hint : Nat) : (r : Request) → RequestChoice r
  | .plain (.map_pages _) => only_if (hint != heap_is_full) (next_address world.memory)
  | .plain o => memory_choice world.memory o
  | .remap_pages .. => some (next_address world.memory)
  | .atomic .. => hint
  | .find_thread_local .. => next_address world.memory
  | .wait .. => hint
  | .wake .. => fun _ => hint
  | .await_reply it => reply_choice world hint it
  | .fence => ()

def ends_turn : Thread → Bool
  | .at_node (.op (.inl (.on_world (.atomic ..))) _) _
  | .at_node (.op (.inl (.system_call ..)) _) _
  | .at_node (.op (.inl (.on_world (.await_reply ..))) _) _
  | .at_node (.op (.inl (.spawn ..)) _) _
  | .at_node (.op (.inl (.on_world (.wait ..))) _) _ => true
  | _ => false

-- One of the steps of StepBy. An impossible choice is distinct from a fault.
def advance (program : Program) (threads : List Thread) (world : World) (me hint : Nat)
    (thread : Thread)
    : Option State :=
  let move :=
    fun (n : Computation) callers =>
      some (State.running (threads.set me (.at_node (root n) callers)) world)
  let finish := (ending me thread).map fun outcome => State.halted outcome world.trace
  match thread with
  | .at_node (.choose .ω next) callers => move (next (0 : Nat)) callers
  | .at_node (.choose (.fin _) next) callers =>
      move (next ⟨0, Nat.zero_lt_succ _⟩) callers
  | .at_node (.op (.inl (.reserve _)) next) callers => move (next ()) callers
  | .at_node (.op (.inr invocation) next) callers =>
      move (enter program invocation) (next :: callers)
  | .at_node (.ret value) (caller :: callers) => move (caller value) callers
  | .at_node (.ret value) [] =>
      match world.memory[hint]? >>= cleanup me hint with
      | none => finish
      | some o =>
          let n : Thread :=
            .at_node (.op (.inl (on_memory o)) fun _ => Trees.pure value) []
          some (.running (threads.set me n) world)
  | .at_node (.op (.inl (.on_world request)) next) callers =>
      match perform program.declarations.target me request
              (request_choice world hint request) world with
      | .done (answer, after) =>
          some (.running (threads.set me (.at_node (root (next answer)) callers)) after)
      | .undefined => some (.halted .faulted world.trace)
      | .impossible => none
  | .at_node (.op (.inl (.spawn invocation _)) next) callers =>
      let moved := threads.set me (.at_node (root (next true)) callers)
      let history := learn threads.length (world.history.views me) world.history
      some (.running (moved ++ [new_thread invocation]) { world with history })
  | .at_node (.op (.inl (.system_call name operands)) next) callers =>
      match start_call program.declarations.target me (program.system_calls name) name
              operands (fun _ => 255) world with
      | .done (it, after) =>
          if it.row.exits then
            some (.halted .stopped after.trace)
          else
            let n : Thread :=
              .at_node (.op (.inl (.on_world (.await_reply it))) next) callers
            some (.running (threads.set me n) after)
      | .undefined => some (.halted .faulted world.trace)
      | .impossible => none
  | .at_node (.op (.inl (.abort _)) _) _ | .at_node .fault _ => finish

abbrev Ending := Outcome × List Event

def run (program : Program) : Nat → Schedule → State → Option Ending
  | 0, _, _ => none
  | _ + 1, _, .halted outcome trace => some (outcome, trace)
  | fuel + 1, schedule, .running threads world => do
      let (me, hint) := schedule.headD (0, 0)
      let thread ← threads[me]?
      if is_asleep world me then
        run program fuel schedule (.running threads (awaken me world))
      else
        match advance program threads world me hint thread with
        | some after =>
            run program fuel (if ends_turn thread then schedule.drop 1 else schedule)
              after
        | none =>
            if has_returned thread && !schedule.isEmpty then
              run program fuel (schedule.drop 1) (.running threads world)
            else
              none

def placement (program : Program) : Placement program.declarations.target where
  of_static id := x86_64.page_size * (id + 1)
  of_nans _ := 0
  of_function _ _ := ⟨0, Nat.zero_lt_succ _⟩
  of_table _ _ := ⟨0, Nat.zero_lt_succ _⟩

end Rattle.Machine
