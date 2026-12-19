-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/machine/src/World.antt

module

public import Rattle.Logic.Semantics.Denotation.Operations
public import Rattle.Logic.Semantics.Denotation.Platform
public import Rattle.Logic.Semantics.Integers.Integer
public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Layout.Scalars
public import Rattle.Logic.Semantics.Language.MemoryOp
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Syntax
public import Rattle.Logic.Semantics.Language.Target
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Machine.History
public import Rattle.Logic.Semantics.Memory.Memory
public import Rattle.Logic.Semantics.Memory.Result
public import Rattle.Logic.Semantics.Memory.ThreadLocals

@[expose] public section
namespace Rattle.Machine

open Rattle.Denotation
open Rattle.Denotation.Request
open Rattle.Denotation.AtomicOp
open Rattle.Denotation.Event
open Rattle.Integers
open Rattle.Language
open Rattle.Language.MemoryOp
open Rattle.Language.Ordering
open Rattle.Language.Byte
open Rattle.Language.Provenance
open Rattle.Memory
open Rattle.Memory.Result

-- What threads share: memory, its history, futexes, and the trace so far.
-- A thread that waits on the futex at an address, and hasn't been woken.
structure Sleeper : Type where
  thread : ThreadId
  address : Nat
  has_timeout : Bool

structure World : Type where
  memory : Memory
  history : History
  sleepers : List Sleeper
  trace : List Event

def access_at : Pointer → (size : Nat) → (writes is_atomic : Bool) → Option Access
  | pointer, size, writes, is_atomic =>
      Language.bind (block_id pointer)
        fun id =>
          some
            ({
              location := { block := id, addresses := range pointer.address size },
              writes := writes,
              is_atomic := is_atomic
            })

-- Freeing memory, or getting it on the stack or by mapping, counts as writing it.
def plain_access : (o : MemoryOp) → MemoryAnswer o → Option Access
  | (load pointer size _), _ => access_at pointer size false false
  | (store pointer size _ _), _ => access_at pointer size true false
  | (MemoryOp.allocate_stack size _), pointer => access_at pointer size true false
  | (map_pages size), (some pointer) => access_at pointer size true false
  | (MemoryOp.free_stack pointer size), _ => access_at pointer size true false
  | (MemoryOp.free_thread_local pointer size), _ => access_at pointer size true false
  | (unmap_pages pointer size), _ => access_at pointer size true false
  | _, _ => none

def refusals : (o : MemoryOp) → MemoryAnswer o → List Event → List Event
  | (map_pages size), none, trace => trace ++ [Event.map_refused size]
  | _, _, trace => trace

def reads : AtomicOp → Bool
  | atomic_store _ => false
  | _ => true

def sent_numbers : (size : Nat) → Bytes → (junk : Nat → Nat) → List Nat
  | 0, _, _ => []
  | (Nat.succ size), bytes, junk =>
      (match (bytes 0) with
        | byte n _ => n
        | uninit => junk 0 % 256)
      :: sent_numbers size (fun i => bytes (Nat.succ i)) fun i => junk (Nat.succ i)

def may_write : AtomicOp → Bool
  | atomic_load => false
  | _ => true

def needs_a_number : AtomicOp → Bool
  | compare_exchange _ _ => true
  | update _ => true
  | AtomicOp.update_if _ _ => true
  | _ => false

def written : Endianness → AtomicOp → (size : Nat) → (old : Bytes) → Option Bytes
  | _, atomic_load, _, _ => none
  | _, (atomic_store new), _, _ => some new
  | _, (swap new), _, _ => some new
  | order, (compare_exchange expected new), size, old =>
      Language.bind (read_number order size old) fun n => only_if (eqb n expected) new
  | _, (update change), _, old => some (change old)
  | order, (AtomicOp.update_if expected change), size, old =>
      Language.bind (read_number order size old)
        fun n => only_if (eqb n expected) (change old)

def atomic_answer : (o : AtomicOp) → (old : Bytes) → AtomicAnswer o
  | (atomic_store _), _ => ()
  | .atomic_load, old => old
  | .swap _, old => old
  | .compare_exchange _ _, old => old
  | .update _, old => old
  | .update_if _ _, old => old

-- What the machine chooses at each request. For an atomic or a wait it is the age of a message.
def RequestChoice : Request → Type
  | Request.plain o => MemoryChoice o
  | remap_pages _ _ _ => Option Nat  -- an address, or a refusal
  | Request.atomic _ _ _ _ => Nat
  | Request.find_thread_local _ _ _ => Nat  -- an address
  | wait _ _ _ => Nat
  | wake _ _ => Nat → Nat  -- which sleepers
  | Request.await_reply _ => List (List Nat) × ℤ  -- what is received, and the result
  | _ => Unit

-- Removes `count` sleepers, or all of them if there are fewer.
def left_asleep : (count : Nat) → (pick : Nat → Nat) → List Sleeper → List Sleeper
  | (Nat.succ count), pick, (first :: rest) =>
      let index := min (pick count) (List.length rest);
      left_asleep count pick (List.take index (first :: rest) ++ List.drop index rest)
  | _, _, sleepers => sleepers

def latest_writes : World → Pointer → (size count : Nat) → List Message
  | w, p, size, count =>
      (match (access_at p size false true) with
        | some it => List.take count (w.history.messages it.location)
        | none => [])

def skips_nothing_fenced : World → Pointer → (size age : Nat) → Bool
  | w, p, size, age =>
      all (fun (newer : Message) => not (w.history.fenced newer.access))
        (latest_writes w p size age)

def perform_plain (target : Target) (me : ThreadId)
    : (o : MemoryOp) → MemoryChoice o → World → Result (MemoryAnswer o × World)
  | o, choice, world => do
      let result ← perform_memory target o choice world.memory
      let history ←
        (match (plain_access o result.1) with
          | some new => record_access me new world.history
          | none => done world.history)
      let trace := refusals o result.1 world.trace
      done
        (result.1, { world with memory := result.2, history := history, trace := trace })

-- Memory always holds a location's latest message.
def perform_atomic (target : Target) (me : ThreadId)
    : (o : AtomicOp) → Pointer → (size age : Nat) → World → Result (Bytes × World)
  | o, pointer, size, age, world => do
      let current ← load_bytes world.memory pointer size size
      let as_read ← required (access_at pointer size false true)
      let messages := messages_at as_read.location current world.history
      let found ← message_at_age (world.history.views me) age messages
      require
        (not (needs_a_number o)
          || is_some (read_number target.endianness size found.bytes))
      let acquired := cond (reads o) (learn me found.view world.history) world.history
      -- A compare-exchange needs writable memory even when it fails.
      let _ ←
        cond (may_write o) (store_bytes world.memory pointer size size current)
          (done world.memory)
      (match (written target.endianness o size found.bytes) with
        | none => do
            let history ← record_access me as_read acquired
            done (found.bytes, { world with history := history })
        | some bytes => do
            let _ ← insert_message found age messages  -- an impossible place can't race
            let history ← record_access me ({ as_read with writes := true }) acquired
            let new : Message :=
              {
                access := List.length world.history.accesses,
                bytes := overwrite (range 0 size) bytes fun _ => uninit,
                view := history.views me,
                is_update := reads o
              }
            let inserted ← insert_message new age messages
            let memory ←
              store_bytes world.memory pointer size size (cond (eqb age 0) bytes current)
            done
              (
                found.bytes,
                {
                  world with
                    memory := memory,
                    history := set_messages as_read.location inserted history
                }
              ))

-- A `SeqCst` read acquires what fences have published, and a write publishes as a fence does.
-- A read publishes nothing, since x86's plain load can overtake the thread's release stores.
def before_seq_cst (_target : Target) (me : ThreadId) : AtomicOp → World → World
  | o, world =>
      {
        world with
          history := learn me (view_if (reads o) world.history.fenced) world.history
      }

def after_seq_cst (_target : Target) (me : ThreadId) : (wrote : Bool) → World → World
  | wrote, world =>
      {
        world with
          history := publish (view_if wrote (world.history.views me)) world.history
      }

-- An uninitialized byte, such as padding, is sent as whatever `junk` has for its address.
def send_buffers (target : Target) (me : ThreadId)
    : (junk : Nat → Nat) → List Buffer → World → Result (List (List Nat) × World)
  | _, [], world => done ([], world)
  | junk, (buffer :: rest), world => do
      let loaded ← perform_plain target me (load buffer.start buffer.size 1) () world
      let numbers :=
        sent_numbers buffer.size loaded.1 fun i => junk (buffer.start.address + i)
      let others ← send_buffers target me junk rest loaded.2
      done (numbers :: others.1, others.2)

-- Each buffer counts as written in full.
def fill_buffers (target : Target) (me : ThreadId)
    : List Buffer → (received : List (List Nat)) → World → Result World
  | [], received, world => assume (eqb (List.length received) 0) >> done world
  | (buffer :: rest), received, world => do
      let new :=
        List.map (fun n => byte n Provenance.no_provenance) (List.getD received 0 [])
      assume (leb (List.length new) buffer.size && all is_byte new)
      let old ← load_bytes world.memory buffer.start buffer.size 1
      let bytes := overwrite (range 0 (List.length new)) (from_list new) old
      let stored ←
        perform_plain target me (store buffer.start buffer.size 1 bytes) () world
      fill_buffers target me rest (List.drop 1 received) stored.2

-- A system call makes plain accesses as the calling thread, and synchronizes with nothing. So a
-- conflicting access during it races with the request or with the reply.
def start_call (target : Target) (me : ThreadId)
    : Option SystemCall
      → (name : String)
        → (operands : List Value)
        → (junk : Nat → Nat)
        → World → Result (OpenCall × World)
  | found, name, operands, junk, world => do
      let row ← required found
      let load_all :=
        fun (it : Buffer) => perform_plain target me (load it.start it.size 1) ()
      let header ← load_all (row.header operands) world
      let list ← load_all (row.list header.1 operands) header.2
      let footprint ← required (row.footprint header.1 list.1 operands)
      let sent ← send_buffers target me junk footprint.sent list.2
      require (row.accepts sent.1)
      let it : SystemRequest :=
        { name := name, arguments := footprint.arguments, sent := sent.1 }
      done
        (
          { row := row, request := it, filled := footprint.filled },
          { sent.2 with trace := world.trace ++ [Event.requested me it] }
        )

def perform (target : Target) (me : ThreadId)
    : (request : Request)
      → RequestChoice request → World → Result (RequestAnswer request × World)
  | (Request.plain o), choice, world => perform_plain target me o choice world
  -- The bytes move to a new block, even at the same address. Any that it gains are uninitialized.
  | (remap_pages _ _ _), none, world => done (none, world)
  | (remap_pages pointer size new_size), (some address), world => do
      let loaded ← perform_plain target me (load pointer size 1) () world
      let freed ← perform_plain target me (unmap_pages pointer size) () loaded.2
      let mapped ← perform_plain target me (map_pages new_size) (some address) freed.2
      let moved ← assumed mapped.1
      let stored ← perform_plain target me (store moved new_size 1 loaded.1) () mapped.2
      done (some moved, stored.2)
  | (Request.atomic Ordering.acquire_release o pointer size), age, world => do
      let result ← perform_atomic target me o pointer size age world
      done (atomic_answer o result.1, result.2)
  | (Request.atomic Ordering.seq_cst o pointer size), age, world => do
      assume (skips_nothing_fenced world pointer size age)
      let result ←
        perform_atomic target me o pointer size age (before_seq_cst target me o world)
      done
        (
          atomic_answer o result.1,
          after_seq_cst target me (is_some (written target.endianness o size result.1))
            result.2
        )
  | (Request.find_thread_local id size align), address, world => do
      let found ← own_copy target me id size align address world.memory
      done (found.1, { world with memory := found.2 })
  | fence, _, world => done ((), { world with history := after_fence me world.history })
  -- A wait may compare with an old value, but none older than a waker or the global view has. It
  -- acquires nothing.
  | (wait pointer expected has_timeout), age, world => do
      assume (skips_nothing_fenced world pointer 4 age)
      let current ← load_bytes world.memory pointer 4 4
      let new ← required (access_at pointer 4 false true)
      let view := join (world.history.views me) (world.history.woken pointer.address)
      let found ← message_at_age view age (messages_at new.location current world.history)
      let held ← required (read_number target.endianness 4 found.bytes)
      let history ← record_access me new world.history
      let sleeper : Sleeper :=
        { thread := me, address := pointer.address, has_timeout := has_timeout }
      let sleepers := cond (eqb held expected) (sleeper :: world.sleepers) world.sleepers
      done ((), { world with history := history, sleepers := sleepers })
  | (wake address count), pick, world => do
      let here :=
        without (fun (it : Sleeper) => not (eqb it.address address)) world.sleepers
      let elsewhere :=
        without (fun (it : Sleeper) => eqb it.address address) world.sleepers
      let sleepers : List Sleeper :=
        (match count with
          | some n => left_asleep n pick here ++ elsewhere
          | none => elsewhere)
      done
        (
          (),
          {
            world with
              history := after_wake me address world.history, sleepers := sleepers
          }
        )
  | (Request.await_reply call), (received, result), world => do
      let filled ← fill_buffers target me call.filled received world
      let it : Exchange :=
        { request := call.request, received := received, result := result }
      assume (fits (signed_word target) result && call.row.allows world.trace it)
      done (result, { filled with trace := world.trace ++ [Event.replied me it] })

end Rattle.Machine
