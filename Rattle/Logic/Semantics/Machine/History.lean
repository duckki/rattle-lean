-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Ported from rattle/logic/semantics/machine/src/History.antt

module

public import Rattle.Logic.Semantics.Language.Bytes
public import Rattle.Logic.Semantics.Language.Options
public import Rattle.Logic.Semantics.Language.Value
public import Rattle.Logic.Semantics.Memory.Memory
public import Rattle.Logic.Semantics.Memory.Result

@[expose] public section
namespace Rattle.Machine

open Rattle.Language
open Rattle.Memory
open Rattle.Memory.Result

-- Acquire and release: which accesses each thread has seen, and which writes it may still read.
--
-- Every access gets a fresh number. A thread's view is the set of accesses that happen before its
-- next one.
abbrev AccessId : Type := Nat

abbrev View : Type := AccessId → Bool

def join : View → View → View
  | a, b, access => a access || b access

def view_if : Bool → View → View
  | wanted, view, access => wanted && view access

structure Location : Type where
  block : BlockId
  addresses : Range

def collide : Location → Location → Bool
  | a, b => eqb a.block b.block && overlap a.addresses b.addresses

def same_location : Location → Location → Bool
  | a, b =>
      eqb a.block b.block
      && eqb a.addresses.start b.addresses.start
      && eqb a.addresses.size b.addresses.size

structure Access : Type where
  location : Location
  writes : Bool
  is_atomic : Bool

-- Overlapping accesses conflict if one writes, unless both are atomics on the same bytes.
def conflict : Access → Access → Bool
  | a, b =>
      collide a.location b.location
      && (a.writes || b.writes)
      && not (a.is_atomic && b.is_atomic && same_location a.location b.location)

-- An atomic write.
structure Message : Type where
  access : AccessId
  bytes : Bytes
  view : View  -- what a reader acquires
  is_update
    : Bool  -- whether it read the message before it, so that nothing can come between

structure History : Type where
  accesses : List Access  -- an access's number is its position
  views : ThreadId → View
  -- Each location's messages, latest first. The last one holds what was there before them all.
  messages : Location → List Message
  fenced
    : View  -- the global view: what any thread had seen at a fence or a `SeqCst` write
  woken : (address : Nat) → View  -- what any thread had seen when it woke a futex

def empty_history : History :=
  {
    accesses := [],
    views := fun _ _ => false,
    messages := fun _ => [],
    fenced := fun _ => false,
    woken := fun _ _ => false
  }

def learn : ThreadId → View → History → History
  | me, view, history =>
      {
        history with
          views :=
            fun id => cond (eqb id me) (join view (history.views id)) (history.views id)
      }

def after_fence : ThreadId → History → History
  | me, history =>
      {
        (learn me history.fenced history) with
          fenced := join (history.views me) history.fenced
      }

def publish : View → History → History
  | view, history => { history with fenced := join view history.fenced }

def after_wake : ThreadId → (address : Nat) → History → History
  | me, address, history =>
      {
        history with
          woken :=
            fun other =>
              cond (eqb other address) (join (history.views me) (history.woken other))
                (history.woken other)
      }

-- The view has each of these accesses that conflicts with `new`. They are numbered from `first`.
def sees_conflicts : View → (new : Access) → (first : AccessId) → List Access → Bool
  | _, _, _, [] => true
  | view, new, number, (old :: rest) =>
      (not (conflict old new) || view number) && sees_conflicts view new (number + 1) rest

-- An access races unless its thread has seen every earlier one that it conflicts with. A write
-- replaces the messages that it overlaps.
def record_access : ThreadId → Access → History → Result History
  | me, new, history => do
      let number := List.length history.accesses
      require (sees_conflicts (history.views me) new 0 history.accesses)
      done
        (learn me (eqb number)
          ({
            history with
              accesses := history.accesses ++ [new],
              messages :=
                fun other =>
                  cond (new.writes && collide other new.location) []
                    (history.messages other)
          }))

-- Nothing passes over the oldest message, so its `access` doesn't matter.
def messages_at : Location → (current : Bytes) → History → List Message
  | location, current, history =>
      (match (history.messages location) with
        | [] =>
            [{
              access := 0, bytes := current, view := fun _ => false, is_update := false
            }]
        | first :: rest => first :: rest)

def set_messages : Location → List Message → History → History
  | location, messages, history =>
      {
        history with
          messages :=
            fun other =>
              cond (same_location other location) messages (history.messages other)
      }

-- An atomic access may pass over any latest messages that its thread hasn't seen. Its age is how
-- many it passes over.
def message_at_age : View → (age : Nat) → List Message → Result Message
  | view, age, messages => do
      assume
        (all (fun (newer : Message) => not (view newer.access)) (List.take age messages))
      assumed messages[age]?

-- A write goes directly after the message of that age.
def insert_message : Message → (age : Nat) → List Message → Result (List Message)
  | new, 0, messages => done (new :: messages)
  | new, (Nat.succ younger), messages => do
      let following ← assumed messages[younger]?
      assume (not following.is_update)
      done
        (List.take (Nat.succ younger) messages
          ++ new :: List.drop (Nat.succ younger) messages)

end Rattle.Machine
