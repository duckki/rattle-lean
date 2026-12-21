-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/triples/src/State.antt
-- Reference: rattle/logic/triples/src/State/Sleep.antt
-- Reference: rattle/logic/triples/src/State/Trace.antt
-- Reference: rattle/logic/sep/src/State/Model.antt
module

public import Rattle.Logic.Triples.State.Heap

@[expose] public section
namespace Rattle.Triples.State
open Rattle.Assertions Rattle.Language Rattle.Machine Rattle.Denotation

abbrev Berth := Sleep × Bool
abbrev Lying := Nat → Option Berth

def relied (lying : Lying) : Reliance :=
  fun t =>
    (lying t).bind fun z => if z.2 then some z.1.futex else none

def room (b : Option Berth) (address : Nat) : Nat :=
  if b.any (·.1.futex.address == address) then 1 else 0

def times_listed (sleepers : List Sleeper) (t a : Nat) :=
  (sleepers.filter fun s => s.thread == t && s.address == a).length

structure Roster (sleepers : List Sleeper) (woken : Nat → View) where
  lying : Lying
  known : Nat → View
  less : ∀ address, Grows (known address) (woken address)
  complete : ∀ t a, times_listed sleepers t a ≤ room (lying t) a

variable (C : Type)

def bed (t : Nat) : Option Berth → Pred C
  | none =>
      either (var C .sleeps t .whole none)
        (someA fun z : Berth => sep (ticket C t z.1 z.2) (obligations C t z.1.owes))
  | some (s,owed) =>
      given (owed = true → ∀ o ∈ s.owes, Precedes s.futex o.futex)
        (sep (ticket C t s owed) (obligations C t s.owes))

def beds (lying : Lying) :=
  someA
    fun n =>
      given (∀ t, n ≤ t → lying t = none)
        (sep (Ghost.each_below n fun t => bed C t (lying t)) (supply C .sleeps none n))

def sleep_state (sleepers : List Sleeper) (woken : Nat → View) :=
  someA
    fun r : Roster sleepers woken =>
      sep (beds C r.lying) (reported C (relied r.lying) r.known)

def logged_part (m : RunClaims) (events : List Event) :=
  events.filter
    fun
    | .requested _ call => !m.is_free call
    | .replied _ call => !m.is_free call.request
    | _ => false

def trace_state (m : RunClaims) (events : List Event) :=
  let logged := logged_part m events
  given (m.Allowed logged) (var C .log 0 (.half .whole) logged)

def setbacks_left (n : Nat) :=
  sep (owns C .setbacks fun i _ _ => if i < n then some (.whole,false) else none)
    (someA fun q => var C .setbacks n q true)

def machine_state (m : RunClaims) (w : World) (n : Nat) :=
  sep (heap_state C m w.memory w.history)
    (sep (sleep_state C w.sleepers w.history.woken)
      (sep (trace_state C m w.trace) (setbacks_left C n)))

-- A client supplies the contracts for other bodies and the outer
-- invariant. Every machine-side assertion comes from the same bank.
structure Contracts where
  Ghost : Invocation → Type
  fold : (i : Invocation) → Ghost i → Fold
  pre : Nat → (i : Invocation) → Ghost i → Pred C
  post : Nat → (i : Invocation) → Ghost i → Value → Pred C

def logic (D : Declarations) (m : RunClaims) (contracts : Contracts C)
    (world outer : Pred C) (objective : Objective (sep world outer))
    : Logic (space C) where
  target := D.target
  world := world
  outer := outer
  objective := objective
  Ghost := contracts.Ghost
  fold := contracts.fold
  pre := contracts.pre
  post := contracts.post
  system_calls := m.system_calls
  program_fold := m.fold
  may_hang := m.may_hang
  sets_back := m.sets_back
  Final := m.Final
  machine_state := machine_state C m
  mint := someA (supply C .credits none)
  obligations := obligations C
  posted := posted C
  gone := gone C
  horizon i := someA fun q => var C .horizons i q true
  leaving := leaving C
  all_joined := all_joined C
  has_retired t := someA fun q => var C .stakes t q .released
  ticket := ticket C
  thread_start t := sep (obligations C t []) (var C .locals t (.half .whole) [])
  vacant_stake t := var C .stakes t (.half .whole) .vacant
  enrolled := enrolled C

end Rattle.Triples.State
