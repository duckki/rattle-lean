-- Ported from rattle/logic/semantics/machine/tests/src/Lists.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Linux

namespace Tests.Machine.Lists
open Rattle Rattle.Language Rattle.Denotation Rattle.Machine Rattle.Memory
open Tests.Machine.Linux (fallible)

-- System calls that load a list of buffers.
def one_item (fills : Bool) (list : Bytes) : Option Footprint := do
  let address ← read_digits 8 list
  let size ← read_digits 8 (from_offset 8 list)
  let start : Pointer := ⟨address, read_provenance 8 list⟩
  let it : List Buffer := [⟨start, size⟩]
  some ⟨[], cond fills [] it, cond fills it []⟩

def vectored (fills : Bool) : SystemCall :=
  {
    fallible (fun _ => none) (fun _ _ _ => true) with
      list :=
        fun _ operands =>
          ⟨
            match operands with
            | [.ptr it] => it
            | _ => null,
            16
          ⟩
      footprint := fun _ list _ => one_item fills list
  }

def with_header : SystemCall :=
  {
    vectored false with
      header :=
        fun operands =>
          ⟨
            match operands with
            | [.ptr it] => it
            | _ => null,
            8
          ⟩
      list := fun bytes _ => ⟨⟨(read_digits 8 bytes).getD 0, read_provenance 8 bytes⟩, 16⟩
  }

def buffer := pointer_into 0 16
def list := pointer_into 1 32
def header := pointer_into 2 48
def number (n : Nat) : Bytes := digits n .no_provenance

def item (start : Pointer) (size : Bytes) : Bytes :=
  overwrite (range 8 8) size (digits start.address start.provenance)

def one_byte := item buffer (number 1)

def holding (addresses : Range) (bytes : Bytes) : Block :=
  new_block .pages addresses (overwrite addresses bytes fun _ => .uninit)

def world_with (listed : Bytes) : World :=
  ⟨
    [
      holding (range 16 1) (number 65),
      holding (range 32 16) listed,
      holding (range 48 8) (digits list.address list.provenance)
    ],
    empty_history,
    [],
    []
  ⟩

-- What the call sends, and what it may fill.
def calling (fills : Bool) (start : Pointer) (listed : Bytes)
    : Result (List (List Nat) × List Buffer) := do
  let it ←
    start_call x86_64 0 (some (vectored fills)) "" [.ptr start] (fun _ => 0)
      (world_with listed)
  .done (it.1.request.sent, it.1.filled)

-- case only_the_buffer_shows
#guard calling false list one_byte matches .done ([[65]], [])
-- case a_listed_buffer_is_filled
#guard
  match calling true list one_byte with
  | .done ([], filled) => filled == [⟨buffer, 1⟩]
  | _ => false
-- case too_short_a_list_faults
#guard calling false (pointer_into 1 40) one_byte matches .undefined
-- case too_large_a_size_faults
#guard calling false list (item buffer (number 2)) matches .undefined
-- case an_unset_size_faults
#guard calling false list (item buffer fun _ => .uninit) matches .undefined
-- case an_address_alone_faults
#guard
  calling false list (item {buffer with provenance := .no_provenance} (number 1))
  matches .undefined

def during_the_call {A : Type} (other : World → Result A) : Result Bool := do
  let it ←
    start_call x86_64 0 (some (vectored false)) "" [.ptr list] (fun _ => 0)
      (world_with one_byte)
  let _ ← other it.2
  .done true

-- case another_thread_may_read_the_list
#guard during_the_call (perform_plain x86_64 1 (.load list 8 1) ()) matches .done true
-- case a_write_to_the_list_races
#guard
  during_the_call (perform_plain x86_64 1 (.store list 8 1 (number 0)) ())
  matches .undefined

def through_the_header {A : Type} (other : World → Result A)
    : Result (List (List Nat)) := do
  let it ←
    start_call x86_64 0 (some with_header) "" [.ptr header] (fun _ => 0)
      (world_with one_byte)
  let _ ← other it.2
  .done it.1.request.sent

-- case the_header_is_hidden_and_may_be_read
#guard
  through_the_header (perform_plain x86_64 1 (.load header 8 1) ()) matches .done [[65]]
-- case a_write_to_the_header_races
#guard
  through_the_header (perform_plain x86_64 1 (.store header 8 1 (number 0)) ())
  matches .undefined
-- case a_write_to_its_list_races
#guard
  through_the_header (perform_plain x86_64 1 (.store list 8 1 (number 0)) ())
  matches .undefined

def with_no_list (row : SystemCall) : SystemCall :=
  {row with header := fun _ => ⟨null, 0⟩, list := fun _ _ => ⟨null, 0⟩}

def without_loading (target : Target) (me : Nat) (row : SystemCall) (name : String)
    (operands : List Value) (junk : Nat → Nat) (world : World)
    : Result (OpenCall × World) := do
  let footprint ← required (row.footprint (fun _ => .uninit) (fun _ => .uninit) operands)
  let sent ← send_buffers target me junk footprint.sent world
  require (row.accepts sent.1)
  let it : SystemRequest := ⟨name, footprint.arguments, sent.1⟩
  .done
    (
      ⟨with_no_list row, it, footprint.filled⟩,
      {sent.2 with trace := world.trace ++ [.requested me it]}
    )

-- kernel other_calls_load_nothing
example (target : Target) (me : Nat) (row : SystemCall) (name : String)
    (operands : List Value) (junk : Nat → Nat) (world : World)
    : start_call target me (some (with_no_list row)) name operands junk world
      = without_loading target me row name operands junk world :=
  rfl

end Tests.Machine.Lists
