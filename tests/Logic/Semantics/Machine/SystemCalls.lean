-- Ported from rattle/logic/semantics/machine/tests/src/SystemCalls.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Threads

namespace Tests.Machine.SystemCalls
open Rattle Rattle.Language Rattle.Denotation Rattle.Machine
open Tests.Machine.Programs Tests.Machine.Threads

def asking (name : String) (arguments : List Nat) (sent : List (List Nat))
    : SystemRequest :=
  ⟨name, arguments, sent⟩

def answer (request : SystemRequest) (received : List (List Nat)) (result : Nat)
    : Exchange :=
  ⟨request, received, .pos result⟩

def whole_call (request : SystemRequest) (received : List (List Nat)) (result : Nat)
    : List Event :=
  [.requested 0 request, .replied 0 (answer request received result)]

def with_a_byte (body : Local → Local → Body) :=
  [fn [] .unit [.non_null, .isize]
    (.with_storage 0 (.int .u8) (body 0 1) ⨾ .return (.constant .unit 0) ⨾ .skip)]

def sys (name : String) : List Operand → Rvalue := .intrinsic (.system_call name)

def echoProgram :=
  with_a_byte
    fun buffer count =>
      .assign count (sys "read" [word 0, .copy buffer, word 1])
      ⨾ .assign count (sys "write" [word 1, .copy buffer, .copy count])
      ⨾ .assign count (sys "exit_group" [word 3])
      ⨾ .unreachable
      ⨾ .skip

-- case echoes_and_exits
#guard
  finds echoProgram [(0,0),(0,65)]
  == some
      (
        .stopped,
        whole_call ⟨"read",[0,1],[]⟩ [[65]] 1
        ++ whole_call ⟨"write",[1,1],[[65]]⟩ [] 1
        ++ [.requested 0 ⟨"exit_group",[3],[]⟩]
      )

-- case an_uninitialized_byte_is_any_number
#guard
  finds
    (with_a_byte
      fun buffer count =>
        .assign count (sys "write" [word 1, .copy buffer,word 1]) ⨾ .skip)
    []
  == some (.returned .unit, whole_call ⟨"write",[1,1],[[255]]⟩ [] 1)

def mapProgram :=
  [fn [] .unit [.raw_pointer]
    (.assign 0 (.intrinsic .map_pages [word 8]) ⨾ .return (.constant .unit 0) ⨾ .skip)]

-- case a_refused_map_is_in_the_trace
#guard finds mapProgram [(0,heap_is_full)] == some (.returned .unit, [.map_refused 8])

-- case too_small_a_buffer_faults
#guard
  finds
    (with_a_byte
      fun buffer count =>
        .assign count (sys "read" [word 0, .copy buffer,word 2]) ⨾ .skip)
    []
  == some (.faulted, [.requested 0 ⟨"read",[0,2],[]⟩])

-- case an_unknown_call_faults
#guard
  finds (with_a_byte fun _ count => .assign count (sys "fork" []) ⨾ .skip) []
  == some (.faulted, [])

def opens_twice (first : Nat) :=
  with_a_byte
    fun buffer count =>
      .store (.deref (.copy buffer) (.int .u8)) (.constant (.int .u8) first)
      ⨾ .assign count (sys "open" [.copy buffer,word 1])
      ⨾ .assign count (sys "open" [.copy buffer,word 1])
      ⨾ .skip

-- case an_open_descriptor_is_not_reused
#guard
  finds (opens_twice 0) []
  == some
      (
        .returned .unit,
        whole_call ⟨"open",[],[[0]]⟩ [] 1 ++ whole_call ⟨"open",[],[[0]]⟩ [] 0
      )
-- case a_path_needs_a_nul
#guard finds (opens_twice 97) [] == some (.faulted, [])

end Tests.Machine.SystemCalls
