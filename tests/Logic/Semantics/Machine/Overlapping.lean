-- Ported from rattle/logic/semantics/machine/tests/src/Overlapping.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Machine.SystemCalls

namespace Tests.Machine.Overlapping
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program SystemCall SystemRequest Event)
open Tests.Machine.Linux (counts fallible linux same_name transfer)
open Tests.Machine.SystemCalls (answer asking sys)

-- A thread's code, given pointers to two shared numbers and a variable for each kind of result.
abbrev Code := (x y count value : Local) → Body

def name_cells : (page x y : Local) → Body → Body :=
  fun page x y rest =>
    let cell :=
      fun (index : Nat) =>
        Rvalue.address_of (.element_of («at» page (.array long 2)) (word index));
    x ≔ cell 0 ⨾ y ≔ cell 1 ⨾ rest

-- `main` puts 120 in `x` and starts the child.
def both : (main child : Code) → Program :=
  fun main child =>
    program x86_64 []
      [
        fn [] .unit [.raw_pointer, .non_null, .bool, .non_null, .non_null, .isize, long]
          fun page entry started x y count value =>
            page ≔ .intrinsic .map_pages [word 4096]
            ⨾ .store («at» page long) (.constant long 120)
            ⨾ entry ≔ .function_pointer (.function 1 [])
            ⨾ started
              ≔ .intrinsic .spawn [.copy entry, .copy page, .constant (.int .u64) 0]
            ⨾ name_cells page x y (main x y count value),
        fn [.raw_pointer] .unit [.non_null, .non_null, .isize, long]
          fun page x y count value => name_cells page x y (child x y count value)
      ]

def finish : Body :=
  .return (.constant .unit 0) ⨾ .skip

def writes_x : Code :=
  fun x _ count _ => count ≔ sys "write" [word 4, .copy x, word 1] ⨾ finish

def reads_into_y : Code :=
  fun _ y count _ => count ≔ sys "read" [word 3, .copy y, word 1] ⨾ finish

def the_write : SystemRequest :=
  asking "write" [4, 1] [[120]]

def the_read : SystemRequest :=
  asking "read" [3, 1] []

-- ## A pipe
def has_sent (byte : Nat) : Event → Bool
  | .requested _ request => any (any (eqb byte)) request.sent
  | _ => false

-- A read that succeeds gives only bytes that some request has sent by then.
def from_pipe : SystemCall :=
  fallible (transfer false)
    fun trace it result =>
      counts it.received result
      && all (all fun byte => any (has_sent byte) trace) it.received

def over_a_pipe : Program :=
  {
    both reads_into_y writes_x with
      system_calls :=
        fun name => cond (same_name name "read") (some from_pipe) (linux name)
  }

def read_returns_first : List Event :=
  [
    .requested 0 the_read,
    .requested 1 the_write,
    .replied 0 (answer the_read [[120]] 1),
    .replied 1 (answer the_write [] 1)
  ]

-- The read gets the byte while the write is still under way.
-- case a_read_can_return_first
#guard
  scheduled [(0, 0), (0, 0), (1, 0), (0, 120), (1, 0)] over_a_pipe (.returned Value.unit)
    read_returns_first
-- case but_not_before_the_request
#guard Build.ending over_a_pipe [] [(0, 0), (0, 0), (0, 120), (1, 0), (1, 0)] == none

def read_comes_first : List Event :=
  [
    .requested 0 the_read,
    .replied 0 (answer the_read [[120]] 1),
    .requested 1 the_write,
    .replied 1 (answer the_write [] 1)
  ]

-- Another file permits the same schedule.
-- case another_file_can
#guard
  scheduled [(0, 0), (0, 0), (0, 120), (1, 0), (1, 0)] (both reads_into_y writes_x)
    (.returned Value.unit) read_comes_first

-- ## Using a buffer during a call
-- case changing_what_is_sent_races
#guard
  scheduled [(0, 0), (1, 0)]
    (both (fun x _ _ _ => .store («at» x long) (.constant long 1) ⨾ finish) writes_x)
    .faulted [.requested 1 the_write]

-- The atomic only ends `main`'s turn.
def yields : (cell value : Local) → Body :=
  fun cell value =>
    value ≔ .intrinsic (.atomic_load .acquire_release long) [.copy cell] ⨾ finish

def peeks : (cell other value : Local) → Body :=
  fun cell other value => value ≔ .load («at» cell long) ⨾ yields other value

-- case reading_what_is_filled_races
#guard
  scheduled [(0, 0), (1, 0), (0, 0), (1, 0)] (both (fun x y _ => peeks y x) reads_into_y)
    .faulted [.requested 1 the_read]
-- case changing_what_is_filled_races
#guard
  scheduled [(0, 0), (1, 0), (0, 0), (1, 0)]
    (both (fun x y _ value => .store («at» y long) (.constant long 1) ⨾ yields x value)
      reads_into_y)
    .faulted [.requested 1 the_read]

def whole_write : List Event :=
  [.requested 1 the_write, .replied 1 (answer the_write [] 1)]

-- case reading_what_is_sent_does_not
#guard
  scheduled [(0, 0), (1, 0), (0, 0), (1, 0)] (both (fun x y _ => peeks x y) writes_x)
    (.returned Value.unit) whole_write
-- case two_reads_into_one_buffer_race
#guard
  scheduled [(0, 0), (0, 0), (1, 0), (0, 0), (1, 0)] (both reads_into_y reads_into_y)
    .faulted
    [.requested 0 the_read, .requested 1 the_read, .replied 0 (answer the_read [] 0)]

-- ## Ending during a call
-- case a_write_cut_short_is_in_the_trace
#guard
  scheduled [(0, 0), (1, 0)]
    (both (fun _ _ count _ => count ≔ sys "exit_group" [word 3] ⨾ .unreachable ⨾ .skip)
      writes_x)
    .stopped [.requested 1 the_write, .requested 0 (asking "exit_group" [3] [])]
-- case so_it_is_when_main_returns
#guard
  scheduled [(0, 0), (1, 0)] (both (fun _ _ _ _ => finish) writes_x)
    (.returned Value.unit) [.requested 1 the_write]

end Tests.Machine.Overlapping
