-- Ported from rattle/logic/semantics/machine/tests/src/Threads.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Programs

namespace Tests.Machine.Threads
open Rattle Rattle.Machine Rattle.Language Tests.Machine.Programs

abbrev Code := Local → Local → Local → Local → Local → Local → Body
def word (n : Nat) : Operand := .constant .usize n
def cell (x : Local) : Place := .deref (.copy x) long

def name_cells (page x y z : Local) (rest : Body) : Body :=
  let address :=
    fun i =>
      Rvalue.address_of (.element_of (.deref (.copy page) (.array long 3)) (word i))
  .assign x (address 0) ⨾ .assign y (address 1) ⨾ .assign z (address 2) ⨾ rest

def two_threads (parent child : Code) : List Language.Function :=
  [
    fn [] long
      [.raw_pointer, .non_null, .bool, .non_null, .non_null, .non_null, long, long, .unit]
      (.assign 0 (.intrinsic .map_pages [word 4096])
        ⨾ .store (cell 0) (.constant long 0)
        ⨾ .assign 1 (.function_pointer (.function 1 []))
        ⨾ .assign 2 (.intrinsic .spawn [.copy 1, .copy 0, .constant long 0])
        ⨾ name_cells 0 3 4 5 (parent 3 4 5 6 7 8)),
    fn [.raw_pointer] .unit [.non_null, .non_null, .non_null, long, long, .unit]
      (name_cells 0 1 2 3 (child 1 2 3 4 5 6))
  ]

def acquire (x : Local) : Rvalue :=
  .intrinsic (.atomic_load .acquire_release long) [.copy x]

def release (x : Local) (v : Operand) : Rvalue :=
  .intrinsic (.atomic_store .acquire_release long) [.copy x, v]

def one : Operand := .constant long 1
def finish : Body := .return (.constant .unit 0) ⨾ .skip

def spin (v : Local) (read : Rvalue) : Statement :=
  .block
    (.loop
        (.assign v read
          ⨾ .switch (.copy v) (.arm [0] .skip (.otherwise (.exit 1 ⨾ .skip)))
          ⨾ .skip)
      ⨾ .skip)

def message_passing :=
  two_threads
    (fun msg flag _ a _ _ =>
      spin a (acquire flag) ⨾ .assign a (.load (cell msg)) ⨾ .return (.copy a) ⨾ .skip)
    (fun msg flag _ _ _ u =>
      .store (cell msg) (.constant long 42) ⨾ .assign u (release flag one) ⨾ finish)

def finds (code : List Language.Function) (schedule : Schedule) :=
  endingOf code [] schedule

-- case message_arrives
#guard finds message_passing [(0,0),(1,0),(0,1)] == some (.returned (number 42), [])

def with_stack (size : Operand) :=
  [
    fn [] .bool [.raw_pointer, .non_null, .bool]
      (.assign 0 (.intrinsic .map_pages [word 4096])
        ⨾ .assign 1 (.function_pointer (.function 1 []))
        ⨾ .assign 2 (.intrinsic .spawn [.copy 1, .copy 0, size])
        ⨾ .return (.copy 2)
        ⨾ .skip),
    fn [.raw_pointer] .unit [] finish
  ]

-- case any_stack_size_may_start
#guard
  [0,65536].all
    fun n =>
      finds (with_stack (.constant long n)) [(0,0),(1,0)]
      == some (.returned (.bool true), [])
-- case a_stack_size_is_a_u64
#guard finds (with_stack (.constant (.int .u8) 1)) [] == some (.faulted, [])

def plain_reader : Code :=
  fun x _ _ a _ _ => .assign a (.load (cell x)) ⨾ .return (.copy a) ⨾ .skip

-- case plain_accesses_race
#guard
  finds (two_threads plain_reader fun x _ _ _ _ _ => .store (cell x) one ⨾ finish)
    [(0,0),(1,0)]
  == some (.faulted, [])
-- case plain_races_with_atomic
#guard
  finds (two_threads plain_reader fun x _ _ _ _ u => .assign u (release x one) ⨾ finish)
    [(0,0),(1,0)]
  == some (.faulted, [])

def atomic_message :=
  two_threads
    (fun msg flag _ a _ _ =>
      .assign a (acquire flag) ⨾ .assign a (acquire msg) ⨾ .return (.copy a) ⨾ .skip)
    (fun msg flag _ _ _ u =>
      .assign u (release msg one) ⨾ .assign u (release flag one) ⨾ finish)

-- case old_flag_and_old_data
#guard
  finds atomic_message [(0,0),(1,0),(1,0),(0,1),(0,1)] == some (.returned (number 0), [])
-- case new_flag_and_old_data_is_refused
#guard finds atomic_message [(0,0),(1,0),(1,0),(0,0),(0,1)] == none

def store_buffering (between : Rvalue) :=
  two_threads
    (fun x y z a b u =>
      .assign u (release x one)
      ⨾ .assign u between
      ⨾ .assign a (acquire y)
      ⨾ spin b (acquire z)
      ⨾ .assign a (.binary (.add .strict) long (.copy a) (.copy b))
      ⨾ .return (.copy a)
      ⨾ .skip)
    (fun x y z a _ u =>
      .assign u (release y one)
      ⨾ .assign u between
      ⨾ .assign a (acquire x)
      ⨾ .assign a (.binary (.add .strict) long (.copy a) one)
      ⨾ .assign u (release z (.copy a))
      ⨾ finish)

-- case both_read_zero
#guard
  finds (store_buffering (.operand (.constant .unit 0)))
    [(0,0),(0,0),(0,0),(1,0),(1,1),(1,0)]
  == some (.returned (number 1), [])
-- case fences_refuse_that
#guard
  finds (store_buffering (.intrinsic .fence [])) [(0,0),(0,0),(0,0),(1,0),(1,1),(1,0)]
  == none
-- case with_fences_one_sees_the_other
#guard
  finds (store_buffering (.intrinsic .fence [])) [(0,0),(0,0),(0,0),(1,0),(1,0),(1,0)]
  == some (.returned (number 2), [])

def lock (x : Local) : Rvalue :=
  .intrinsic (.compare_exchange .acquire_release long) [.copy x, .constant long 0, one]

def contended :=
  two_threads
    (fun x _ _ a _ _ => .assign a (lock x) ⨾ .return (.copy a) ⨾ .skip)
    (fun x _ _ a _ _ => .assign a (lock x) ⨾ finish)

-- case second_locker_fails
#guard finds contended [(0,0),(1,0)] == some (.returned (number 1), [])
-- case locking_twice_is_refused
#guard finds contended [(0,0),(1,0),(0,1)] == none

def attempt (x a : Local) (rest : Body) : Body :=
  .assign a (lock x)
  ⨾ .switch (.copy a) (.arm [0] (.assign a (.load (cell x)) ⨾ .skip) (.otherwise .skip))
  ⨾ rest

-- case losing_is_no_race
#guard
  finds
    (two_threads (fun x _ _ a _ _ => attempt x a (.return (.copy a) ⨾ .skip))
      (fun x _ _ a _ _ => attempt x a finish))
    [(0,0),(1,0),(1,0),(0,1)]
  == none

def counting :=
  let inc :=
    fun x =>
      Rvalue.intrinsic (.fetch (.add .wrapping) .acquire_release long) [.copy x,one]
  two_threads
    (fun x _ _ a _ _ =>
      .assign a (inc x) ⨾ .assign a (.load (cell x)) ⨾ .return (.copy a) ⨾ .skip)
    (fun x _ _ a _ _ => .assign a (inc x) ⨾ finish)

-- case both_increments_count
#guard finds counting [(0,0),(1,0)] == some (.returned (number 2), [])

def mixed_sizes :=
  two_threads
    (fun x _ _ _ _ u =>
      .assign u
        (.intrinsic (.atomic_store .acquire_release (.int .u8))
          [.copy x,.constant (.int .u8) 1])
      ⨾ .return one
      ⨾ .skip)
    (fun x _ _ a _ _ => .assign a (acquire x) ⨾ finish)

-- case mixed_sizes_race
#guard finds mixed_sizes [(0,0),(1,0)] == some (.faulted, [])

def early_free :=
  two_threads
    (fun x _ _ _ _ u =>
      .assign u (.intrinsic .unmap_pages [.copy x,word 4096]) ⨾ .return one ⨾ .skip)
    (fun x _ _ a _ _ => .assign a (acquire x) ⨾ finish)

-- case early_free_races
#guard finds early_free [(0,0),(1,0)] == some (.faulted, [])

end Tests.Machine.Threads
