-- Ported from rattle/logic/semantics/machine/tests/src/Races.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Machine.Races
open Rattle Rattle.Language Rattle.Denotation Rattle.Machine Rattle.Memory

-- Both threads have seen the block's allocation, and nothing since.
abbrev Access := Nat → World → Result World

def doing (request : Request) (choice : RequestChoice request) : Access :=
  fun me w => perform x86_64 me request choice w >>= fun reply => .done reply.2

def p := pointer_into 0 4096

def writes :=
  doing (.plain (.store p 8 8 (number_bytes .little_endian 8 1 .no_provenance))) ()

def reads := doing (.plain (.load p 4 4)) ()

def stores (size : Nat) :=
  doing
    (.atomic .acquire_release
      (.atomic_store (number_bytes .little_endian size 1 .no_provenance)) p size)
    (0 : Nat)

def frees := doing (.plain (.free_stack p 8)) ()

def at_first : Result World := .done ⟨[], empty_history, [], []⟩

def shared_local : Result World :=
  at_first
  >>= doing (.plain (.allocate_stack 8 8)) (4096 : Nat) 0
  >>= writes 0
  >>= doing .fence () 0
  >>= doing .fence () 1

def races (first second : Access) : Option Bool :=
  match shared_local >>= first 1 >>= second 0 with
  | .undefined => some true
  | .done _ => some false
  | _ => none

-- case these_race
#guard
  [
    races writes writes,
    races writes reads,
    races reads writes,
    races (stores 4) reads,
    races (stores 4) (stores 8),
    races reads frees,
    races writes (doing (.wait p 0 false) (0 : Nat))
  ]
  == [some true, some true, some true, some true, some true, some true, some true]
-- case these_do_not
#guard
  [races reads reads, races (stores 4) (stores 4), races (fun _ => .done) frees]
  == [some false, some false, some false]

def races_with (allocation : Access) : Bool :=
  (at_first >>= allocation 0 >>= writes 1) matches .undefined

-- case an_unseen_allocation_races
#guard
  [
    races_with (doing (.plain (.allocate_stack 8 8)) (4096 : Nat)),
    races_with (doing (.plain (.map_pages 4096)) (some 4096))
  ]
  == [true, true]
-- case a_wake_of_one_leaves_the_other
#guard
  let waits := doing (.wait p 1 false) (0 : Nat)
  (match shared_local
          >>= waits 0
          >>= waits 1
          >>= doing (.wake 4096 (some 1)) (fun _ => 0) 2 with
    | .done world => world.sleepers.length
    | _ => 0)
  == 1

end Tests.Machine.Races
