-- Ported from rattle/logic/semantics/machine/tests/src/Linux.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Machine.Linux
open Rattle Rattle.Language Rattle.Denotation

-- The upstream tests' toy platform. It makes no host calls.
def same_name (a b : String) := a == b

def fallible (footprint : List Value → Option Footprint)
    (test : List Event → Exchange → Nat → Bool)
    : SystemCall where
  header _ := ⟨null, 0⟩
  list _ _ := ⟨null, 0⟩
  footprint _ _ := footprint
  accepts _ := true
  exits := false
  allows trace event :=
    match event.result with
    | .pos n => test trace event n
    | .negsuc n => ltb n 4095
  can_answer _ _ := ⟨.negsuc 0, rfl, rfl⟩

def one_number : List Value → Option Footprint
  | [.int _ (.pos n)] => some ⟨[n], [], []⟩
  | _ => none

def transfer (sends : Bool) : List Value → Option Footprint
  | [.int _ (.pos file), .ptr start, .int _ (.pos size)] =>
      let buffers : List Buffer := [⟨start, size⟩]
      some ⟨[file, size], cond sends buffers [], cond sends [] buffers⟩
  | _ => none

def counts (buffers : List (List Nat)) (n : Nat) :=
  leb n (min (buffers.headD []).length 0x7ffff000)

def path : List Value → Option Footprint
  | [.ptr start, .int _ (.pos size)] => some ⟨[], [⟨start,size⟩], []⟩
  | _ => none

def is_open (file : Nat) (was_open : Bool) : List Event → Bool
  | [] => was_open
  | .replied _ event :: rest =>
      let opens := same_name event.request.name "open" && event.result == .pos file
      let closes :=
        same_name event.request.name "close" && any (eqb file) event.request.arguments
      is_open file (opens || was_open && !closes) rest
  | _ :: rest => is_open file was_open rest

def rows : List (String × SystemCall) :=
  [
    ("read", fallible (transfer false) fun _ event => counts event.received),
    ("write", fallible (transfer true) fun _ event => counts event.request.sent),
    (
      "open",
      {
        (fallible path
            fun trace _ file => ltb file 0x80000000 && !is_open file false trace) with
          accepts := all (any (eqb 0))
      }
    ),
    ("close", fallible one_number fun _ _ => eqb 0),
    ("exit_group", { (fallible one_number fun _ _ _ => false) with exits := true })
  ]

def linux (name : String) : Option SystemCall :=
  (find (fun row => same_name row.1 name) rows).map (·.2)

end Tests.Machine.Linux
