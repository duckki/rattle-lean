-- Ported from rattle/logic/semantics/machine/tests/src/Fairness.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Linux

namespace Tests.Machine.Fairness
open Rattle Rattle.Machine Rattle.Denotation Tests.Machine.Linux

def close_may_hang := in_calls fun name _ => same_name name "close"
def returning : Thread := .at_node (.ret .unit) []

def about_to_close : Thread :=
  .at_node
    (.op (.inl (.system_call "close" [.int .u64 (.pos 3)])) fun _ => Trees.pure .unit) []

def awaiting (name : String) : Thread :=
  let it : OpenCall := ⟨fallible one_number (fun _ _ _ => true), ⟨name,[3],[]⟩, []⟩
  .at_node (.op (.inl (.on_world (.await_reply it))) fun _ => Trees.pure .unit) []

def seven_threads : State :=
  let sleepers : List Sleeper := [⟨4,64,false⟩, ⟨5,64,true⟩]
  .running
    [
      returning,
      returning,
      awaiting "close",
      awaiting "open",
      awaiting "open",
      awaiting "close",
      about_to_close
    ]
    ⟨[],empty_history,sleepers,[]⟩

-- case who_is_runnable
#guard
  [0,1,2,3,4,5,6,7].map (is_runnable close_may_hang seven_threads)
  == [true,false,false,true,false,true,true,false]
end Tests.Machine.Fairness
