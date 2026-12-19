-- Finite observations of rattle/logic/semantics/trees/tests/src/Asking.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Trees.Asking
open Rattle.Trees

abbrev Ask : Signature := ⟨Unit, fun _ => Nat⟩
def add_one (n : Nat) : Tree Ask Nat := Rattle.Trees.pure (n + 1)

def answer (n : Nat) : Option Nat := do
  let .op _ next := root (trigger (E := Ask) () >>= add_one) | none
  let .ret result := root (next n) | none
  some result

-- sample an_operation_has_a_child_for_each_answer
#guard [0, 1, 42, 2 ^ 64].all fun n => answer n == some (n + 1)
-- case nothing_follows_a_fault
#guard
  match root (node .fault >>= add_one) with
  | .fault => true
  | _ => false
end Tests.Trees.Asking
