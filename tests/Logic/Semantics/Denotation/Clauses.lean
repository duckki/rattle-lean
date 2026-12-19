-- Ported from rattle/logic/semantics/denotation/tests/src/Clauses.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Denotation.Trees

namespace Tests.Denotation.Clauses
open Rattle.Language Rattle.Denotation
open Tests.Language.Layouts Tests.Denotation.Trees

-- Single clauses that no whole function here reaches.
def plain : Context :=
  ⟨{ declarations x86_64 with impls := fun i => impls[i]? }, []⟩

def «at» (address : Nat) (provenance : Provenance) : Value := .ptr ⟨address, provenance⟩

-- case a_moved_table_has_no_witness
#guard as_witness («at» 9 (.to_table 8 (nested 0))) == none
-- case a_moved_c_pointer_calls_nothing
#guard as_c_callee («at» 9 (.to_c_function 8 0)) == none
-- case a_part_keeps_its_alignment
#guard
  let whole := Place.deref (.copy 0) (.int .u32)
  ([Place.field_of whole 0 0, .further whole (.copy 1)].map
    fun place => needed_align place 4)
  == [4, 4]
-- case an_operand_has_the_operators_type
#guard
  (evaluate plain (fun _ => none)
    (.unary .not (.int .u16) (.constant (.int .u8) 1))).isNone
-- case a_result_has_its_type
#guard returned_value plain (.int .u8) (.returning (.bool true)) == none
-- kernel leaving_a_loops_body_goes_round
example (locals : Locals) : after_iteration (.exiting 0 locals) = .inl locals := rfl

def chooses : Option Action → Bool
  | some (.choose _ _) => true
  | _ => false

-- case a_nan_gets_any_bits
#guard
  chooses
    (intrinsic_action plain (.transmute (.maybe_nan .binary32) (.int .u32))
      [.maybe_nan .binary32 none])

-- What a witness doesn't declare faults. Only what is too deep aborts.
-- case an_undeclared_part
#guard
  part_too_deep plain (fun _ => some («at» 8 (.to_table 8 (nested 0))))
    (.table_part (.copy 0) 5)
  == false

def declares (impl index : Nat) : Bool :=
  match impls[impl]? with
  | some it => declares_method (.witness_of impl .no_args) 1 index it
  | none => false

-- case an_undeclared_method
#guard [declares 2 0, declares 2 1, declares 3 0] == [true, false, false]

end Tests.Denotation.Clauses
