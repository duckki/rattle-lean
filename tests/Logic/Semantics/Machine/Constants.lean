-- Ported from rattle/logic/semantics/machine/tests/src/Constants.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build

namespace Tests.Machine.Constants
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)

def with_constant : (parameter_count : Nat) → ImplConstant → Impl :=
  fun count it =>
    {
      trait := 0, generics := over count [], parts := [], constants := [it], methods := []
    }

def holding : (id n : Nat) → Static :=
  fun id n =>
    {
      id := id,
      terms := [],
      type := .usize,
      initial := .scalar_constant .usize n,
      writable := false
    }

-- Terms 1 to 3 are the witnesses for `u8`, `u16` and `W<u16>`, and local 0 is the last one's table.
-- Term 5 is the witness for `[u8; 5]`.
def reading : GenericArg → (trait : Nat) → Program :=
  fun witness trait =>
    let plain :=
      program x86_64 []
        [generic_fn
          (over 0
            [
              .type_term .unit,
              .impl_term 0 [],
              .impl_term 1 [],
              .impl_term 2 [0, 2],
              .const_term 5,
              .impl_term 3 [4]
            ])
          [] .usize [.non_null, .usize]
          fun p n =>
            p ≔ .table_pointer 3
            ⨾ .read_constant n witness trait 0
            ⨾ .return (.copy n)
            ⨾ .skip];
    {
      plain with
        statics := [holding 0 7, holding 1 9],
        declarations :=
          {
            plain.declarations with
              impls :=
                fun i =>
                  [
                    with_constant 0 (.in_static 0),
                    with_constant 0 (.in_static 1),
                    with_constant 2 (.forwarded 1 0 0),
                    with_constant 1 (.const_parameter 0)
                  ][i]?
          }
    }

-- case a_plain_constant
#guard Ends (reading (.known 1) 0) [] (.returned (number 7))
-- case a_forwarded_one
#guard Ends (reading (.known 3) 0) [] (.returned (number 9))
-- case through_a_dyn
#guard Ends (reading (.from_table (.copy 0)) 0) [] (.returned (number 9))
-- case a_const_parameter
#guard Ends (reading (.known 5) 0) [] (.returned (number 5))
-- case another_trait_faults
#guard Ends (reading (.known 1) 1) [] .faulted

def nested : Nat → Concrete
  | 0 => .witness_of 1 .no_args
  | depth + 1 => .witness_of 2 (to_args [.scalar .unit, nested depth])

-- case forwarding_has_no_depth_limit
#guard
  Denotation.constant_of (reading (.known 1) 0).declarations (nested 200) 0 0
  matches some (.by_static 1)

end Tests.Machine.Constants
