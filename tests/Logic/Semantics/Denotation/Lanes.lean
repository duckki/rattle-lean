-- Ported from rattle/logic/semantics/denotation/tests/src/Lanes.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Language.Layouts

namespace Tests.Denotation.Lanes
open Rattle Rattle.Language Rattle.Denotation
open Tests.Language.Layouts

-- Conditions of the operations on vectors, each with a case on both sides.
def plain : Context := ⟨declarations x86_64, []⟩

def ones (ty : IntTy) (count : Nat) : Value :=
  .aggregate (.simd_of (.scalar (.int ty)) count) 0
    (to_values (Language.repeat count (.int ty (.pos 1))))

def vectors (i : Local) : Option Value :=
  [ones .u8 2, ones .u16 2, ones .u8 64, ones .u8 128][i]?

def lanes (ty : Ty) (operation : VectorOp) : List (Option Action) :=
  match plan_for plain vectors ty 0 operation with
  | some plan => plan.lanes
  | none => [none]

def is_defined (ty : Ty) (operation : VectorOp) : Bool :=
  all is_some (lanes ty operation)

-- case a_mask_of_bits_is_unsigned
#guard
  ([IntTy.u8, .i8].map
    fun ty =>
      is_active plain vectors .unit 0 (.set_bits (.constant (.int ty) 1)) 2 0)
  == [some true, none]
-- case a_shuffle_has_an_index_a_lane_and_one_type
#guard
  [
    VectorOp.shuffle (.copy 0) (.copy 0) [0, 3],
    .shuffle (.copy 0) (.copy 0) [0, 1, 2],
    .shuffle (.copy 0) (.copy 1) [0, 1]
  ].map
    (is_defined (.simd (.int .u8) 2))
  == [true, false, false]
-- case a_bitmask_has_64_bits
#guard
  ([2, 3].map fun i => is_defined (.int .u64) (.to_bitmask (.copy i))) == [true, false]
-- case stored_nans_get_bits
#guard
  let all_lanes := Mask.first_lanes (.constant (.int .u8) 2)
  [
    VectorOp.masked_store all_lanes (.copy 0) (.copy 1),
    .scatter all_lanes (.copy 0) (.copy 1)
  ].map
    becomes_bytes
  == [some (.copy 1), some (.copy 1)]

def alignment : Option Action → Nat
  | some (.op (.inl (.on_world (.plain (.load _ _ align)))) _) => align
  | _ => 0

-- case a_lane_is_aligned_as_its_scalar
#guard
  (lanes (.simd (.int .u16) 2)
    (.masked_load (.first_lanes (.constant (.int .u8) 2)) (.constant .raw_pointer 8)
      (.copy 1))).map
    alignment
  == [2, 2]

end Tests.Denotation.Lanes
