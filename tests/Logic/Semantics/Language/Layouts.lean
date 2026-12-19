-- Ported from rattle/logic/semantics/language/tests/src/{Layouts,Targets}.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Language.Layouts
open Rattle.Language

def narrow : Target :=
  {
    x86_64 with
      pointer_size := .bits32,
      pointer_align := 4,
      int_max_align := 4,
      are_powers := ⟨2,2,rfl,rfl⟩,
      max_atomic_size := 4
  }

def reversed : Target :=
  {
    x86_64 with
      endianness := .big_endian,
      pointer_align := 2,
      are_powers := ⟨1,4,rfl,rfl⟩,
      has_fetch := fun _ _ => true
  }

def enumType (variants : List (List Ty)) : TypeDefinition :=
  ⟨⟨0, []⟩, variants, default_repr, false⟩

def structType (fields : List Ty) := enumType [fields]

def types : List TypeDefinition :=
  [
    enumType [[.int .u8, .int .u64, .int .u16]],
    enumType [[], [.non_null]],
    enumType [[], [.raw_pointer]],
    enumType [[], [.bool]],
    enumType [[], [.named 3]],
    enumType [[], [.named 1]],
    enumType [[.int .u32], [.int .u64, .non_null]],
    enumType [],
    enumType [[.named 8]],
    { enumType [[.bool]] with hides_niche := true },
    enumType [[], [.named 9]]
  ]

def declarations (t : Target) : Declarations :=
  ⟨t, ⟨128⟩, fun i => types[i]?, fun _ => none, 0, fun _ => none⟩

def measure (t : Target) (ty : Ty) : Option (Nat × Nat) := do
  let l ← layout_of (declarations t) (← concrete_type t [] ty)
  return (l.size, l.align)

def bytes_of_258 (t : Target) : Option (List Nat) := do
  let b ← (int_layout t .u16).encode 0 (.int .u16 (.pos 258))
  traverse byte_number (to_list 2 b)

-- case byte_order
#guard bytes_of_258 x86_64 == some [2,1] && bytes_of_258 reversed == some [1,2]

def encodePair : Option Nat := do
  let pair := Concrete.array_of (.scalar (.maybe_nan .binary32)) 2
  let value :=
    Value.aggregate pair 0
      (to_values [.maybe_nan .binary32 none, .maybe_nan .binary32 none])
  let l ← layout_of (declarations x86_64) pair
  read_digits 8 (← l.encode 0xffc000027f800001 value)

-- case each_nan_gets_its_own_bits
#guard encodePair == some 0xffc000027f800001
-- sample a_small_constant_needs_no_target
#guard
  [narrow, reversed, x86_64].all
    fun t =>
      instantiate (declarations t) ⟨0,[.const_term 16]⟩ [] == some [some (.a_const 16)]

def spliced (other : Nat) :=
  let ptr := fun id => digits 64 (.to_function 64 ⟨id, []⟩)
  read_provenance 8 (overwrite (range 0 4) (ptr 1) (ptr other))

-- case two_functions_do_not_mix
#guard spliced 2 == .no_provenance
-- case an_empty_array_of_never_has_a_value
#guard
  (layout_of (declarations x86_64) (.array_of (.instance_of 7 .no_args) 0)).map
    (·.inhabited)
  == some true
-- case arguments_are_counted
#guard instantiate (declarations x86_64) ⟨1, []⟩ [] == none
-- case fields_are_padded
#guard measure x86_64 (.named 0) == some (24, 8)
-- case null_is_a_niche
#guard measure x86_64 (.named 1) == some (8, 8)
-- case words_can_be_32_bits
#guard measure narrow (.named 1) == some (4, 4)
-- case integers_can_be_less_aligned
#guard measure narrow (.named 0) == some (16, 4)
-- case so_can_pointers
#guard measure reversed (.named 1) == some (8, 2)
-- case raw_pointers_need_a_tag
#guard measure x86_64 (.named 2) == some (16, 8)
-- case niches_nest
#guard measure x86_64 (.named 4) == some (1, 1)
-- case niches_run_out
#guard measure x86_64 (.named 5) == some (16, 8)
-- case fields_fit_beside_a_niche
#guard measure x86_64 (.named 6) == some (16, 8)
-- case empty_enums_take_no_room
#guard measure x86_64 (.named 7) == some (0, 1)
-- case arrays_repeat
#guard measure x86_64 (.array (.named 0) 3) == some (72, 8)
-- case empty_arrays_are_aligned
#guard measure x86_64 (.array (.int .u64) 0) == some (0, 8)
-- case a_vector_is_aligned_to_its_size
#guard measure x86_64 (.simd (.int .u32) 16) == some (64, 64)
-- case however_many_lanes_it_has
#guard measure x86_64 (.simd (.int .u8) 8192) == some (8192, 8192)
-- case its_count_is_a_power_of_two
#guard measure x86_64 (.simd (.int .u32) 3) == none
-- case its_lanes_are_scalars
#guard measure x86_64 (.simd (.named 0) 2) == none
-- case maybe_uninit_keeps_alignment
#guard measure x86_64 (.maybe_uninit (.int .u64)) == some (8, 8)
-- case cells_hide_niches
#guard measure x86_64 (.named 10) == some (2, 1)
-- case infinite_types_have_no_layout
#guard measure x86_64 (.named 8) == none
end Tests.Language.Layouts
