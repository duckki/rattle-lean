-- Ported from rattle/logic/semantics/language/tests/src/Enums.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Language.Layouts

namespace Tests.Language.Enums
open Rattle.Language Rattle.Integers Tests.Language.Layouts

def items (ds : List TypeDefinition) :=
  { declarations x86_64 with types := fun i => ds[i]? }

def size (ds : List TypeDefinition) :=
  (layout_of (items ds) (.instance_of 0 .no_args)).map (·.size)

def tags (ds : List TypeDefinition) :=
  (shape_of (items ds) (.instance_of 0 .no_args)).map
    fun s => ((s.tag.start,s.tag.size), s.tags)

def offsets (ds : List TypeDefinition) :=
  (shape_of (items ds) (.instance_of 0 .no_args)).map
    fun s =>
      s.variants.map (fun fs => fs.map (·.offset))

def asking (repr : Rattle.Language.Repr) (d : TypeDefinition) := { d with repr }
def structType (fields : List Ty) := enumType [fields]

-- case a_tag_grows_over_padding
#guard tags [enumType [[], [.int .u32]]] == some ((0,4),[some 0,some 1])
-- case a_bools_niche_starts_at_2
#guard tags [enumType [[], [.bool], []]] == some ((0,1),[some 2,none,some 4])
-- case an_option_of_a_bool_takes_2
#guard tags [enumType [[], [.bool]]] == some ((0,1),[some 2,none])
-- case an_aligned_nothing_is_present
#guard size [enumType [[], [.named 1,.array (.int .u64) 0]], enumType []] == some 8
-- case a_small_variant_goes_after_the_niche
#guard offsets [enumType [[.non_null,.int .u64], [.int .u64]]] == some [[0,8],[8]]
-- case a_variant_with_no_values_needs_no_tag
#guard size [enumType [[], [.named 1]], enumType []] == some 0
-- case but_keeps_its_room
#guard size [enumType [[], [.int .u32,.named 1]], enumType []] == some 8
-- case discriminants_are_the_tags
#guard
  tags
    [asking { default_repr with discriminants := [negative 1, .pos 200] }
      (enumType [[],[]])]
  == some ((0,2),[some 65535, some 200])
-- case an_order_keeps_the_numbers
#guard
  offsets
    [asking { default_repr with orders := [[1,2,0]] }
      (structType [.int .u8,.int .u64,.int .u16])]
  == some [[10,0,8]]
-- case equal_discriminants_have_no_layout
#guard
  size [asking { default_repr with discriminants := [.pos 1,.pos 1] } (enumType [[],[]])]
  == none
-- The kernel can project the size without constructing 2^63 fields.
-- kernel the_largest_type
example : size [structType [.array (.int .u8) (2 ^ 63 - 1)]] = some (2 ^ 63 - 1) := by rfl
-- kernel one_byte_more
example : size [structType [.array (.int .u8) (2 ^ 63)]] = none := by rfl
-- case an_asked_tag_is_not_widened
#guard
  tags [asking { default_repr with tag := some .u8 } (enumType [[],[.non_null]])]
  == some ((0,1),[some 0,some 1])
-- case extra_alignment
#guard size [asking { default_repr with align := 64 } (structType [.int .u8])] == some 64
-- case a_nonzero_numbers_niche
#guard
  tags [
    enumType [[], [.named 1]],
    asking { default_repr with valid := some (1,65535) } (structType [.int .u16])
  ]
  == some ((0,2), [some 0,none])
-- case zero_is_no_such_number
#guard
  ((layout_of
      (items [asking { default_repr with valid := some (1,255) } (structType [.int .u8])])
      (.instance_of 0 .no_args)).bind
    fun l => l.decode (fun _ => .byte 0 .no_provenance))
  == none
-- case a_range_needs_one_integer
#guard
  size
    [asking { default_repr with valid := some (1,9) } (structType [.array (.int .u8) 4])]
  == none
-- case an_alignment_is_a_power_of_two
#guard size [asking { default_repr with align := 3 } (structType [.int .u8])] == none

def can_align (t : Target) (n : Nat) :=
  let empty := asking { default_repr with align := 2 ^ n } (structType [])
  (layout_of { items [empty] with target := t } (.instance_of 0 .no_args)).isSome

-- case and_fits_an_isize
#guard
  [30,31].map (can_align narrow) == [true,false]
  && [31,62,63].map (can_align x86_64) == [true,true,false]

def nests_within (depth : Nat) :=
  let ds := items [structType [.named 1],structType [.int .u8]]
  (layout_of { ds with limits := { ds.limits with max_type_depth := depth } }
    (.instance_of 0 .no_args)).isSome

-- case nesting_takes_depth
#guard [1,2].map nests_within == [false,true]
-- case a_discriminant_fits_its_tag
#guard
  size
    [asking { default_repr with tag := some .u8, discriminants := [.pos 300] }
      (enumType [[]])]
  == none

end Tests.Language.Enums
