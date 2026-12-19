-- Ported from rattle/logic/semantics/machine/tests/src/Pointers.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Build
import Logic.Semantics.Language.Layouts

namespace Tests.Machine.Pointers
open Rattle Rattle.Language Rattle.Machine Tests.Machine.Build
open Rattle.Denotation (Program)
open Tests.Language.Layouts
open Rattle.Integers (negative)

-- Keeps a flag in a pointer's low bit, which needs only strict provenance.
def tagging : (mask : Nat) → Language.Function :=
  fun mask =>
    fn [] long [.non_null, .raw_pointer, .usize, long]
      fun x tagged address result =>
        .with_storage x long
          (.store («at» x long) (.constant long 42)
            ⨾ address ≔ .intrinsic .addr [.copy x]
            ⨾ address ≔ .binary .bit_or .usize (.copy address) (word 1)
            ⨾ tagged ≔ .intrinsic .with_addr [.copy x, .copy address]
            ⨾ address ≔ .intrinsic .addr [.copy tagged]
            ⨾ address ≔ .binary .bit_xor .usize (.copy address) (word mask)
            ⨾ tagged ≔ .intrinsic .with_addr [.copy tagged, .copy address]
            ⨾ result ≔ .load («at» tagged long)
            ⨾ .return (.copy result)
            ⨾ .skip)
        ⨾ .skip

-- case pointer_tagging
#guard
  [x86_64, narrow, reversed].all
    fun target => Ends (program target [] [tagging 1]) [] (.returned (number 42))
-- case tag_left_on_faults
#guard Ends (program x86_64 [] [tagging 0]) [] .faulted

-- struct Node { value: u64, links: usize }, where `links` is the xor of the neighbors' addresses.
def node : TypeDefinition :=
  structType [long, .usize]

-- Builds the list 1, 2, 3 and reads its digits in order.
def xor_list : (to_address : Intrinsic) → Language.Function :=
  fun to_address =>
    fn [] long
      [.non_null, .raw_pointer, .usize, .usize, .usize, .usize, .named 0, long, long]
      fun nodes p a b c links item digit total =>
        let slot :=
          fun (index : Nat) =>
            Place.element_of («at» nodes (.array (.named 0) 3)) (word index);
        .with_storage nodes (.array (.named 0) 3)
          (p ≔ .address_of (slot 0)
            ⨾ a ≔ .intrinsic to_address [.copy p]
            ⨾ p ≔ .address_of (slot 1)
            ⨾ b ≔ .intrinsic to_address [.copy p]
            ⨾ p ≔ .address_of (slot 2)
            ⨾ c ≔ .intrinsic to_address [.copy p]
            ⨾ links ≔ .binary .bit_xor .usize (.copy a) (.copy c)
            ⨾ item ≔ .construct (.named 0) 0 [.constant long 1, .copy b]
            ⨾ .store (slot 0) (.copy item)
            ⨾ item ≔ .construct (.named 0) 0 [.constant long 2, .copy links]
            ⨾ .store (slot 1) (.copy item)
            ⨾ item ≔ .construct (.named 0) 0 [.constant long 3, .copy b]
            ⨾ .store (slot 2) (.copy item)
            ⨾ b ≔ .operand (word 0)
            ⨾ total ≔ .operand (.constant long 0)
            ⨾ .loop
                (.switch (.copy a)
                    (.arm [0] (.return (.copy total) ⨾ .skip) (.otherwise .skip))
                  ⨾ p ≔ .intrinsic .with_exposed_provenance [.copy a]
                  ⨾ digit ≔ .load (.field_of («at» p (.named 0)) 0 0)
                  ⨾ links ≔ .load (.field_of («at» p (.named 0)) 0 1)
                  ⨾ total ≔ .binary (.mul .strict) long (.copy total) (.constant long 10)
                  ⨾ total ≔ .binary (.add .strict) long (.copy total) (.copy digit)
                  ⨾ c ≔ .binary .bit_xor .usize (.copy links) (.copy b)
                  ⨾ b ≔ copy_of a
                  ⨾ a ≔ copy_of c
                  ⨾ .skip)
            ⨾ .skip)
        ⨾ .skip

-- case exposed_xor_list
#guard
  [x86_64, narrow, reversed].all
    fun target =>
      Ends (program target [node] [xor_list .expose_provenance]) []
        (.returned (number 123))
-- case unexposed_xor_list_faults
#guard Ends (program x86_64 [node] [xor_list .addr]) [] .faulted

-- Frees a page and maps another, which lands at the same address. Then it reads through one of the
-- two pointers.
def reuse : Language.Function :=
  fn [.bool] long [.raw_pointer, .raw_pointer, .unit, .usize, .usize, .bool, long]
    fun stale old new freed a b same result =>
      old ≔ .intrinsic .map_pages [word 4096]
      ⨾ freed ≔ .intrinsic .unmap_pages [.copy old, word 4096]
      ⨾ new ≔ .intrinsic .map_pages [word 4096]
      ⨾ a ≔ .intrinsic .addr [.copy old]
      ⨾ b ≔ .intrinsic .addr [.copy new]
      ⨾ same ≔ .binary .eq .usize (.copy a) (.copy b)
      ⨾ Statement.cond (.copy same) .skip (.abort .user_abort ⨾ .skip)
      ⨾ Statement.cond (.copy stale) (result ≔ .load («at» old long) ⨾ .skip)
          (result ≔ .load («at» new long) ⨾ .skip)
      ⨾ .return (.copy result)
      ⨾ .skip

-- case use_after_free_faults
#guard Ends (program x86_64 [] [reuse]) [.bool true] .faulted
-- case new_page_is_zero
#guard Ends (program x86_64 [] [reuse]) [.bool false] (.returned (number 0))

-- Stores 7 in a mapping, grows it, and reads through one of its two pointers.
def remapping : (is_stale : Bool) → Program :=
  fun is_stale =>
    program x86_64 []
      [fn [] long [.raw_pointer, .raw_pointer, long]
        fun old new result =>
          old ≔ .intrinsic .map_pages [word 16]
          ⨾ .store («at» old long) (.constant long 7)
          ⨾ new ≔ .intrinsic .remap_pages [.copy old, word 16, word 24]
          ⨾ result ≔ .load («at» (cond is_stale old new) long)
          ⨾ .return (.copy result)
          ⨾ .skip]

-- case a_remap_keeps_its_bytes
#guard Ends (remapping false) [] (.returned (number 7))
-- case use_after_remap_faults
#guard Ends (remapping true) [] .faulted
-- case use_after_scope_faults
#guard
  Ends
    (program x86_64 []
      [fn [] long [.non_null, long]
        fun x result =>
          .with_storage x long (.store («at» x long) (.constant long 1) ⨾ .skip)
          ⨾ result ≔ .load («at» x long)
          ⨾ .return (.copy result)
          ⨾ .skip])
    [] .faulted

-- Stores a value in eight bytes of storage, and loads a type from some offset into it.
def reinterpret : Ty → (bits index : Nat) → Ty → Program :=
  fun «from» bits index to =>
    program x86_64 []
      [fn [] to [.non_null, .usize, to]
        fun x address result =>
          .with_storage x long
            (.store («at» x «from») (.constant «from» bits)
              ⨾ address ≔ .intrinsic .addr [.copy x]
              ⨾ address ≔ .binary (.add .strict) .usize (.copy address) (word index)
              ⨾ x ≔ .intrinsic .with_addr [.copy x, .copy address]
              ⨾ result ≔ .load («at» x to)
              ⨾ .return (.copy result)
              ⨾ .skip)
          ⨾ .skip]

-- case little_endian
#guard
  Ends (reinterpret long 0xff0201 2 (.int .i8)) [] (.returned (.int .i8 (negative 1)))
-- case uninitialized_faults
#guard Ends (reinterpret (.int .u8) 1 0 long) [] .faulted
-- case out_of_bounds_faults
#guard
  Ends
    (program x86_64 []
      [fn [] long [.raw_pointer, long]
        fun page result =>
          page ≔ .intrinsic .map_pages [word 8]
          ⨾ result ≔ .load (.element_of («at» page (.array long 2)) (word 1))
          ⨾ .abort .user_abort
          ⨾ .skip])
    [] .faulted
-- case misaligned_faults
#guard Ends (reinterpret long 1 1 (.int .u16)) [] .faulted
-- case invalid_bool_faults
#guard Ends (reinterpret long 2 0 .bool) [] .faulted

-- Loads a stored pointer at some type, stores that back, and then uses the pointer.
def copied_as : Ty → Program :=
  fun ty =>
    program x86_64 []
      [fn [] long [.non_null, .non_null, ty, long]
        fun x slot bits result =>
          .with_storage x long
            (.with_storage slot .non_null
                (.store («at» x long) (.constant long 7)
                  ⨾ .store («at» slot .non_null) (.copy x)
                  ⨾ bits ≔ .load («at» slot ty)
                  ⨾ .store («at» slot ty) (.copy bits)
                  ⨾ x ≔ .load («at» slot .non_null)
                  ⨾ result ≔ .load («at» x long)
                  ⨾ .return (.copy result)
                  ⨾ .skip)
              ⨾ .skip)
          ⨾ .skip]

-- case memory_keeps_provenance
#guard Ends (copied_as .raw_pointer) [] (.returned (number 7))
-- case untyped_copies_keep_provenance
#guard Ends (copied_as (.array (.maybe_uninit (.int .u8)) 8)) [] (.returned (number 7))
-- case integers_lose_provenance
#guard Ends (copied_as .usize) [] .faulted

-- Replaces a stored pointer's last byte by the same number from a pointer to another block.
def spliced : Language.Function :=
  let any_byte := Ty.maybe_uninit (.int .u8);
  fn [] long [.non_null, .non_null, any_byte, long]
    fun x slot piece result =>
      let last := Place.element_of («at» slot (.array any_byte 8)) (word 7);
      .with_storage x long
        (.with_storage slot .non_null
            (.store («at» x long) (.constant long 7)
              ⨾ .store («at» slot .non_null) (.copy slot)
              ⨾ piece ≔ .load last
              ⨾ .store («at» slot .non_null) (.copy x)
              ⨾ .store last (.copy piece)
              ⨾ x ≔ .load («at» slot .non_null)
              ⨾ result ≔ .load («at» x long)
              ⨾ .return (.copy result)
              ⨾ .skip)
          ⨾ .skip)
      ⨾ .skip

-- case spliced_pointer_faults
#guard Ends (program x86_64 [] [spliced]) [] .faulted

-- Moves one pointer back by 3 bytes, and measures it from its old place or from another block.
def measuring : (other_block : Bool) → Program :=
  fun other_block =>
    program x86_64 []
      [fn [] .isize [.raw_pointer, .raw_pointer, .raw_pointer, .isize]
        fun first second moved n =>
          first ≔ .intrinsic .map_pages [word 8]
          ⨾ second ≔ .intrinsic .map_pages [word 8]
          ⨾ n ≔ .unary .neg .isize (.constant .isize 3)
          ⨾ moved ≔ .intrinsic .offset [.copy first, .copy n]
          ⨾ n ≔ .intrinsic .distance [.copy moved, .copy (cond other_block second first)]
          ⨾ .return (.copy n)
          ⨾ .skip]

-- case an_offset_is_a_distance
#guard Ends (measuring false) [] (.returned (.int .i64 (negative 3)))
-- case two_blocks_have_none
#guard Ends (measuring true) [] .faulted

end Tests.Machine.Pointers
