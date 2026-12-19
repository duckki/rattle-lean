-- Ported from rattle/logic/semantics/memory/tests/src/Blocks.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Memory.Blocks
open Rattle.Language Rattle.Memory Rattle.Memory.Result

def after (o : MemoryOp) (choice : MemoryChoice o) (before : Result Memory) :=
  before >>= perform_memory x86_64 o choice >>= fun result => done result.2

def x := pointer_into 0 64

def two_locals :=
  after (.store x 8 8 (number_bytes .little_endian 8 7 .no_provenance)) ()
    (after (.allocate_stack 8 8) (72 : Nat)
      (after (.allocate_stack 8 8) (64 : Nat) (done [])))

def read (p : Pointer) (size : Nat) (m : Result Memory) :=
  m
  >>= perform_memory x86_64 (.load p size size) ()
  >>= fun result =>
        done (read_number .little_endian size result.1)

def page (i : Nat) := pointer_into 0 (4096 * (i + 1))

def with_a_hole :=
  after (.unmap_pages (page 1) 4096) () (after (.map_pages 12288) (some 4096) (done []))

def cast (address : Nat) (m : Result Memory) :=
  m >>= perform_memory x86_64 (.find_exposed address) () >>= fun r => done r.1.provenance

-- case reading_back
#guard
  match read x 8 two_locals with
  | .done (some 7) => true
  | _ => false
-- case uninitialized_bytes_are_no_number
#guard
  match read (pointer_into 1 72) 8 two_locals with
  | .done none => true
  | _ => false
-- case a_pointer_stays_in_its_block
#guard
  match read { x with address := 72 } 8 two_locals with
  | .undefined => true
  | _ => false
-- case misaligned
#guard
  match read { x with address := 66 } 4 two_locals with
  | .undefined => true
  | _ => false
-- case use_after_free
#guard
  match read x 8
          (after (.allocate_stack 8 8) (64 : Nat)
            (after (.free_stack x 8) () two_locals)) with
  | .undefined => true
  | _ => false
-- case a_local_cannot_be_unmapped
#guard
  match after (.unmap_pages x 8) () two_locals with
  | .undefined => true
  | _ => false
-- case the_rest_stays_mapped
#guard
  match read (page 2) 8 with_a_hole with
  | .done (some 0) => true
  | _ => false
-- case the_hole_faults
#guard
  match read (page 1) 8 with_a_hole with
  | .undefined => true
  | _ => false
-- case a_new_block_may_go_there
#guard
  match read (pointer_into 1 8192) 8 (after (.map_pages 8) (some 8192) with_a_hole) with
  | .done (some 0) => true
  | _ => false
-- case half_a_page_cannot_go
#guard
  match after (.unmap_pages (page 0) 2048) () with_a_hole with
  | .undefined => true
  | _ => false
-- case blocks_cannot_overlap
#guard
  match after (.allocate_stack 8 4) (68 : Nat) two_locals with
  | .impossible => true
  | _ => false
-- case a_cast_finds_an_exposed_block
#guard
  match cast 68 (after (.expose x) () two_locals) with
  | .done (.to_block 0) => true
  | _ => false
-- case but_no_other
#guard
  match cast 68 two_locals with
  | .done .no_provenance => true
  | _ => false
-- case nor_one_that_it_is_just_past
#guard
  match cast 72 (after (.expose x) () two_locals) with
  | .done .no_provenance => true
  | _ => false
end Tests.Memory.Blocks
