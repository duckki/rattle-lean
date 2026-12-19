-- Ported from rattle/logic/semantics/machine/tests/src/Remapping.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Logic.Semantics.Machine.Races

namespace Tests.Machine.Remapping
open Rattle Rattle.Language Rattle.Denotation Rattle.Machine Rattle.Memory
open Tests.Machine.Races (doing)

abbrev Act := World → Result World

def in_turn : List Act → Act
  | [], w => .done w
  | first :: rest, w => first w >>= in_turn rest

def old := pointer_into 0
def new := pointer_into 1

def writes (p : Pointer) :=
  doing (.plain (.store p 4 4 (number_bytes .little_endian 4 7 .no_provenance))) ()

def reads (p : Pointer) := doing (.plain (.load p 4 4)) ()

def holds (n : Nat) (p : Pointer) : Act :=
  fun w => do
    let found ← perform x86_64 0 (.plain (.load p 4 4)) () w
    let held ← required (read_number .little_endian 4 found.1)
    require (eqb held n)
    .done found.2

def stores (n : Nat) (p : Pointer) :=
  doing
    (.atomic .acquire_release
      (.atomic_store (number_bytes .little_endian 4 n .no_provenance)) p 4)
    (0 : Nat)

def loads (p : Pointer) : Nat → Nat → Act :=
  doing (.atomic .acquire_release .atomic_load p 4)

def remaps (p : Pointer) (size new_size to : Nat) : Act :=
  doing (.remap_pages p size new_size) (some to) 0

def grows := remaps (old 8192) 8200 16384

def syncs («from» to : Nat) : Act := in_turn [doing .fence () «from», doing .fence () to]

inductive Verdict where
  | ok
  | faults
  | never
deriving BEq

-- Both threads have seen the first mapping, and nothing since.
def tried (acts : List Act) : Verdict :=
  match in_turn
          (doing (.plain (.map_pages 8200)) (some 8192) 0
            :: writes (old 8192) 0
            :: syncs 0 1
            :: acts)
          ⟨[], empty_history, [], []⟩ with
  | .done _ => .ok
  | .undefined => .faults
  | .impossible => .never

def sends : Act :=
  fun w =>
    send_buffers x86_64 1 (fun _ => 0) [⟨old 8192, 4⟩] w >>= fun it => .done it.2

def fills : Act := fill_buffers x86_64 1 [⟨old 8192, 4⟩] [[1]]

def others : List Act :=
  [
    reads (old 8192) 1,
    writes (old 8192) 1,
    loads (old 8192) 0 1,
    stores 1 (old 8192) 1,
    doing (.wait (old 8192) 7 false) (0 : Nat) 1,
    sends,
    fills
  ]

-- case races_with_earlier
#guard (others.map fun it => tried [it, grows 8192]) == others.map (fun _ => .faults)
-- case races_with_later
#guard (others.map fun it => tried [grows 8192, it]) == others.map (fun _ => .faults)
-- case not_once_seen
#guard
  (others.map fun it => tried [it, syncs 1 0, grows 8192]) == others.map (fun _ => .ok)

def follows (p : Pointer) : Act :=
  fun w => do
    let found ← perform x86_64 0 (.plain (.load p 8 8)) () w
    let address ← required (read_number .little_endian 8 found.1)
    reads ⟨address, read_provenance 8 found.1⟩ 0 found.2

def points_to (block address : Nat) : Act :=
  doing
    (.plain
      (.store (old 8200) 8 8 (number_bytes .little_endian 8 address (.to_block block))))
    () 0

def casts : Act :=
  fun w =>
    perform x86_64 0 (.plain (.find_exposed 8192)) () w >>= fun it => reads it.1 0 it.2

def quiet : Act := fun w => require (eqb w.trace.length 0) >>= fun _ => .done w

-- case new_block_must_be_published
#guard
  [
    tried [grows 8192, loads (new 8192) 0 1],
    tried [grows 8192, reads (new 24000) 1],
    tried [grows 8192, syncs 0 1, loads (new 8192) 0 1],
    tried [grows 65536, doing (.wake 8192 none) (fun _ => 0) 1]
  ]
  == [.faults, .faults, .ok, .ok]
-- case no_stale_reads
#guard
  [
    tried [stores 1 (old 8192) 0, loads (old 8192) 1 1],
    tried [stores 1 (old 8192) 0, grows 8192, syncs 0 1, loads (new 8192) 1 1],
    tried
      [
        stores 1 (old 8192) 0,
        stores 2 (old 8192) 1,
        syncs 1 0,
        grows 8192,
        holds 2 (new 8192)
      ]
  ]
  == [.ok, .never, .ok]
-- case old_pointers_die
#guard
  [
    tried [grows 8192, reads (old 8192) 0],
    tried [points_to 0 8192, follows (old 8200)],
    tried [points_to 0 8192, grows 8192, follows (new 8200)],
    tried
      [
        doing (.plain (.map_pages 8)) (some 4096) 0,
        points_to 1 4096,
        grows 8192,
        follows (pointer_into 2 8200)
      ],
    tried [doing (.plain (.expose (old 8192))) () 0, casts],
    tried [doing (.plain (.expose (old 8192))) () 0, grows 8192, casts]
  ]
  == [.faults, .ok, .faults, .ok, .ok, .faults]
-- case keeps_its_bytes
#guard
  [tried [grows 8192, holds 7 (new 8192)], tried [grows 65536, holds 7 (new 65536)]]
  == [.ok, .ok]
-- case tail_is_uninitialized
#guard
  [
    tried [grows 8192, holds 0 (new 16388)],
    tried [grows 8192, holds 0 (new 16392)],
    tried [grows 8192, holds 0 (new 20480)],
    tried [grows 8192, writes (new 24572) 0],
    tried [grows 8192, writes (new 24576) 0]
  ]
  == [.ok, .faults, .faults, .ok, .faults]
-- case takes_what_an_unmap_does
#guard
  [
    tried [remaps (old 8192) 0 8 65536, holds 7 (old 8192), writes (new 65536) 0],
    tried [remaps (old 8192) 8200 0 8192],
    tried [remaps (old 8192) 8200 0 8192, reads (old 8192) 0],
    tried [remaps (old 8192) 8200 5 8192, holds 7 (new 8192)],
    tried [remaps (old 8192) 8200 5 8192, reads (new 8196) 0],
    tried [remaps (old 8192) 100 16384 65536],
    tried [remaps (old 8192) 12288 16384 65536],
    tried [remaps (old 8200) 8192 16384 65536]
  ]
  == [.ok, .ok, .faults, .ok, .faults, .faults, .faults, .faults]
-- case only_a_refusal_ignores_bad_arguments
#guard
  [
    tried
      [doing (.plain (.allocate_stack 8 8)) (4096 : Nat) 0, remaps (new 4096) 8 16 65536],
    tried
      [
        doing (.plain (.allocate_stack 8 8)) (4096 : Nat) 0,
        remaps (new 4096) 8 (2 ^ 64) 0
      ],
    tried [grows 8192, grows 65536],
    tried [remaps (⟨0, .no_provenance⟩) 0 8 65536],
    tried [doing (.remap_pages (new 1) 8 16) none 0, holds 7 (old 8192), quiet]
  ]
  == [.faults, .faults, .faults, .faults, .ok]

end Tests.Machine.Remapping
