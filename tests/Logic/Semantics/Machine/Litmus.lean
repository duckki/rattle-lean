-- Ported from rattle/logic/semantics/machine/tests/src/Litmus.antt
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Rattle

namespace Tests.Machine.Litmus
open Rattle Rattle.Language Rattle.Machine Rattle.Denotation Rattle.Memory

-- Every outcome of a few atomic accesses to three bytes, over all schedules and ages.
inductive Line where
  | weak : AtomicOp → Nat → Line
  | strong : AtomicOp → Nat → Line
  | a_fence

def gather {A B : Type} : List A → (A → List B) → List B
  | [], _ => []
  | first :: rest, f => f first ++ gather rest f

def below : Nat → List Nat
  | 0 => []
  | n + 1 => below n ++ [n]

def number_in (bytes : Bytes) : List Nat :=
  match read_number .little_endian 1 bytes with
  | some n => [n]
  | none => []

def answered : (o : AtomicOp) → AtomicAnswer o → List Nat
  | .atomic_store _, _ => []
  | .atomic_load, old => number_in old
  | .swap _, old => number_in old
  | .compare_exchange _ _, old => number_in old
  | .update _, old => number_in old
  | .update_if _ _, old => number_in old

def byte_at (page : Pointer) (offset : Nat) : Pointer :=
  {page with address := page.address + offset}

def run_line (page : Pointer) (me : ThreadId)
    : Line → Nat → World → Result (List Nat × World)
  | .weak o byte, age, world => do
      let it ←
        perform x86_64 me (.atomic .acquire_release o (byte_at page byte) 1) age world
      .done (answered o it.1, it.2)
  | .strong o byte, age, world => do
      let it ← perform x86_64 me (.atomic .seq_cst o (byte_at page byte) 1) age world
      .done (answered o it.1, it.2)
  | .a_fence, age, world => do
      assume (eqb age 0)
      let it ← perform x86_64 me .fence () world
      .done ([], it.2)

-- An outcome contains each thread's reads followed by the three final bytes.
-- A fault gives the empty outcome. An impossible choice gives no outcome.
def explore (page : Pointer)
    : Nat → Nat → List (List Line × List Nat) → World → List (List Nat)
  | 0, _, threads, world =>
      [gather threads (fun it => it.2)
        ++ gather (below 3)
            fun byte =>
              match load_bytes world.memory (byte_at page byte) 1 1 with
              | .done bytes => number_in bytes
              | _ => []]
  | left + 1, taken, threads, world =>
      gather (below threads.length)
        fun me =>
          match threads[me]? with
          | some (line :: rest, reads) =>
              gather (below (taken + 1))
                fun age =>
                  match run_line page me line age world with
                  | .done it =>
                      explore page left (taken + 1) (threads.set me (rest, reads ++ it.1))
                        it.2
                  | .impossible => []
                  | .undefined => [[]]
          | _ => []

def outcomes (threads : List (List Line)) : List (List Nat) :=
  match perform_memory x86_64 (.map_pages 4096) (some 4096) [] with
  | .done (some page, memory) =>
      explore page (gather threads fun lines => lines).length 0
        (threads.map fun lines => (lines, [])) ⟨memory, empty_history, [], []⟩
  | _ => []

def same_numbers : List Nat → List Nat → Bool
  | [], [] => true
  | a :: rest, b :: others => eqb a b && same_numbers rest others
  | _, _ => false

abbrev Ordering := AtomicOp → Nat → Line

def OnlyIfWeak (test : Ordering → List (List Line)) (outcome : List Nat) : Bool :=
  any (same_numbers outcome) (outcomes (test .weak))
  && !any (same_numbers outcome) (outcomes (test .strong))

def a_byte (n : Nat) := number_bytes .little_endian 1 n .no_provenance
def put (n : Nat) : AtomicOp := .atomic_store (a_byte n)

-- case store_buffering
#guard
  OnlyIfWeak
    (fun «at» =>
      [[«at» (put 1) 0, «at» .atomic_load 1], [«at» (put 1) 1, «at» .atomic_load 0]])
    [0, 0, 1, 1, 0]
-- case buffering_by_updates
#guard
  let side :=
    fun («at» : Ordering) (mine theirs : Nat) =>
      [«at» (.swap (a_byte 1)) mine, «at» (.compare_exchange 9 (a_byte 9)) theirs]
  OnlyIfWeak (fun «at» => [side «at» 0 1, side «at» 1 0]) [0, 0, 0, 0, 1, 1, 0]
-- case both_first_writes_win
#guard
  OnlyIfWeak
    (fun «at» => [[«at» (put 1) 0, «at» (put 2) 1], [«at» (put 1) 1, «at» (put 2) 0]])
    [1, 1, 0]
-- case readers_disagree
#guard
  OnlyIfWeak
    (fun «at» =>
      [
        [«at» (put 1) 0],
        [«at» (put 1) 1],
        [«at» .atomic_load 0, «at» .atomic_load 1],
        [«at» .atomic_load 1, «at» .atomic_load 0]
      ])
    [1, 0, 1, 0, 1, 1, 0]
-- case mixing_is_weaker
#guard
  any (same_numbers [1, 0, 0, 1, 1, 0])
    (outcomes [
      [.weak (put 1) 0],
      [.strong .atomic_load 0, .strong .atomic_load 1],
      [.strong (put 1) 1, .strong .atomic_load 0]
    ])

-- A handshake on a futex.
abbrev Move := ThreadId → Nat → Nat → World → Result (Nat × World)

def on_word (is_seq_cst : Bool) (o : AtomicOp) (p : Pointer) : Move :=
  fun me _ age world =>
    cond is_seq_cst (perform x86_64 me (.atomic .seq_cst o p 4) age world)
      (perform x86_64 me (.atomic .acquire_release o p 4) age world)
    >>= fun it => .done (cond (any (eqb 1) (answered o it.1)) 1 0, it.2)

def handshake (is_seq_cst : Bool) (word asleep : Pointer) : List (List Move × Nat) :=
  let waits : Move :=
    fun me _ age world =>
      perform x86_64 me (.wait word 0 false) age world >>= fun it => .done (0, it.2)
  let wakes : Move :=
    fun me last_read _ world =>
      perform x86_64 me (.wake word.address none) (fun _ => 0) world
      >>= fun it =>
            .done (0, cond (eqb last_read 1) it.2 world)
  [
    ([on_word is_seq_cst (put 1) asleep, waits], 0),
    ([on_word is_seq_cst (put 1) word, on_word is_seq_cst .atomic_load asleep, wakes], 0)
  ]

-- Whether some run faults or leaves a thread asleep.
def goes_wrong : Nat → Nat → List (List Move × Nat) → World → Bool
  | 0, _, _, world => any (fun _ => true) world.sleepers
  | left + 1, taken, threads, world =>
      any
        (fun me =>
          match threads[me]? with
          | some (move :: rest, last_read) =>
              any
                (fun age =>
                  match move me last_read age world with
                  | .done it =>
                      goes_wrong left (taken + 1) (threads.set me (rest, it.1)) it.2
                  | .impossible => false
                  | .undefined => true)
                (below (taken + 1))
          | _ => false)
        (below threads.length)

def loses_a_wake (is_seq_cst : Bool) : Bool :=
  match perform_memory x86_64 (.map_pages 4096) (some 4096) [] with
  | .done (some page, memory) =>
      goes_wrong 5 0 (handshake is_seq_cst page (byte_at page 4))
        ⟨memory, empty_history, [], []⟩
  | _ => true

-- case only_seq_cst_always_wakes
#guard loses_a_wake true == false && loses_a_wake false == true

end Tests.Machine.Litmus
