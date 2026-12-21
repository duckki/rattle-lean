-- Local: Differential test paired with Generated.antt.
import Tests

open Rattle Rattle.Language Rattle.Integers
open IntTy Ty Term Concrete ℤ Ieee.Format
open Tests.Language.Layouts (narrow reversed declarations)
open Tests.Memory.Blocks (after read x two_locals with_a_hole)
open Tests.Machine.Threads (atomic_message contended counting early_free mixed_sizes)
open Tests.Machine.Parts (signal ring)
open Tests.Machine.Litmus (outcomes put a_byte)
open Tests.Machine.Litmus.Line (weak strong)
open Denotation.AtomicOp (atomic_load swap compare_exchange)

def integer_ops (ty : IntTy) (a b : ℤ) :=
  let ops : List BinaryOp :=
    [
      .add .strict,
      .sub .strict,
      .mul .strict,
      .div .strict,
      .rem .strict,
      .add .wrapping,
      .sub .wrapping,
      .mul .wrapping,
      .div .wrapping,
      .rem .wrapping,
      .add .saturating,
      .sub .saturating,
      .mul .saturating,
      .div .saturating,
      .rem .saturating
    ]
  ops.map fun op => int_binary op ty a b

def shifts (ty : IntTy) (a b : ℤ) :=
  let ops : List BinaryOp :=
    [
      .shl .strict,
      .shr .strict,
      .shl .wrapping,
      .shr .wrapping,
      .rotate_left,
      .rotate_right
    ]
  ops.map fun op => int_binary op ty a b

def rounding (f : Ieee.Format) (bits : Nat) :=
  let modes : List Ieee.Rounding :=
    [.toward_zero, .toward_negative, .toward_positive, .ties_away, .ties_even]
  modes.map fun mode => Ieee.to_bits f (Ieee.to_whole mode f (Ieee.of_bits f bits))

def converted (bits : Nat) :=
  Ieee.to_bits .binary32 (Ieee.rounded .binary32 (Ieee.of_bits .binary64 bits))

def floating (f : Ieee.Format) (a b c : Nat) :=
  let x := Ieee.of_bits f a
  let y := Ieee.of_bits f b
  [
    Ieee.add f x y,
    Ieee.sub f x y,
    Ieee.mul f x y,
    Ieee.div f x y,
    Ieee.rem f x y,
    Ieee.mul_add f x y (Ieee.of_bits f c)
  ].map
    (Ieee.to_bits f)

def encoded (target : Target) (ty : IntTy) (bits : Nat) : Option (List Nat) := do
  let bytes ← (int_layout target ty).encode 0 (.int ty (from_bits ty bits))
  traverse byte_number (to_list (width ty / 8) bytes)

def details (shape : Shape) :=
  (
    shape.variants.map (fun fields => fields.map (·.offset)),
    shape.tag.start,
    shape.tag.size,
    shape.tags,
    shape.untagged
  )

def inspect_layout (d : Declarations) (t : Concrete) :=
  (layout_of d t).map
    fun l =>
      (
        l.size,
        l.align,
        l.inhabited,
        l.niche.bytes.start,
        l.niche.bytes.size,
        l.niche.numbers.start,
        l.niche.numbers.size,
        (shape_of d t).map details
      )

def layout_view (target : Target) (ty : Ty) :=
  (concrete_type target [] ty).bind (inspect_layout (declarations target))

def ring_view (target : Target) (ty : IntTy) (n : Nat) :=
  inspect_layout { declarations target with types := fun i => [ring][i]? }
    (.instance_of 0 (to_args [.scalar (.int ty), .a_const n]))

def environment (target : Target) (count : Nat) (args : List Concrete)
    (terms : List Term) :=
  instantiate
    { declarations target with impls := fun i => Tests.Machine.Generics.impls[i]? }
    ⟨count, terms⟩ args

open Rattle.Memory (pointer_into)

def stack (block address size : Nat) :=
  let p := pointer_into block address
  let reused :=
    after (.allocate_stack 8 8) (64 : Nat) (after (.free_stack x 8) () two_locals)
  [read p size two_locals, read p size reused]

def allocate_at (address align : Nat) :=
  read (pointer_into 2 address) 1 (after (.allocate_stack 8 align) address two_locals)

def write_at (block address size : Nat) :=
  let bytes := number_bytes .little_endian size 67305985 .no_provenance
  read x 8 (after (.store (pointer_into block address) size size bytes) () two_locals)

def mapping (block address : Nat) :=
  let p := pointer_into block address
  [read p 8 with_a_hole, read p 8 (after (.map_pages 4096) (some 8192) with_a_hole)]

def exposed (address : Nat) :=
  let visible := after (.expose x) () two_locals
  let castAt := Tests.Memory.Blocks.cast address
  [
    castAt two_locals,
    castAt visible,
    castAt (after (.allocate_stack 8 8) (64 : Nat) (after (.free_stack x 8) () visible))
  ]

def splice (n other : Nat) :=
  read_provenance 8
    (overwrite (range 0 n) (digits 64 (.to_block 0)) (digits 64 (.to_block other)))

def run_case := Tests.Machine.Threads.finds

def message := Tests.Machine.Programs.testProgram atomic_message

abbrev Snapshot :=
  Option Machine.Outcome
  × Nat
  × List (Nat × Nat × Nat × Bool × Bool)
  × List (Bool × Bool × Bool)
  × List (Nat × Nat × Bool)
  × List Denotation.Event

def state_view : Machine.State → Snapshot
  | .halted outcome trace => (some outcome, 0, [], [], [], trace)
  | .running threads world =>
      let h := world.history
      let accesses :=
        h.accesses.map
          fun a =>
            (
              a.location.block,
              a.location.addresses.start,
              a.location.addresses.size,
              a.writes,
              a.is_atomic
            )
      let views :=
        (List.range h.accesses.length).map fun i => (h.views 0 i, h.views 1 i, h.fenced i)
      let sleepers := world.sleepers.map fun s => (s.thread, s.address, s.has_timeout)
      (none, threads.length, accesses, views, sleepers, world.trace)

def snapshot (p : Denotation.Program) (turns : Tests.Machine.Deadlock.Turns)
    : Option Snapshot := do
  let initial ←
    Machine.start (Tests.Machine.Build.first_call p [])
      (Machine.initial_memory p (Machine.placement p))
  return state_view (Tests.Machine.Deadlock.take_turns p turns initial)

def report {α : Type} [Repr α] (index : Nat) (value : α) : IO Unit :=
  IO.println (toString index ++ "\t" ++ (reprStr value).replace "\n" " ")
