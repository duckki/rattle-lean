-- Modified by Anthropic, 2026-12-14
-- Ported from rattle/logic/semantics/language/src/Target.antt

module

public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rattle.Language

open Intrinsic
open IntTy

-- What the semantics needs to know about a processor. A proof has to hold on every target that its
-- crate supports.
-- The system call that shows a panic's text. Every target has it, and a platform's row may do nothing.
def is_report : (name : String) → Bool
  | name =>
      (match (compare "report" name) with
        | _root_.Ordering.eq => true
        | _ => false)

inductive PointerSize : Type where
  | bits32 : PointerSize
  | bits64 : PointerSize
deriving _root_.Repr, BEq, DecidableEq

open PointerSize

inductive Endianness : Type where
  | little_endian : Endianness
  | big_endian : Endianness
deriving _root_.Repr, BEq, DecidableEq

open Endianness

-- The numbers are in bytes. Beyond `are_powers`, the sizes are trusted to be powers of two, with
-- `pointer_align` at most a pointer's size and `max_atomic_size` at least 4.
structure Target : Type where
  pointer_size : PointerSize
  pointer_align : Nat
  int_max_align : Nat
  are_powers : ∃ i j : Nat, pointer_align = 2 ^ i ∧ int_max_align = 2 ^ j
  endianness : Endianness
  -- Up to this size, every atomic that MIR makes one step has to be one atomic instruction.
  max_atomic_size : Nat
  -- Which `fetch`es are one atomic instruction. Adding and subtracting always are.
  has_fetch : BinaryOp → (size : Nat) → Bool
  page_size : Nat
  -- What the environment provides. A kernel may have none of these, and still has atomics.
  has_system_calls : Bool
  has_mapping : Bool
  has_threads : Bool
  has_thread_locals : Bool

def x86_64 : Target :=
  {
    pointer_size := PointerSize.bits64,
    pointer_align := 8,
    int_max_align := 16,
    are_powers := ⟨3, 4, rfl, rfl⟩,
    endianness := Endianness.little_endian,
    max_atomic_size := 8,
    has_fetch := fun _ _ => false,
    page_size := 4096,
    has_system_calls := true,
    has_mapping := true,
    has_threads := true,
    has_thread_locals := true
  }

def word_bytes (target : Target) : Nat :=
  (match target.pointer_size with
    | PointerSize.bits32 => 4
    | PointerSize.bits64 => 8)

def address_space (target : Target) : Nat := 256 ^ (word_bytes target)

-- The largest `isize`.
def max_type_size (target : Target) : Nat := (address_space target) / 2 - 1

-- The largest power of two that fits `isize`.
def max_align (target : Target) : Nat := (address_space target) / 4

def unsigned_word (target : Target) : IntTy :=
  (match target.pointer_size with
    | PointerSize.bits32 => IntTy.u32
    | PointerSize.bits64 => IntTy.u64)

def signed_word (target : Target) : IntTy :=
  (match target.pointer_size with
    | PointerSize.bits32 => IntTy.i32
    | PointerSize.bits64 => IntTy.i64)

def int_align (target : Target) : (size : Nat) → Nat
  | size => min size target.int_max_align

def has_intrinsic (target : Target) : Intrinsic → Bool
  | system_call name => target.has_system_calls || is_report name
  | map_pages => target.has_mapping
  | unmap_pages => target.has_mapping
  | remap_pages => target.has_mapping
  | spawn => target.has_threads
  | wait => target.has_threads
  | wake => target.has_threads
  | wide _ _ => true
  | Intrinsic.funnel_shl => true
  | Intrinsic.funnel_shr => true
  | select _ => true
  | «repeat» _ => true
  | Intrinsic.black_box _ => true
  | Intrinsic.transmute _ _ => true
  | Intrinsic.prefetch => true
  | Intrinsic.spin_loop => true
  | offset => true
  | Intrinsic.distance => true
  | Intrinsic.addr => true
  | Intrinsic.with_addr => true
  | Intrinsic.expose_provenance => true
  | Intrinsic.with_exposed_provenance => true
  | atomic_load _ _ => true
  | atomic_store _ _ => true
  | swap _ _ => true
  | compare_exchange _ _ => true
  | Intrinsic.fetch _ _ _ => true
  | fence => true

end Rattle.Language
