-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/checker/src/Meaning.antt
-- Reference: rattle/logic/checker/src/Proofs/Planting.antt
-- Reference: rattle/logic/checker/src/Proofs/Planting/Pinned.antt
-- Reference: rattle/logic/typing/src/Holders/Data.antt
-- Reference: rattle/logic/typing/src/Holders/Reference.antt
-- Reference: rattle/logic/typing/src/Holders/Arrays.antt
-- Reference: rattle/logic/typing/src/Holders/Elements.antt
-- Reference: rattle/logic/typing/src/Holders/Objects.antt
module

public import Rattle.Logic.Checker.Planting.Construction
public import Rattle.Logic.Typing.Holders.Storage
public import Rattle.Logic.Typing.Holders.Borrow

@[expose] public section
namespace Rattle.Checker.Planting
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Typing
  Rattle.Typing.Holders
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}

-- Cells are determined by the field types and addresses alone.
def field_list : List Scheme → (Nat → Scheme → Cell R) → List (Cell R)
  | [], _ => []
  | f :: fs, atField =>
      atField 0 f :: field_list fs (fun i => atField (i + 1))

def fields_cell (fs : List Scheme) (atField : Nat → Scheme → Cell R) :=
  field_cells (field_list fs atField)

variable (Z : Scene D S) (T : Descriptions R)

def variant_fields (t : Nat) (κ : Regions) (vs : List (List Scheme)) (p : Pointer)
    (pin : Nat → Nat → Bool) (k : Nat) :=
  field_list (vs[k]?.getD [])
    fun i f =>
      pinned_field Z κ f (field_pointer D (Z.types t).concrete k i p) (pin k i)

def variant_cell (t : Nat) (κ : Regions) (vs : List (List Scheme)) (p : Pointer)
    (pin : Nat → Nat → Bool) (k : Nat) :=
  field_cells (variant_fields Z t κ vs p pin k)

structure DataLaws (t : Nat) (vs : List (List Scheme)) : Prop where
  declared : ∀ κ, LocalDeclaration S (datatype Z T t κ vs)
  stored
    : ∀ κ p,
        StoredData S (in_memory (Z.types t) κ p) (T.valid t κ) (· < vs.length)
          (T.remainder t κ p false) (variant_fields Z t κ vs p (fun _ _ => false))
  pinned
    : ∀ pin,
        T.pins t = some pin
        → ∀ κ p,
            StoredData S (pinned_cell (Z.types t) κ p) (T.valid t κ)
              (MayLieAt D (Z.types t).concrete p vs.length) (T.remainder t κ p true)
              (variant_fields Z t κ vs p pin)

structure MutLaws (t : Nat) (it : Scheme) : Prop where
  stored
    : ∀ κ p,
        StoredValue S (in_memory (Z.types t) κ p) (fun q => T.stored t κ p (.ptr q))
          (fun q => value_cell (Z.types t) κ (.ptr q) (T.local_lent t κ (.ptr q)))
  borrows
    : ∀ κ v,
        AccessRules
          (ref_at Z T t κ v (in_memory (Z.types it.type) (picked κ it) (pointer_of v))) S

-- The built-in thin reference borrows the place, with its separate
-- niche readability discarded when the shared referent is requested.
def thin_type (M : BorrowModel R) (it : Scheme) (κ : Regions) (v : Value) :=
  let U := Z.types it.type
  let p := pointer_of v
  as_mut M S (κ 0) (in_memory U (picked κ it) p) (fun α m => U.shared (picked κ it) α m p)

theorem thin_borrows (M : BorrowModel R) (it : Scheme) (κ : Regions) (v : Value)
    : Borrows M S (thin_type Z M it κ v) :=
  mut_borrows M S _ _ _ (fun _ _ => discard)

def ArrayLaws (outer : Cell R) (t : Nat) (κ : Regions) (it : Scheme)
    (p : Pointer) (n : Nat) (address : Nat → Pointer) :=
  StoredArray S outer (IsPlace D (.array_of (Z.types it.type).concrete n) p)
    (T.array_shell t κ p n)
    (element_cells (in_memory (Z.types it.type) (picked κ it)) n address)

structure SliceLaws (t : Nat) (it : Scheme) : Prop where
  array : ∀ κ p n, ArrayLaws Z T (T.slice_array t κ p n) t κ it p n (element_at Z it p)
  borrows : ∀ κ v, AccessRules (slice_borrow T t κ v) S
  ownership : ∀ κ v m, (Z.types t).own κ m v = (T.slice_ref t κ v).full m
  stored
    : ∀ κ p,
        StoredValue S (in_memory (Z.types t) κ p) (T.stored t κ p)
          (fun v => ref_cell (slice_borrow T t κ v))

structure DynLaws (t : Nat) (pinned : Bool) : Prop where
  borrows : ∀ κ x p, AccessRules (unique_borrow Z T t κ pinned x p) S
  table_twice : ∀ κ, TableTwice (object_view Z T t κ pinned)
  ownership
    : ∀ κ v m, (Z.types t).own κ m v = (object_cell (object_view Z T t κ pinned) v).full m
  stored
    : ∀ κ p,
        StoredValue S (in_memory (Z.types t) κ p) (T.stored t κ p)
          (object_cell (object_view Z T t κ pinned))

def KindLaws (t : Nat) : Kind → Prop
  | .whole => True
  | .data vs => DataLaws Z T t vs
  | .mut it => MutLaws Z T t it
  | .array it n =>
      (Z.types t).concrete = .array_of (Z.types it.type).concrete n
      ∧ ∀ κ p,
          ArrayLaws Z T (in_memory (Z.types t) κ p) t κ it p n
            (fun i => field_pointer D (Z.types t).concrete 0 i p)
  | .slice it => SliceLaws Z T t it
  | .dyn pinned => DynLaws Z T t pinned

-- The interpreted fragment of TypeLaws used in holder construction.
-- These premises mention neither a depth nor the result of planting.
structure EntryLaws (t : Nat) : Prop where
  memory : ∀ κ p, CellLaws S (in_memory (Z.types t) κ p)
  pinned : ∀ κ p, CellLaws S (pinned_cell (Z.types t) κ p)
  kind : KindLaws Z T t (T.kind t)
  pins : ∀ pin, T.pins t = some pin → ∃ vs, T.kind t = .data vs
  projects
    : ∀ it,
        T.projects t = some it
        → T.kind t = .whole
          ∧ ∀ κ p,
              AccessRules
                (ref_at Z T t κ (.ptr p) (pinned_cell (Z.types it.type) (picked κ it) p))
                S

abbrev Entries := ∀ t, EntryLaws Z T t

end Rattle.Checker.Planting
