-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/logic/checker/src/Proofs/Planting.antt
-- Reference: rattle/logic/checker/src/Proofs/Planting/Pinned.antt
-- Reference: rattle/logic/typing/src/Holders/Data.antt
-- Reference: rattle/logic/typing/src/Holders/Arrays.antt
-- Reference: rattle/logic/ownership/src/Values.antt
-- Reference: rattle/logic/typing/src/Holders/Objects.antt
-- Reference: rattle/logic/typing/src/Rules/Lending/LentObjects.antt
module

public import Rattle.Logic.Checker.Planting.Skeleton
public import Rattle.Logic.Typing.Holders.Local
public import Rattle.Logic.Ownership.Place

@[expose] public section
namespace Rattle.Checker.Planting
open Rattle.Assertions Rattle.Language Rattle.Ownership Rattle.Typing
  Rattle.Typing.Holders Rattle.Sep.Statements
variable {D : Declarations} {R : Resources.{0}} {S : Setting R}

structure Scheme where
  type : Nat
  positions : List Nat := []

def picked (κ : Regions) (s : Scheme) : Regions :=
  fun i => lifetime_for κ (s.positions[i]?.getD 0)

inductive Kind where
  | whole
  | data (variants : List (List Scheme))
  | mut (referent : Scheme)
  | array (element : Scheme) (count : Nat)
  | slice (element : Scheme)
  | dyn (pinned : Bool)

structure Protocol (R : Resources) where
  parked : Scope → Parked → Assertion R → Assertion R
  ticket : Scope → Access → Atoms → Loans → Token → Token → Later → Assertion R

-- A hidden type name after region instantiation. The object state
-- keeps the model tag separately from the existential implementation.
structure Hidden where
  type : Nat
  regions : Regions

-- The information used only for decomposition stays outside MIR and Scene.
structure Descriptions (R : Resources) where
  kind : Nat → Kind
  pins : Nat → Option (Nat → Nat → Bool) := fun _ => none
  projects : Nat → Option Scheme := fun _ => none
  local_lent : Nat → Regions → Value → Lifetime → Model → Assertion R
  valid : Nat → Regions → Model → Ends → Prop
  remainder : Nat → Regions → Pointer → Bool → Nat → Shell R
  stored : Nat → Regions → Pointer → Value → Shell R
  protocol : Nat → Regions → Value → Protocol R
  slice_array : Nat → Regions → Pointer → Nat → Cell R
  array_shell : Nat → Regions → Pointer → Nat → Shell R
  slice_ref : Nat → Regions → Value → Cell R
  listed : Nat → Regions → Hidden → Prop
  table : Nat → Regions → Hidden → Model → Value → Assertion R
  unique : Nat → Regions → Hidden → Pointer → Cell R

-- A base for descriptions without projected places. No protocol or
-- shell is usable until the corresponding type is described.
def Descriptions.undivided (R : Resources) : Descriptions R where
  kind _ := .whole
  local_lent _ _ _ _ _ := emp
  valid _ _ _ _ := True
  remainder _ _ _ _ _ := ⟨never,fun _ => never⟩
  stored _ _ _ _ := ⟨never,fun _ => never⟩
  protocol _ _ _ := ⟨fun _ _ _ => never, fun _ _ _ _ _ _ _ => never⟩
  slice_array _ _ _ _ := ghost_cell fun _ => never
  array_shell _ _ _ _ := ⟨never,fun _ => never⟩
  slice_ref _ _ _ := ghost_cell fun _ => never
  listed _ _ _ := False
  table _ _ _ _ _ := never
  unique _ _ _ _ := ghost_cell fun _ => never

export Rattle.Ownership.Builtin (values_in)

def field_value : Nat → Values → Value
  | 0, vs => Builtin.first_value vs
  | i + 1, vs => field_value i (Builtin.other_values vs)

def pointer_of : Value → Pointer
  | .ptr p => p
  | _ => ⟨0, .no_provenance⟩

def count_in (v : Value) : Nat :=
  match field_value 1 (values_in v) with
  | .int _ n => Integers.positive_part n
  | _ => 0

def field_pointer (D : Declarations) (c : Concrete) (k i : Nat) (p : Pointer) : Pointer :=
  let field := (fields_for D c k)[i]?
  Denotation.offset_by p ((field.map Field.offset).getD 0)

def field_site (D : Declarations) (c : Concrete) (k i : Nat) : Site → Site
  | .at_pointer p => .at_pointer (field_pointer D c k i p)
  | .in_value v => .in_value (field_value i (values_in v))

def included (ϝ α : Lifetime) := α.all fun a => ϝ.contains a

theorem included_iff {ϝ α : Lifetime} : included ϝ α = true ↔ ϝ ⊑ α := by
  simp [included,EndsByLifetime]

abbrev nil_cell := no_fields

abbrev Packed (R : Resources.{0}) := Σ c, Tree R c

theorem nil_laws (ϝ : Lifetime) : Laws S ϝ (.leaf (nil_cell R)) :=
  ⟨fun _ => forget,fun _ => shares_fact _⟩

def fields : List Scheme → (Nat → Scheme → Packed R) → Packed R
  | [], _ => ⟨_,.leaf (nil_cell R)⟩
  | f :: fs, child =>
      ⟨_,.pair (child 0 f).2 (fields fs (fun i => child (i + 1))).2⟩

def part {I : Type} (outer : Cell R) (d : Part R I) (each : I → Packed R)
    : Tree R outer :=
  .part outer d (cells := fun i => (each i).1) (fun i => (each i).2)

def wrapper {I : Type} (shell : I → Shell R) : Part R I :=
  ⟨fun _ => 0,shell,fun _ => id,id,fun _ _ => True⟩

def plain {I : Type} (outer : Cell R) (shell : I → Shell R) (each : I → Packed R) :=
  part outer (wrapper shell) each

def borrowing (protocol : Protocol R) (α : Lifetime) (c target : Cell R) : Borrowing R :=
  ⟨α,c.full,c.lent,target,protocol.parked,protocol.ticket⟩

abbrev LocalLent (R : Resources) := Value → Lifetime → Model → Assertion R

def at_site (U : TypeMeaning R) (κ : Regions) (lent : LocalLent R) : Site → Cell R
  | .at_pointer p => in_memory U κ p
  | .in_value v => value_cell U κ v (lent v)

-- A whole local lends nothing. A reference opened by the planter uses
-- the referent's lending assertion, including when stored in a field.
structure Plan (U : TypeMeaning R) (κ : Regions) where
  lent : LocalLent R
  tree : ∀ s, Tree R (at_site U κ lent s)

variable (Z : Scene D S) (T : Descriptions R)

abbrev Planter := ∀ t κ, Plan (Z.types t) κ

def whole : Planter Z := fun _ _ => ⟨fun _ _ _ => emp,fun _ => .leaf _⟩

def datatype (t : Nat) (κ : Regions) (variants : List (List Scheme)) : LocalData R where
  concrete := (Z.types t).concrete
  own := (Z.types t).own κ
  variants := variants.map (List.map fun f => (Z.types f.type).own (picked κ f))
  IsValid := T.valid t κ

def storage_part (t : Nat) (κ : Regions) (count : Nat) (p : Pointer) (pinned : Bool)
    : Part R Nat :=
  let rem := T.remainder t κ p pinned
  if pinned then
    pinned_part D (Z.types t).concrete p count rem (T.valid t κ)
  else
    variant_part count rem (T.valid t κ)

def data_tree (outer : Cell R) (t : Nat) (κ : Regions) (site : Site)
    (variants : List (List Scheme)) (pinned : Bool)
    (child : Nat → Nat → Scheme → Site → Packed R)
    : Tree R outer :=
  let d :=
    match site with
    | .at_pointer p => storage_part Z T t κ variants.length p pinned
    | .in_value v => payload_part (datatype Z T t κ variants) v
  part outer d
    fun k =>
      fields (variants[k]?.getD [])
        fun i f =>
          child k i f (field_site D (Z.types t).concrete k i site)

def pinned_field (κ : Regions) (f : Scheme) (q : Pointer) (pin : Bool) :=
  if pin then
    pinned_cell (Z.types f.type) (picked κ f) q
  else
    in_memory (Z.types f.type) (picked κ f) q

def ref_at (t : Nat) (κ : Regions) (v : Value) (target : Cell R) :=
  borrowing (T.protocol t κ v) (κ 0) (value_cell (Z.types t) κ v (T.local_lent t κ v))
    target

def reference {c : Cell R} (t : Nat) (κ : Regions) (v : Value) (child : Tree R c)
    : Tree R (value_cell (Z.types t) κ v (T.local_lent t κ v)) :=
  .ref (ref_at Z T t κ v c) child

def thin (next : Planter Z) (t : Nat) (κ : Regions) (it : Scheme) (v : Value) :=
  reference Z T t κ v ((next it.type (picked κ it)).tree (.at_pointer (pointer_of v)))

-- Keep the proof of placement with the selected array as in ArrayAt.
abbrev ArrayAt (it : Scheme) (n : Nat) (p : Pointer) :=
  PLift (IsPlace D (.array_of (Z.types it.type).concrete n) p)

def array_part (t : Nat) (κ : Regions) (it : Scheme) (p : Pointer) (n : Nat)
    : Part R (ArrayAt Z it n p) :=
  wrapper (fun _ => T.array_shell t κ p n)

def array (next : Planter Z) (outer : Cell R) (t : Nat) (κ : Regions)
    (it : Scheme) (p : Pointer) (n : Nat) (address : Nat → Pointer) :=
  part outer (array_part Z T t κ it p n)
    fun _ =>
      ⟨
        _,
        .elements (cell := in_memory (Z.types it.type) (picked κ it))
          (fun p => (next it.type (picked κ it)).tree (.at_pointer p)) n address
      ⟩

def start (v : Value) := pointer_of (Builtin.first_value (values_in v))

def element_at (it : Scheme) (p : Pointer) (i : Nat) :=
  Denotation.offset_by p (i * (layout_for D (Z.types it.type).concrete).size)

def slice_borrow (t : Nat) (κ : Regions) (v : Value) :=
  borrowing (T.protocol t κ v) (κ 0) (T.slice_ref t κ v)
    (T.slice_array t κ (start v) (count_in v))

def slice (next : Planter Z) (t : Nat) (κ : Regions) (it : Scheme) (v : Value)
    : Packed R :=
  let b := slice_borrow T t κ v
  ⟨
    _,
    .ref b
      (array Z T next b.target t κ it (start v) (count_in v) (element_at Z it (start v)))
  ⟩

def unique_borrow (t : Nat) (κ : Regions) (pinned : Bool) (x : Hidden) (p : Pointer) :=
  let target :=
    if pinned then
      pinned_cell (Z.types x.type) x.regions p
    else
      in_memory (Z.types x.type) x.regions p
  borrowing (T.protocol t κ (.ptr p)) (κ 0) (T.unique t κ x p) target

def object_view (t : Nat) (κ : Regions) (pinned : Bool) : ObjectView R Hidden :=
  ⟨
    (Z.types t).concrete,
    T.listed t κ,
    T.table t κ,
    fun x p => ref_cell (unique_borrow Z T t κ pinned x p)
  ⟩

def object (t : Nat) (κ : Regions) (pinned : Bool) (v : Value)
    : Tree R (object_cell (object_view Z T t κ pinned) v) :=
  .object _ v (fun x p => .ref (unique_borrow Z T t κ pinned x p) (.leaf _))

def no_shell (R : Resources) : Unit → Shell R := fun _ => ⟨emp,fun _ => emp⟩

def data_plan (next : Planter Z) (t : Nat) (κ : Regions) (vs : List (List Scheme))
    : Plan (Z.types t) κ :=
  ⟨
    fun _ _ _ => emp,
    fun s =>
      data_tree Z T _ t κ s vs false
        fun _ _ f site => ⟨_,(next f.type (picked κ f)).tree site⟩
  ⟩

-- Stored thin pointers consume one layer for the pointer and one for
-- the referent. At depth one the pointer still opens onto a whole cell.
def deeper (ϝ : Lifetime) (next shallower : Planter Z) : Planter Z :=
  fun t κ =>
    match T.kind t with
    | .whole => whole Z t κ
    | .data vs => data_plan Z T next t κ vs
    | .mut it =>
        if included ϝ (κ 0) then
          ⟨
            T.local_lent t κ,
            fun
            | .in_value v => thin Z T next t κ it v
            | .at_pointer p =>
                plain _ (fun q => T.stored t κ p (.ptr q))
                  (fun q => ⟨_,thin Z T shallower t κ it (.ptr q)⟩)
          ⟩
        else
          whole Z t κ
    | .array it n =>
        ⟨
          fun _ _ _ => emp,
          fun
          | .in_value _ => .leaf _
          | .at_pointer p =>
              array Z T next _ t κ it p n
                (fun i => field_pointer D (Z.types t).concrete 0 i p)
        ⟩
    | .slice it =>
        if included ϝ (κ 0) then
          ⟨
            fun _ _ _ => emp,
            fun
            | .in_value v => plain _ (no_shell R) (fun _ => slice Z T next t κ it v)
            | .at_pointer p => plain _ (T.stored t κ p) (slice Z T next t κ it)
          ⟩
        else
          whole Z t κ
    | .dyn pinned =>
        if included ϝ (κ 0) then
          ⟨
            fun _ _ _ => emp,
            fun
            | .in_value v => plain _ (no_shell R) (fun _ => ⟨_,object Z T t κ pinned v⟩)
            | .at_pointer p =>
                plain _ (T.stored t κ p) (fun v => ⟨_,object Z T t κ pinned v⟩)
          ⟩
        else
          whole Z t κ

def planters (ϝ : Lifetime) : Nat → Planter Z × Planter Z
  | 0 => (whole Z,whole Z)
  | n + 1 =>
      let previous := planters ϝ n
      (deeper Z T ϝ previous.1 previous.2,previous.1)

def planted (ϝ : Lifetime) (depth t : Nat) (κ : Regions) :=
  ((planters Z T ϝ depth).1 t κ).tree

def depth_for (longest_path : Nat) := longest_path + 2

theorem depth_is (longest_path : Nat) : depth_for longest_path = longest_path + 2 := rfl

def full_depth (P : Tables) := depth_for P.longest_path

-- Proofs/Planting/Pinned.field_bare starts an ordinary field at full
-- depth, even though the enclosing datatype is pinned.
def field_tree (ϝ : Lifetime) (κ : Regions) (f : Scheme) (q : Pointer)
    : (pin : Bool) → Tree R (pinned_field Z κ f q pin)
  | true => .pin _ ((Z.types f.type).room q)
  | false => planted Z T ϝ (full_depth Z.tables) f.type (picked κ f) (.at_pointer q)

def pinned_tree (ϝ : Lifetime) (t : Nat) (κ : Regions) (p : Pointer)
    : Tree R (pinned_cell (Z.types t) κ p) :=
  match T.kind t, T.pins t with
  | .data variants, some isPin =>
      data_tree Z T _ t κ (.at_pointer p) variants true
        fun k i f _ =>
          let q := field_pointer D (Z.types t).concrete k i p
          ⟨_,field_tree Z T ϝ κ f q (isPin k i)⟩
  | _, _ => .leaf _

def local_plan (ϝ : Lifetime) (t : Nat) (κ : Regions) (v : Value)
    : Σ lent, Tree R (value_cell (Z.types t) κ v lent) :=
  match T.projects t, v, included ϝ (κ 0) with
  | some it, .ptr p, true =>
      ⟨_, reference Z T t κ (.ptr p) (pinned_tree Z T ϝ it.type (picked κ it) p)⟩
  | _, r, _ => ⟨_,planted Z T ϝ (full_depth Z.tables) t κ (.in_value r)⟩

def local_tree (ϝ : Lifetime) (t : Nat) (κ : Regions) (v : Value) :=
  (local_plan Z T ϝ t κ v).2

end Rattle.Checker.Planting
