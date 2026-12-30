-- Local: Interpret the type of a Rust reference using Rattle holders and byte shares.
module

public import Rust.Logic.Typing.Transfers
public import Rattle.Logic.Assertions.Separation
public import Rattle.Logic.Ownership.Setting

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements Rust.Transfers
open Rattle.Denotation (offset_by)
open Rust.Borrow.Places (Path field)

/-- Uninitialized padding is permitted. The magnitude of each
    initialized byte is checked independently of its provenance. -/
def Octets.Valid (xs : Bytes) := ∀ i, is_byte (xs i) = true

/-- The bytes decode at the declared type. Rattle pads the result of
    a load with uninitialized bytes outside the requested range. -/
def DecodesAs (D : Declarations) (c : Concrete) (valid : Value → Prop) (xs : Bytes) :=
  let layout := layout_for D c
  ∃ value,
    layout.decode (overwrite (range 0 layout.size) xs (fun _ => .uninit)) = some value
    ∧ valid value

abbrev Decodes (D : Declarations) (c : Concrete) := DecodesAs D c (HasType D c)

/-- Any read share suffices for a load. A store needs the whole share. -/
def ReferentAs (C : Type) (D : Declarations) (c : Concrete) (valid : Value → Prop)
    (exclusive : Bool) (v : Value)
    : Pred C :=
  let layout := layout_for D c
  someA
    fun p : Pointer =>
      someA
        fun q =>
          someA
            fun xs : Bytes =>
              given
                (v = .ptr p ∧ p.address % layout.align = 0 ∧ DecodesAs D c valid xs)
                (bytes_at C (if exclusive then .whole else q) p layout.size xs)

abbrev Referent (C : Type) (D : Declarations) (c : Concrete) :=
  ReferentAs C D c (HasType D c)

abbrev Readable (C : Type) (D : Declarations) (c : Concrete) := Referent C D c false
abbrev Writable (C : Type) (D : Declarations) (c : Concrete) := Referent C D c true

/-- Exclusive ownership of a reference slot with its exact pointer, including
    provenance. Ownership of the referent travels separately with the pointer. -/
def ReferenceCell (C : Type) (D : Declarations) (slot value : Pointer) :=
  ReferentAs C D (.scalar .non_null)
    (fun v => HasType D (.scalar .non_null) v ∧ v = .ptr value) true (.ptr slot)

/-- A mutable reference to a reference. The cell owns the storage for the
    pointer, and the inner type describes the resources at that pointer. -/
def NestedReference {C : Type} (D : Declarations) (inner : Value → Pred C)
    : Value → Pred C
  | .ptr slot => someA fun p => ReferenceCell C D slot p ∗ inner (.ptr p)
  | _ => never

namespace Write

/-- A decoder sees the stored value even if adjacent bytes belong to
    another field. The input encoding witnesses representability. -/
def RoundTrip (layout : Layout) :=
  ∀ v bytes,
    layout.encode 0 v = some bytes
    → ∀ nans,
        ∃ xs,
          layout.encode nans v = some xs
          ∧ ∀ ys : Bytes, (∀ i, i < layout.size → ys i = xs i) → layout.decode ys = some v

end Write

/-- The store encoder succeeds for every possible choice of NaN bits
    and leaves a representation suitable for subsequent typed loads. -/
def Storable (D : Declarations) (c : Concrete) :=
  ∀ v,
    HasType D c v
    → ∀ nans, ∃ xs, (layout_for D c).encode nans v = some xs ∧ Decodes D c xs

variable {C : Type} {D : Declarations} {S : Setting (space C)}

/-- What the source binding's type promises. A bare non-null machine
    pointer does not establish this. The holder must be available to the
    current token and have no outstanding moves or loans at entry. -/
structure ReferenceTo (Z : Scene D S) (s : Checker.State) (i : Local) (P : Value → Pred C)
    : Prop where
  addressable
    : let b := binding_of s.variables i
      has_places Z.tables b.is_in_memory b.kind.type = true
  free : ∀ branch ∈ (binding_of s.variables i).cases, IsFree branch.loans
  lifetime
    : ∀ atoms,
        let it := (binding_of s.variables i).kind
        (with_atoms (s.alive.map fun k => (k, atom_for Z atoms k)) Z.token).lifetime
        ⊑ lifetime_in Z it (lifetimes_of Z atoms it.regions)
  valid
    : let b := binding_of s.variables i
      let T := Z.types b.kind.type
      if b.is_in_memory then
        ∀ κ m p, Entails (T.place κ m p) (P (.ptr p))
      else
        ∀ κ m v, Entails (T.own κ m v) (P v)

/-- The path, type and byte offset of a projected place are determined
    by the declarations and the field numbers in the MIR. -/
inductive Projection (F : Frame D) (i : Local)
    : Place → Path → Concrete → Nat → Prop where
  | base {ty c}
    : Denotation.concrete (context_for F) ty = some c
      → Projection F i (.deref (.copy i) ty) [.behind] c 0
  /-- Like Rattle's `with_field`, computing the address does not read the
      tag. Reading a value at that address requires separate cell evidence. -/
  | member {place path parent start k n shape fields part variants types c}
    : Projection F i place path parent start → HasLayout D parent
      → shape_of D parent = some shape → shape.variants[k]? = some fields
      → fields[n]? = some part → variants_of D parent = some variants
      → variants[k]? = some types → types[n]? = some c
      → Projection F i (.field_of place k n)
          (path ++ (List.replicate k .right ++ field n)) c (start + part.offset)

/-- An address written into a non-null register must be representable.
    A field's type alone does not imply that its address fits. -/
def FitsOffset (D : Declarations) (P : Value → Pred C) (off : Nat) :=
  ∀ p,
    HasType D (.scalar .non_null) (.ptr p)
    → Entails (P (.ptr p))
        (given (HasType D (.scalar .non_null) (.ptr (Denotation.offset_by p off))) emp)

/-- One share for each typed cell, independent of the number of aliases. -/
def cells (C : Type) (D : Declarations) (cap : Bool) (p : Pointer)
    : List (Nat × Concrete) → Pred C
  | [] => emp
  | (d,t) :: rest =>
      Referent C D t cap (.ptr (offset_by p d)) ∗ cells C D cap p rest

/-- The input type owns a product of cells and possibly additional resources.
    All offsets are relative to the input, including those of nested fields. -/
structure Footprint (D : Declarations) (P : Value → Pred C) (cap : Bool)
    (fields : List (Nat × Concrete))
    : Prop where
  split : ∀ p, ∃ rest, P (.ptr p) = cells C D cap p fields ∗ rest
  fits : ∀ d t, (d,t) ∈ fields → FitsOffset D P d

/-- One incoming reference and any number of ordinary register parameters.
    The caller supplies the reference type's footprint and the function's
    return contract once, independently of the order and number of uses. -/
structure ReferenceInput (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (i : Local) (P : Value → Pred C)
    (cap : Bool) (fields : List (Nat × Concrete))
    : Prop where
  frame : FrameMatches Z s around f
  holder : ReferenceTo Z s i P
  own : Footprint D P cap fields
  result
    : ∀ r w,
        HasType D Z.typing.frame.result w
        → Entails (P r ∗ Z.typing.carried) ((activation S Z.typing).post w)

/-- A fresh slot is writable before the old bytes decode. -/
def StorageFor (C : Type) (D : Declarations) (c : Concrete) (p : Pointer) :=
  let layout := layout_for D c
  given (p.address % layout.align = 0) (someA (bytes_at C .whole p layout.size))

end Rust.References
