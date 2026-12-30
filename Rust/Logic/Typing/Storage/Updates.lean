-- Local: Typed byte replacement in initialized product storage.
module

public import Rust.Logic.Typing.Storage.Homes

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rust.References

/-- A writable part is readable and admits every replacement of its
    declared type. Replacing those bytes must preserve the enclosing
    type. A projection may require a known active variant before the
    update. The postcondition can retain facts established by the
    replacement, such as an unchanged tag outside the written bytes. -/
structure WritablePart (D : Declarations) (parent : Concrete) (off : Nat) (c : Concrete)
    (o : Origin := .value) (post : Value → Prop := HasType D parent) : Prop where
  read : PartOf D parent o off c .value
  replace : ∀ base, ∀ old new after : Bytes,
    DecodesAs D parent (HoldsValue D base o parent) old → Decodes D c new →
    (∀ i, i < (layout_for D c).size → after (off + i) = new i) →
    (∀ i, i < (layout_for D parent).size →
      in_range (range off (layout_for D c).size) i = false → after i = old i) →
    DecodesAs D parent post after

/-- Stack updates use the byte invariant of the old home and the
    encoder. As for ordinary fields, the entire result must decode. -/
structure StackWritable (D : Declarations) (parent : Concrete) (off : Nat) (c : Concrete)
    (o : Origin) : Prop where
  read : StackPart D parent o off c .value
  replace : ∀ base, ∀ old new : Bytes, Octets.Valid old → Octets.Valid new →
    DecodesAs D parent (HoldsValue D base o parent) old → Decodes D c new →
    Decodes D parent (overwrite (range off (layout_for D c).size) new old)

/-- A tagged replacement retains the enclosing type and constructor.
    No prior equality for any of its fields is needed afterwards. -/
def StillSelected (D : Declarations) (c : Concrete) (k : Nat) (v : Value) :=
  HasType D c v ∧ ∃ vs, v = .aggregate c k vs

/-- A write can initialize a whole allocation. A field update requires
    an initialized parent whose representation admits the replacement. -/
inductive WriteTarget (D : Declarations) (parent : Concrete) (ready : Bool) : Nat → Concrete → Prop
  | whole : WriteTarget D parent ready 0 parent
  | field {off c} : ready = true → WritablePart D parent off c → WriteTarget D parent ready off c

end Rust.Storage
