-- Local: Recover a field location from a typed reference projection.
module

public import Rust.Logic.Typing.References.Types

@[expose] public section
namespace Rust.References

open Rattle Rattle.Language Rattle.Assertions Rattle.Triples.State Rattle.Ownership
open Rattle.Typing Rattle.Checker Rattle.Sep.Statements Rust.Transfers
open Rattle.Denotation (offset_by)
open Rust.Borrow.Places (Path field)

variable {C : Type} {D : Declarations} {S : Setting (space C)}

/-- Products have a single variant, whose path has no leading right steps. -/
theorem Projection.fieldOf {F : Frame D} {i place path parent start n shape fields part types c}
    (p : Projection F i place path parent start) (layout : HasLayout D parent)
    (sh : shape_of D parent = some shape) (one : shape.variants = [fields])
    (index : fields[n]? = some part) (ts : variants_of D parent = some [types])
    (ty : types[n]? = some c) :
    Projection F i (.field_of place 0 n) (path ++ field n) c (start + part.offset) :=
  .member p layout sh (by rw [one]; rfl) index ts rfl ty

end Rust.References
