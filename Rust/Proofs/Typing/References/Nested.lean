-- Local: Project a returned cell from its enclosing reference holder.
module

public import Rust.Logic.Typing.References.Nested

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Sep.Statements
open Rattle.Assertions Rattle.Checker Rattle.Typing Rattle.Triples.State
open Rattle.Ownership Rust.Borrow Rust.Borrow.Places Rust.Transfers

variable {D : Declarations}

theorem CellReturn.project {F : Frame D} {i j place path c off key}
    (field : Projection F i place (.behind :: path) c off)
    (dest : local_type F j = some (.scalar .non_null)) :
    CellReturn F i off
      [(i,⟨.behind :: path,.lend key⟩),(j,⟨[],.write⟩),(j,⟨[],.move⟩)]
      (.assign j (.address_of place) ⨾ .return (.copy j) ⨾ .skip) :=
  .address (.lend key) field dest

end Rust.References
