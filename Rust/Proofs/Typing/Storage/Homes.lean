-- Local: Decompose stack homes and transport their origin requirements.
module

public import Rust.Logic.Typing.Storage.Homes

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

variable {D : Declarations}

theorem PartOf.stack {parent off c src o} (part : PartOf D parent src off c o) :
    StackPart D parent src off c o :=
  ⟨part.fits,part.aligned,fun base xs _ => part.decode base xs⟩

theorem PartOf.weaken {parent off c src o} {dst : Origin} (part : PartOf D parent src off c o)
    (still : dst.Implies src) : PartOf D parent dst off c o := by
  refine ⟨part.fits,part.aligned,?_⟩
  rintro base xs ⟨v,read,ty,old⟩
  exact part.decode base xs ⟨v,read,ty,still base v old⟩

theorem PartOf.forget {parent off c} (part : PartOf D parent .value off c .value) {o} :
    PartOf D parent o off c .value :=
  part.weaken fun _ _ _ => trivial

theorem ExactPart.under {D parent off c trail} (h : ExactPart D parent off c trail) {src} :
    ExactPartFrom D parent src off c trail := fun _ v ty _ => h v ty

end Rust.Storage
