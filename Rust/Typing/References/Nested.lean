-- Local: Type loads from a reference cell and returns derived from the loaded pointer.
module

public import Rust.Typing.References.Types

@[expose] public section
namespace Rust.References
open Rattle Rattle.Language Rattle.Sep.Statements
open Rattle.Assertions Rattle.Checker Rattle.Typing Rattle.Triples.State
open Rattle.Ownership Rust.Borrow Rust.Borrow.Places Rust.Transfers

/-- A pointer load may implement a shared copy or the address computation
    of a reborrow. The borrow judgment checks the authorization and lifetime. -/
inductive CellRead : Path → Access → Prop where
  | copy : CellRead [.behind] .copy
  | share (key : Key) : CellRead [.behind,.behind] (.share key)
  | lend (key : Key) : CellRead [.behind,.behind] (.lend key)

variable {D : Declarations}

/-- Return a loaded pointer or the address of one of its fields. -/
inductive CellReturn (F : Frame D) (i : Local) : Nat → List Event → Body → Prop where
  | direct : CellReturn F i 0 [(i,⟨[],.move⟩)] (.return (.copy i) ⨾ .skip)
  | project {j place path c off key}
    : Projection F i place (.behind :: path) c off
      → local_type F j = some (.scalar .non_null)
      → CellReturn F i off
          [(i,⟨.behind :: path,.lend key⟩),(j,⟨[],.write⟩),(j,⟨[],.move⟩)]
          (.assign j (.address_of place) ⨾ .return (.copy j) ⨾ .skip)

/-- The compiler loads the pointer into a scratch register before binding the
    source local. Further projection uses the loaded pointer's provenance. -/
inductive LoadCell (F : Frame D) (i : Local) : Nat → List Event → Body → Prop where
  | load {t j path mode off tail events}
    : CellRead path mode → local_type F t = some (.scalar .non_null)
      → local_type F j = some (.scalar .non_null) → CellReturn F j off events tail
      → LoadCell F i off ((i,⟨path,mode⟩) :: (j,⟨[],.write⟩) :: events)
          (.assign t (.load (.deref (.copy i) .non_null))
            ⨾ .assign j (.operand (.copy t))
            ⨾ tail)

variable {C : Type} {S : Setting (space C)}

/-- Interpret the input reference and justify representability for the selected offset. -/
structure CellOwnership (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (i off : Nat) (P : Value → Pred C)
    : Prop where
  frame : FrameMatches Z s around f
  holder : ReferenceTo Z s i (NestedReference D P)
  fits : FitsOffset D P off

/-- Returning the derived pointer transfers the resources according to the
    caller's result contract. -/
structure CellInput (Z : Scene D S) (s : Checker.State) (around : Around)
    (f : Language.Function) (i off : Nat) (P : Value → Pred C)
    : Prop
    extends CellOwnership Z s around f i off P where
  result
    : ∀ slot p,
        Entails (ReferenceCell C D slot p ∗ P (.ptr p) ∗ Z.typing.carried)
          ((activation S Z.typing).post (.ptr (Denotation.offset_by p off)))

end Rust.References
