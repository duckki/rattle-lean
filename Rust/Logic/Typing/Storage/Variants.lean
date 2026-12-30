-- Local: Separate exclusive fields whose active variant changes during execution.
module

public import Rust.Logic.Typing.Storage.Homes

@[expose] public section
namespace Rust.Storage

open Rattle Rattle.Language Rattle.Assertions Rattle.Denotation Rattle.Sep.Statements
open Rattle.Triples.State Rust.References

/-- The control invariant tracks initialization and saved values for
    these indices. They are never offered as stack locations. -/
def variantKeys (cells : List VariantCell) : Homes :=
  (cells.flatMap VariantCell.keys).map fun i => (i,i,.scalar .non_null)

def selectorShare (C : Type) (D : Declarations) (base : Local → Pointer)
    (g : VariantCell) (k : Nat) : Pred C :=
  ReferentAs C D (.scalar (.int g.kind)) ((g.control [k]).accept D) true
    (.ptr (offset_by (base g.holder) g.selector))

/-- A guarded field carries the same saved component facts as a
    stack slot. They must hold independently of the caller's choice
    of allocation bases. -/
def payloadValid (D : Declarations) (field : VariantPayload) (active : Bool) (o : Origin) (v : Value) :=
  (field.view active).accept D v ∧ ∀ base, o.Holds base v

def payloadCell (C : Type) (D : Declarations) (p : Pointer)
    (field : VariantPayload) (active : Bool) (o : Origin) : Pred C :=
  ReferentAs C D field.ty (payloadValid D field active o) true
    (.ptr (offset_by p field.offset))

def payloads (C : Type) (D : Declarations) (p : Pointer) (s : Sources) (u : Local → Bool) :
    List VariantPayload → Pred C
  | [] => emp
  | x :: xs => payloadCell C D p x (u x.key) (s x.key) ∗ payloads C D p s u xs

def payloadShare (C : Type) (D : Declarations) (base : Local → Pointer)
    (g : VariantCell) (s : Sources) (u : Local → Bool) : Pred C :=
  payloads C D (base g.holder) s u g.payloads

def variantBody (C : Type) (D : Declarations) (base : Local → Pointer)
    (g : VariantCell) (s : Sources) (u : Local → Bool) (k : Nat) : Pred C :=
  selectorShare C D base g k ∗ payloadShare C D base g s (withGuards g.guards u k)

/-- The actual selector value witnesses the initialization of the
    corresponding payloads. The lower bound at a program point can
    also include payloads initialized by previous stores. -/
def variantShare (C : Type) (D : Declarations) (base : Local → Pointer)
    (g : VariantCell) (s : Sources) (u : Local → Bool) : Pred C :=
  someA fun k : {k // k ∈ g.values} => variantBody C D base g s u k.val

/-- One whole share per field. Interior reads borrow this same share.
    The initialization bit strengthens only the decoded tag. -/
def variantSlots (C : Type) (D : Declarations) (base : Local → Pointer) (s : Sources)
    (active : Local → Bool) : List VariantCell → Pred C
  | [] => emp
  | g :: gs => variantShare C D base g s active ∗ variantSlots C D base s active gs

/-- No component facts are assumed at entry. -/
def variantFields (C : Type) (D : Declarations) (base : Local → Pointer) :=
  variantSlots C D base (fun _ => .value)

end Rust.Storage
