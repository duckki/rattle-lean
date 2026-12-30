-- Local: Describe stack homes, transfers and projections through stored pointers.
module

public import Rust.Logic.Typing.Storage.Origins

@[expose] public section
namespace Rust.Storage
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.References Rust.Transfers Rust.Borrow.Places Rust.Borrow.Flow

/-- The three instructions emitted for a whole-local copy or move. The
    two temporary registers are the operand and the assignment result. -/
def transfer (fromReg toReg x y : Local) (ty : Ty) (tail : Body) : Body :=
  .assign x (.load (.deref (.copy fromReg) ty))
  ⨾ .assign y (.operand (.copy x))
  ⨾ .store (.deref (.copy toReg) ty) (.copy y)
  ⨾ tail

/-- Normal structural returns load the result, build the success variant
    of the caller's outcome type and return that value. -/
def report (home x y : Local) (ty result : Ty) : Body :=
  .assign x (.load (.deref (.copy home) ty))
  ⨾ .assign y (.construct result 1 [.copy x])
  ⨾ .return (.copy y)
  ⨾ .skip

def success (result : Concrete) (v : Value) :=
  outcome result (some v)

/-- A source local, its address register, and the type stored there. -/
abbrev Homes := List (Local × Local × Concrete)

def Preserves (homes : Homes) (x : Local) :=
  ∀ i a c, (i,a,c) ∈ homes → a ≠ x

variable {D : Declarations}

/-- Return the failure variant without touching the destination home. -/
def propagate (tmp : Local) (result : Ty) : Body :=
  .assign tmp (.construct result 0 []) ⨾ .return (.copy tmp) ⨾ .skip

/-- A physical part fits inside its parent. Reading just those bytes
    suffices to recover its type and the promised origin. -/
structure PartOf (D : Declarations) (parent : Concrete) (src : Origin)
    (off : Nat) (c : Concrete) (o : Origin)
    : Prop where
  fits : off + (layout_for D c).size ≤ (layout_for D parent).size
  aligned
    : ∀ a, a % (layout_for D parent).align = 0 → (a + off) % (layout_for D c).align = 0
  decode
    : ∀ base xs,
        DecodesAs D parent (HoldsValue D base src parent) xs
        → DecodesAs D c (HoldsValue D base o c) (from_offset off xs)

/-- A written stack home additionally guarantees well-formed bytes.
    This permits checked reinterpretation of a subrange, even when
    the home does not have a declared field of the requested type. -/
structure StackPart (D : Declarations) (parent : Concrete) (src : Origin)
    (off : Nat) (c : Concrete) (o : Origin) : Prop where
  fits : off + (layout_for D c).size ≤ (layout_for D parent).size
  aligned : ∀ a, a % (layout_for D parent).align = 0 → (a + off) % (layout_for D c).align = 0
  decode : ∀ base xs, Octets.Valid xs →
    DecodesAs D parent (HoldsValue D base src parent) xs →
    DecodesAs D c (HoldsValue D base o c) (from_offset off xs)

/-- A projection preserves the exact component across a store and a
    reload. All further paths in the component lead to the same values. -/
def ExactPart (D : Declarations) (parent : Concrete) (off : Nat) (c : Concrete)
    (trail : Linear.Trail) :=
  ∀ v, HasType D parent v → ∃ w,
    HasType D c w ∧
    (∀ path, Linear.follow (some v) (trail ++ path) = Linear.follow (some w) path) ∧
    PartOf D parent (.known v) off c (.known w)

/-- Exact projection under an independently established origin. This
    also covers projections which exist only in the active variant. -/
def ExactPartFrom (D : Declarations) (parent : Concrete) (src : Origin) (off : Nat) (c : Concrete)
    (trail : Linear.Trail) :=
  ∀ base v, HasType D parent v → src.Holds base v → ∃ w,
    HasType D c w ∧
    (∀ path, Linear.follow (some v) (trail ++ path) = Linear.follow (some w) path) ∧
    PartOf D parent (.known v) off c (.known w)

/-- A place inside one initialized home. Both the machine place and
    the projected source path have to describe the same byte offset. -/
inductive Selection (F : Frame D) (homes : Homes) (sources : Sources) (i : Local)
    : Place → Path → Concrete → Origin → Prop where
  | whole {a ty c}
    : (i,a,c) ∈ homes → concrete (context_for F) ty = some c
      → Selection F homes sources i (.deref (.copy a) ty) [] c (sources i)
  | field {a parent place path off c o n}
    : (i,a,parent) ∈ homes → Projection F a (.field_of place 0 n) (.behind :: path) c off
      → PartOf D parent (sources i) off c o
      → Selection F homes sources i (.field_of place 0 n) path c o

/-- Follow the current pointer to its original input footprint. The
    cell and byte offset must agree with the projected place. -/
structure Through (F : Frame D) (args : RegisterTypes) (homes : Homes) (sources : Sources)
    (root i cursor : Local) (address : Place) (pre : Path) (place : Place) (path : Path)
    (c : Concrete)
    : Prop where
  bound : i < F.locals.length
  pointer : Selection F homes sources i address pre (.scalar .non_null) (.root root)
  keep : Preserves homes cursor
  reg : local_type F cursor = some (.scalar .non_null)
  field : ∃ off, Projection F cursor place path c off ∧ (off,c) ∈ args.cellsAt root
  layout : HasLayout D c

def followAt (address : Place) (cursor : Local) (rest : Body) : Body :=
  .assign cursor (.load address) ⨾ rest

def follow (a cursor : Local) (ty : Ty) (rest : Body) : Body :=
  followAt (.deref (.copy a) ty) cursor rest

end Rust.Storage
