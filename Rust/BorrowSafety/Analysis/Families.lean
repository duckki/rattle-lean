-- Local: Interpret a moved recursive owner at every leaf independently.
module

public import Rust.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow.Family
open Places

-- A label identifies a declaration, not its erased referent type.
-- Several fields with the same type can have unrelated region bounds.
abbrev Label := Nat × Path × Bool
abbrev Key := Nat × Label

structure Layout where
  fields : List Label
  edges : List (Nat × Path × Nat)
deriving DecidableEq

-- Each finite path ends at one declaration. Edge labels include the
-- actual variant and field, followed by the owned box payload.
inductive Leaf (layout : Layout) : Nat → Label → Path → Prop where
  | here {i p m} : (i,p,m) ∈ layout.fields → Leaf layout i (i,p,m) p
  | branch {i edge j label p}
    : (i,edge,j) ∈ layout.edges → Leaf layout j label p → Leaf layout i label (edge ++ p)

inductive Walk (layout : Layout) : Nat → Nat → Path → Prop where
  | stop (i) : Walk layout i i []
  | step {i edge j k p}
    : (i,edge,j) ∈ layout.edges → Walk layout j k p → Walk layout i k (edge ++ p)

-- Logical slots live below the opaque payload. A single declaration
-- needs no extra distinction. Multiple fields use their declaring
-- node and field path, keeping the same index at every recursion depth.
def Layout.slot (layout : Layout) (label : Label) : Path :=
  if layout.fields.length ≤ 1 then
    field 1
  else
    field 1 ++ field label.1 ++ label.2.1

def member (base : Slot) (suffix : Path) : Slot :=
  (base.1,base.2 ++ suffix)

-- The root of the family is a prefix, never a representative leaf.
-- Each declaration carries its own region bound.
-- The owner must be present and live to use any member.
def Owns (env : Environment) (slot : Slot) (suffix : Path) (origin : Slot) :=
  env.absent slot = false
  ∧ ∃ o base,
      env.lookup slot = some o
      ∧ Ready env o
      ∧ o.root = some (.input base)
      ∧ origin = member base suffix

end Rust.Borrow.Flow.Family
