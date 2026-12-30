-- Local: Source accesses and projected places shared by extraction and borrow safety.
module

public import Rattle.Logic.Typing.Loans
public import Rattle.Logic.Semantics.Language.Syntax

@[expose] public section
namespace Rust.Borrow

open Rattle.Typing

/-!
Static accesses in MIR evaluation order. The whole-local fragment uses
Access directly. Places.Use pairs an access with its path from a local.
Type permissions and the points at which loans end are inputs.
-/

inductive Access where
  | copy
  -- A non-consuming observation, including a compiler fake read.
  | inspect
  -- Ending storage requires write access but can discard an empty slot.
  | deinit
  | move
  -- An in-place drop or destructive read leaves the subobject empty.
  | destroy
  | share (key : Key)
  | lend (key : Key)
  | write
  | endLoan (key : Key)
  /-- Observe the stored representation without following a pointer. -/
  | header
  /-- A synthetic exclusive mark for the part of a loan retained after
      a transfer. It requires the same authorization as a fresh lend. -/
  | retain (key : Key)
deriving DecidableEq

-- The source evidence identifies the possible access sequences of a local
-- in a particular Rattle body. Lowering erases moves and loan boundaries.
abbrev Describes (α : Type) :=
  Rattle.Language.Body → Rattle.Language.Local → List α → Prop

abbrev Accesses := Describes Access

/-- Require evidence for this local and check every sequence it permits. -/
def OnLocal {α : Type} (describes : Describes α) (body : Rattle.Language.Body)
    (i : Rattle.Language.Local) (holds : List α → Prop)
    : Prop :=
  (∃ xs, describes body i xs) ∧ ∀ xs, describes body i xs → holds xs

end Rust.Borrow

namespace Rust.Borrow.Places

open Rattle.Typing

-- Rattle's in_variant k descends right k times and then left. A product
-- has variant zero. Each dereference enters the referent of a reference.
abbrev Path := List Side

def field (i : Nat) : Path := .left :: (List.replicate i .right ++ [.left])

structure Use where
  path : Path
  action : Access
deriving DecidableEq

def release (k : Key) : Use := ⟨[], .endLoan k⟩

end Rust.Borrow.Places
