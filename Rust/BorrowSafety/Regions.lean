-- Local: Typed reference components, region bounds and operand flow in Rust MIR.
module

public import Rust.BorrowSafety.LastUse

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Local)
open Places

-- A slot identifies a reference, including one nested behind another.
abbrev Slot := Local × Path

-- A frame-local loan has no external root. An immutable promotion
-- outlives every named region and does not occupy an argument slot.
inductive Root where
  | input (slot : Slot)
  | static
deriving DecidableEq

def Root.parameter : Root → Option Local
  | .input s => some s.1
  | .static => none

structure Regions where
  region : Slot → Option Nat := fun _ => none
  bound : Nat → Nat → Prop := fun _ _ => False

inductive Outlives (r : Regions) : Nat → Nat → Prop where
  | refl (a) : Outlives r a a
  | declared {a b} : r.bound a b → Outlives r a b
  | trans {a b c} : Outlives r a b → Outlives r b c → Outlives r a c

-- An unannotated temporary has only the liveness obligations enforced
-- by its loan keys. A named region needs an input bound or static storage.
def Regions.Satisfies (r : Regions) (root : Option Root) (target : Option Nat) :=
  match target,root with
  | none,_ | _,some .static => True
  | some b,some (.input s) => ∃ a, r.region s = some a ∧ Outlives r a b
  | some _,none => False

def Regions.ofRoot (r : Regions) : Root → Option Nat
  | .input s => r.region s
  | .static => none

structure Input where
  slot : Slot
  move : Bool
deriving DecidableEq

def readMode (move : Bool) : Access := if move then .move else .copy

def Input.event (a : Input) : Event := (a.slot.1,⟨a.slot.2,readMode a.move⟩)

def under (parent child : Slot) := parent.1 = child.1 ∧ parent.2 <+: child.2

instance (a b : Slot) : Decidable (under a b) := by unfold under; infer_instance

-- A simultaneous assignment, including a call with a typed summary.
-- Links are (source component, destination component). Multiple sources
-- for one result enumerate possible shared references. Constraints
-- name the input slots required to outlive instantiated formal regions.
structure Route where
  inputs : List Input
  dest : Slot
  links : List (Slot × Slot)
  requires : List (Slot × Nat) := []
  inactive : List Slot := []
  statics : List Slot := []
deriving DecidableEq

def Route.events (r : Route) :=
  r.inputs.map Input.event ++ [(r.dest.1,⟨r.dest.2,.write⟩)]

def Route.promote (i : Local) : Route := ⟨[],(i,[]),[],[],[],[(i,[])]⟩

def direct (i j : Local) (move : Bool) : Route :=
  ⟨[⟨(i,[]),move⟩],(j,[]),[((i,[]),(j,[]))],[],[],[]⟩

end Rust.Borrow.Flow
