-- Local: Typed reference components, region bounds and operand flow in Rust MIR.
module

public import Rust.BorrowSafety.LastUse

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Local)
open Places

-- A slot identifies a reference, including one nested behind another.
abbrev Slot := Local × Path

-- A frame-local loan has no external root. Both an immutable promotion
-- and a newly supplied exclusive allocation outlive the current frame.
-- Only the latter can independently supply a mutable result.
inductive Root where
  | input (slot : Slot)
  | static
  | fresh
  | thread
deriving DecidableEq

-- Distinct components of one input can be uniform. A thread-local
-- reference must never share a representative with an immutable static.
def Root.group : Root → Root
  | .input s => .input (s.1,[])
  | other => other

structure Regions where
  region : Slot → Option Nat := fun _ => none
  bound : Nat → Nat → Prop := fun _ _ => False
  -- Loans whose references escape into caller-owned storage. No
  -- schedule may end one of these loans inside the current function.
  lasting : List Rattle.Typing.Key := []

inductive Outlives (r : Regions) : Nat → Nat → Prop where
  | refl (a) : Outlives r a a
  | declared {a b} : r.bound a b → Outlives r a b
  | trans {a b c} : Outlives r a b → Outlives r b c → Outlives r a c

-- An unannotated temporary has only the liveness obligations enforced
-- by its loan keys. A named region needs an input bound or static storage.
def Regions.Satisfies (r : Regions) (root : Option Root) (target : Option Nat) :=
  match target,root with
  | none,_ | _,some .static | _,some .fresh => True
  | some b,some (.input s) => ∃ a, r.region s = some a ∧ Outlives r a b
  | some _,none | some _,some .thread => False

def Regions.ofRoot (r : Regions) : Root → Option Nat
  | .input s => r.region s
  | .static | .fresh | .thread => none

structure Input where
  slot : Slot
  move : Bool
deriving DecidableEq

def readMode (move : Bool) : Access := if move then .move else .copy

def Input.event (a : Input) : Event := (a.slot.1,⟨a.slot.2,readMode a.move⟩)

def Under (parent child : Slot) := parent.1 = child.1 ∧ parent.2 <+: child.2

instance (a b : Slot) : Decidable (Under a b) := by unfold Under; infer_instance

-- A call can borrow disjoint parts of one referent. Targets are result
-- components or writes, and paths are relative to the source referent.
-- A retained value lives in a consumed receiver after the call. Only
-- loans of that value, or the reassembled receiver, may escape with it.
structure Reborrows where
  parts : List (Slot × Path)
  retained : Option Slot := none
deriving DecidableEq

-- A call can demand a lifetime or install a reference through a consumed
-- receiver. A tail call also requires its arguments to outlive the frame.
inductive Requirement where
  | region (id : Nat)
  | outsideFrame
  | install (cell : Slot)
  | views (spec : Reborrows)
deriving DecidableEq

inductive Duration where
  | program
  | fresh
  | thread
deriving DecidableEq

-- A simultaneous assignment, including a call with a typed summary.
-- Links are (source component, destination component). Multiple sources
-- for one result enumerate possible shared references. Constraints
-- name the input slots and their required lifetimes.
structure Route where
  arguments : List Input
  dest : Slot
  links : List (Slot × Slot)
  requires : List (Slot × Requirement) := []
  inactive : List Slot := []
  constants : List (Slot × Duration) := []
  -- An effect with no result has at least one operand. With no operands
  -- or result there is no reference flow to record.
  effectInput : Option Input := none
deriving DecidableEq

def Route.inputs (r : Route) := r.effectInput.toList ++ r.arguments

@[simp]
theorem Route.inputs_mk (args dest links requires inactive constants effect)
    : (Route.mk args dest links requires inactive constants effect).inputs
      = effect.toList ++ args :=
  rfl

abbrev Route.writesResult (r : Route) := r.effectInput.isNone

theorem Route.writes_of_inputs_nil {r : Route} (h : r.inputs = [])
    : r.writesResult = true := by
  cases w : r.effectInput <;> simp_all [Route.inputs]

abbrev Route.underResult (r : Route) (slot : Slot) :=
  if r.writesResult then Under r.dest slot else False

theorem Route.under_of_underResult {r : Route} {s : Slot} (h : r.underResult s)
    : Under r.dest s := by
  cases w : r.writesResult <;> simp_all

theorem Route.writes_of_underResult {r : Route} {s : Slot} (h : r.underResult s)
    : r.writesResult = true := by
  cases w : r.writesResult <;> simp_all

def Route.views (r : Route) (s : Slot) : Option Reborrows :=
  r.requires.findSome?
    fun
    | (v,.views spec) => if v = s then some spec else none
    | _ => none

def Route.writes (r : Route) (s : Slot) :=
  r.requires.filterMap
    fun
    | (v,.install t) => if v = s then some t else none
    | _ => none

def Route.outputs (r : Route) (s : Slot) :=
  r.links.filterMap fun (v,d) => if v = s then some d else none

def Route.statics (r : Route) :=
  r.constants.filterMap fun (s,d) => if d = .program then some s else none

def Route.fresh (r : Route) :=
  r.constants.filterMap fun (s,d) => if d = .fresh then some s else none

-- Either source can justify a shared escape. A mutable escape requires
-- a fresh allocation when no incoming reference can supply it.
def Route.lasting (r : Route) (mutable : Bool) :=
  r.fresh ++ if mutable then [] else r.statics

def Route.threads (r : Route) :=
  r.constants.filterMap fun (s,d) => if d = .thread then some s else none

@[simp]
def Route.resultEvents (r : Route) : List Event :=
  if r.writesResult then [(r.dest.1,⟨r.dest.2,.write⟩)] else []

def Route.events (r : Route) := r.inputs.map Input.event ++ r.resultEvents

theorem Route.events_ne_nil (r : Route) : r.events ≠ [] := by
  cases effect : r.effectInput <;> simp [Route.events,Route.inputs,effect]

def Route.promote (i : Local) : Route := ⟨[],(i,[]),[],[],[],[((i,[]),.program)],none⟩

def Route.threadLocal (i : Local) : Route :=
  ⟨[],(i,[]),[],[],[],[((i,[]),.thread)],none⟩

def direct (i j : Local) (move : Bool) : Route :=
  ⟨[⟨(i,[]),move⟩],(j,[]),[((i,[]),(j,[]))],[],[],[],none⟩

end Rust.Borrow.Flow
