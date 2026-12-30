-- Local: Typed reference components, region bounds and operand flow in Rust MIR.
module

public import Rust.Logic.BorrowSafety.LastUse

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
  /-- Every alternative has its own input index, region and store obligations. -/
  | choices (first : Slot) (others : List Slot)
  /-- The named provider protects this storage for all permitted
      uses of the result. It confers no independent store bound. -/
  | provider (key : Slot)
  | static
  | fresh
  | thread
deriving DecidableEq

/-- Only origins with the same lifetime obligations can share a join.
    Input alternatives carry all of their distinct slots below. -/
inductive Root.Kind where
  | inputs | provider (key : Slot) | static | fresh | thread
deriving DecidableEq

def Root.group : Root → Root.Kind
  | .input _ | .choices .. => .inputs
  | .provider key => .provider key
  | .static => .static
  | .fresh => .fresh
  | .thread => .thread

def Root.slots : Root → List Slot
  | .input s => [s]
  | .choices s rest => s :: rest
  | _ => []

def Root.slotOrder (s : Slot) : List Nat :=
  s.1 :: s.2.map fun side => match side with | .left => 0 | .right => 1 | .behind => 2

-- Structural insertion keeps the canonical slot set reducible in the kernel.
def Root.insertSlot (p : Slot) : List Slot → List Slot
  | [] => [p]
  | q :: rest =>
    if p == q then q :: rest
    else if compare (slotOrder p) (slotOrder q) == .lt then p :: q :: rest
    else q :: insertSlot p rest

def Root.collect : List Slot → List Slot
  | [] => []
  | p :: ps => insertSlot p (collect ps)

/-- Preserve every component, including alternatives from earlier joins.
    Canonical order keeps the result independent of link order. -/
def Root.combine (r : Root) (more : List Slot) : Root :=
  match r with
  | .input _ | .choices .. =>
    match collect (r.slots ++ more) with
    | [] => r
    | [p] => .input p
    | p :: rest => .choices p rest
  | _ => r

/-- Storage private to one invocation. A provider exposing a cell through
    one of these holders confines its contents and all aliases to the frame,
    with no observation by a declared unread destructor. A delegated view
    (for example an iterator item) refers to the backing collection protected
    by the second loan, independently of the short loan on the cursor. -/
structure Enclosure where
  holders : List Local := []
  guards : List Rattle.Typing.Key := []
  delegates : List (Rattle.Typing.Key × Rattle.Typing.Key) := []
deriving DecidableEq

structure Regions where
  region : Slot → Option Nat := fun _ => none
  bound : Nat → Nat → Prop := fun _ _ => False
  -- Loans whose references escape into caller-owned storage. No
  -- schedule may end one of these loans inside the current function.
  lasting : List Rattle.Typing.Key := []
  /-- The lifetime of a particular input component covers every write
      of that origin to this projected destination slot. A source
      contract must supply this relation when region names are erased. -/
  stores : List (Slot × Slot) := []
  enclosure : Enclosure := {}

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
  | some b,some (.choices s rest) =>
    ∀ p ∈ s :: rest, ∃ a, r.region p = some a ∧ Outlives r a b
  | some _,none | some _,some .thread | some _,some (.provider _) => False

def Regions.ofRoot (r : Regions) : Root → Option Nat
  | .input s => r.region s
  | .choices s rest =>
    if rest.all (fun p => r.region p == r.region s) then r.region s else none
  | .static | .fresh | .thread | .provider _ => none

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
  /-- The consuming operation never observes this component, on any exit. -/
  | unread
  /-- On a normal return the provider consumes the exclusive receiver,
      transfers the payload intact, and leaves its fields inactive. -/
  | extract
  | install (cell : Slot)
  | views (spec : Reborrows)
deriving DecidableEq

namespace Family

-- A label identifies a declaration, not its erased referent type.
-- Several fields with the same type can have unrelated region bounds.
abbrev Label := Nat × Path × Bool
abbrev Key := Nat × Label

end Family

inductive Duration where
  | program
  | fresh
  | thread
  /-- A provider supplies an independently owned family at every suffix
      of the declared component. It cannot supply a scalar reference. -/
  | family (key : Family.Key)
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

def Route.unread (r : Route) : List Slot :=
  r.requires.filterMap fun
    | (s,.unread) => some s
    | _ => none

abbrev Route.writesResult (r : Route) := r.effectInput.isNone

abbrev Route.underResult (r : Route) (slot : Slot) :=
  if r.writesResult then Under r.dest slot else False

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
  r.constants.filterMap fun (s,d) => match d with
    | .fresh | .family _ => some s
    | _ => none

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

def Route.promote (i : Local) : Route := ⟨[],(i,[]),[],[],[],[((i,[]),.program)],none⟩

/-- Each reference supplied by the current thread keeps thread
    duration, including components reached through its address. -/
def Route.threadLocal (i : Local) (paths : List Path := [[]]) : Route :=
  ⟨[],(i,[]),[],[],[],paths.map (fun path => ((i,path),.thread)),none⟩

def direct (i j : Local) (move : Bool) : Route :=
  ⟨[⟨(i,[]),move⟩],(j,[]),[((i,[]),(j,[]))],[],[],[],none⟩

end Rust.Borrow.Flow
