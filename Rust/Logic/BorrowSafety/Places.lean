-- Local: Rust borrow safety specification over Rattle MIR.
module

public import Rust.Logic.BorrowSafety.WholeLocal

@[expose] public section
namespace Rust.Borrow.Places

open Rattle.Typing

-- A flat map indexed by paths, including each field and each referent.
-- Shared loans are recorded at every place they cover.
abbrev State := Path → Facts

-- Mutability belongs to a place. An immutable binding can still hold a
-- mutable reference. Removing a field through a pointer requires a
-- separate right to leave that particular field uninitialized.
def Movable (p : Permissions) (path : Path) : Prop :=
  if path.contains .behind then p.mutation.take = true ∧ p.mutable else Side.behind ∉ path

instance (p : Permissions) (path : Path) [Decidable p.mutable] : Decidable (Movable p path) := by
  unfold Movable
  split <;> infer_instance

def Typed (p : Path → Permissions) (u : Use) : Prop :=
  Authorized (p u.path) u.action ∧ (u.action = .move → Movable (p u.path) u.path)

def Accessible (s : State) (path : Path) : Prop :=
  ∀ pre, pre <+: path → pre ≠ path → CanRead (s pre)

def Allowed (s : State) (u : Use) : Prop :=
  match u.action with
  | .endLoan _ => True
  -- A header read observes the binding and its inline fields. It
  -- cannot use the contents behind any of its pointers.
  | .header =>
      Accessible s u.path ∧ ∀ tail, Side.behind ∉ tail → CanRead (s (u.path ++ tail))
  | .copy | .inspect | .share _ =>
      Accessible s u.path ∧ ∀ tail, CanRead (s (u.path ++ tail))
  | .move | .destroy | .lend _ | .retain _ =>
      Accessible s u.path
      ∧ ∀ tail, (s (u.path ++ tail)).initialized = true ∧ CanWrite (s (u.path ++ tail))
  | .write | .deinit =>
      Accessible s u.path ∧ ∀ tail, Side.behind ∉ tail → CanWrite (s (u.path ++ tail))

-- Replace just the affected subtree. An exclusive loan or move blocks
-- descendants via their prefixes. Writing a parent initializes all fields.
def advance (s : State) (u : Use) (q : Path) : Facts :=
  let old := s q
  match u.action with
  | .endLoan k =>
      {
        old with
          exclusive := old.exclusive.filter (· != k), shared := old.shared.filter (· != k)
      }
  | .copy | .inspect | .header => old
  | .share k => if u.path <+: q then {old with shared := k :: old.shared} else old
  | .move | .destroy | .deinit =>
      if u.path <+: q then
        if q = u.path then ⟨false, [], []⟩ else available
      else
        old
  | .lend k | .retain k =>
      if u.path <+: q then
        if q = u.path then ⟨true, [k], []⟩ else available
      else
        old
  | .write => if u.path <+: q then available else old

-- A place is definitely initialized only if it is initialized on both
-- incoming paths. Keep every loan that might still be live. The predicates
-- observe membership, so a key present on both paths may occur twice.
def join (s t : State) : State :=
  fun q =>
    ⟨
      (s q).initialized && (t q).initialized,
      (s q).exclusive ++ (t q).exclusive,
      (s q).shared ++ (t q).shared
    ⟩

def Accepts (p : Path → Permissions) (s : State) : List Use → Prop
  | [] => True
  | u :: rest => Typed p u ∧ Allowed s u ∧ Accepts p (advance s u) rest

-- Before a local has a value, loan ends have no effect. A first assignment
-- initializes the entire binding, even when immutable. A later move does
-- not restore this permission. A local unused on this path may stay empty.
def afterInitialization : List Use → Option (List Use)
  | [] => some []
  | ⟨_, .endLoan _⟩ :: rest | ⟨[], .deinit⟩ :: rest => afterInitialization rest
  | ⟨[], .write⟩ :: rest => some rest
  | _ => none

def fromEntry (initialized : Bool) (xs : List Use) : Option (List Use) :=
  if initialized then some xs else afterInitialization xs

def AcceptsFrom (p : Path → Permissions) (initialized : Bool) (xs : List Use) : Prop :=
  (fromEntry initialized xs).elim False (Accepts p (fun _ => available))

/-- Permissions for accesses after the first binding assignment. The loan
    guards independently rule out reading a local before initialization. -/
def Permitted (p : Path → Permissions) (initialized : Bool) (xs : List Use) : Prop :=
  ∀ u ∈ (fromEntry initialized xs).getD xs, Typed p u

/-- Owner accesses for one local. Parameters have a value at entry.
    The source correspondence supplies traces, permissions and live ranges. -/
def BorrowSafe (describes : Describes Use) (body : Rattle.Language.Body)
    (i : Rattle.Language.Local) (p : Path → Permissions) (initialized : Bool := true)
    : Prop :=
  OnLocal describes body i (AcceptsFrom p initialized)

/-- Accesses of a block and all its possible successors. Missing evidence
    at a reachable block prevents the invariant from closing. -/
abbrev Graph (α : Type) := Nat → Option (List α × List Nat)

abbrev Blocks := Graph Use

inductive PrefixOf {α : Type} (blocks : Graph α) : Nat → List α → Prop where
  | stop {i xs next front}
    : blocks i = some (xs,next) → front <+: xs → PrefixOf blocks i front
  | edge {i j xs next rest}
    : blocks i = some (xs,next) → j ∈ next → PrefixOf blocks j rest
      → PrefixOf blocks i (xs ++ rest)

-- None means the binding has never received a value. An empty block
-- or a loan end cannot turn it into an initialized local.
def atEntry (ready : Bool) : Option State :=
  if ready then some (fun _ => available) else none

def CheckAt (p : Path → Permissions) : Option State → List Use → Prop
  | none => AcceptsFrom p false
  | some s => Accepts p s

def afterUse : Option State → Use → Option State
  | some s, u => some (advance s u)
  | none, ⟨[],.write⟩ => some (fun _ => available)
  | none, _ => none

/-- The entry and all reachable successors have descriptions. Unreachable
    blocks can be absent. PrefixOf alone cannot detect a missing target. -/
def CompleteBlocks {α : Type} (blocks : Graph α) :=
  ∃ live : Nat → Prop,
    live 0 ∧ ∀ i, live i → ∃ xs next, blocks i = some (xs,next) ∧ ∀ j ∈ next, live j

def Invariant (blocks : Blocks) (p : Path → Permissions) (ready : Bool)
    (inv : Nat → Option State → Prop) :=
  inv 0 (atEntry ready)
  ∧ ∀ i s,
      inv i s
      → ∃ xs next,
          blocks i = some (xs,next)
          ∧ CheckAt p s xs
          ∧ ∀ j ∈ next, inv j (xs.foldl afterUse s)

end Rust.Borrow.Places
