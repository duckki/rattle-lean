-- Local: Rust borrow safety specification over Rattle MIR.
module

public import Rust.Logic.BorrowSafety.Places

@[expose] public section
namespace Rust.Borrow.Places

-- An occurrence in the source trace can restrict later accesses. Shared
-- borrows cover the subtree. A move or exclusive loan marks its own place.
def MarksPlace (q : Path) (action : Access) (u : Use) : Prop :=
  -- Consumption and ending storage leave the same outstanding move mark.
  (match u.action with
    | .destroy | .deinit => Access.move
    | .retain k => .lend k
    | a => a) = action
  ∧ match action with
    | .move | .lend _ => q = u.path
    | .share _ => u.path <+: q
    | _ => False

-- Replacing a binding severs the old path through that binding. An
-- explicit end affects only the named loan, never a move.
def ClearsPlace (q : Path) (action : Access) (u : Use) : Prop :=
  match u.action with
  | .deinit | .move | .destroy | .lend _ | .retain _ | .write => u.path <+: q
  | .endLoan k => action = .share k ∨ action = .lend k
  | _ => False

def Outstanding (prior : List Use) (q : Path) (action : Access) :=
  ∃ before issue between,
    prior = before ++ issue :: between
    ∧ MarksPlace q action issue
    ∧ ∀ u ∈ between, ¬ ClearsPlace q action u

-- A write reads only the ancestors needed to reach its destination.
-- Replacing the pointer itself does not write through it.
def ReadsPlace (u : Use) (q : Path) : Prop :=
  match u.action with
  | .endLoan _ => False
  | .header => q <+: u.path ∨ (u.path <+: q ∧ Rattle.Typing.Side.behind ∉ q.drop u.path.length)
  | .write | .deinit => q <+: u.path ∧ q ≠ u.path
  | _ => q <+: u.path ∨ u.path <+: q

def WritesPlace (u : Use) (q : Path) : Prop :=
  match u.action with
  | .move | .destroy | .lend _ | .retain _ => u.path <+: q
  | .write | .deinit => ∃ tail, q = u.path ++ tail ∧ Rattle.Typing.Side.behind ∉ tail
  | _ => False

def ConflictAt (prior : List Use) (u : Use) (q : Path) :=
  (ReadsPlace u q ∧ (Outstanding prior q .move ∨ ∃ k, Outstanding prior q (.lend k)))
  ∨ (WritesPlace u q
      ∧ ∃ k, Outstanding prior q (.lend k) ∨ Outstanding prior q (.share k))

/-- A pair of conflicting events. It suffices to look at places actually
    named by this trace up to the second event. -/
def Conflict (xs : List Use) :=
  ∃ prior u rest,
    xs = prior ++ u :: rest ∧ ∃ q ∈ (u :: prior).map Use.path, ConflictAt prior u q

/-- After initialization, every failure has a witness in the source
    trace itself. No loan tree or mutable analysis state is supplied. -/
def TraceConditions (p : Path → Permissions) (ready : Bool) (xs : List Use) :=
  ∃ ys, fromEntry ready xs = some ys ∧ (∀ u ∈ ys, Typed p u) ∧ ¬ Conflict ys

end Rust.Borrow.Places
