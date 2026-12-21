-- Local: Rust borrow safety specification over Rattle MIR.
module

public import Rust.BorrowSafety.Places

@[expose] public section
namespace Rust.Borrow.Places

-- An occurrence in the source trace can restrict later accesses. Shared
-- borrows cover the subtree. A move or exclusive loan marks its own place.
def marksPlace (q : Path) (action : Access) (u : Use) : Prop :=
  -- Both forms of consumption leave the same outstanding move mark.
  (if u.action = .destroy then Access.move else u.action) = action
  ∧ match action with
    | .move | .lend _ => q = u.path
    | .share _ => u.path <+: q
    | _ => False

-- Replacing a binding severs the old path through that binding. An
-- explicit end affects only the named loan, never a move.
def clearsPlace (q : Path) (action : Access) (u : Use) : Prop :=
  match u.action with
  | .move | .destroy | .lend _ | .write => u.path <+: q
  | .endLoan k => action = .share k ∨ action = .lend k
  | _ => False

def Outstanding (prior : List Use) (q : Path) (action : Access) :=
  ∃ before issue between,
    prior = before ++ issue :: between
    ∧ marksPlace q action issue
    ∧ ∀ u ∈ between, ¬ clearsPlace q action u

-- A write reads only the ancestors needed to reach its destination.
-- Replacing the pointer itself does not write through it.
def readsPlace (u : Use) (q : Path) : Prop :=
  match u.action with
  | .endLoan _ => False
  | .write => q <+: u.path ∧ q ≠ u.path
  | _ => q <+: u.path ∨ u.path <+: q

def writesPlace (u : Use) (q : Path) : Prop :=
  match u.action with
  | .move | .destroy | .lend _ => u.path <+: q
  | .write => ∃ tail, q = u.path ++ tail ∧ Rattle.Typing.Side.behind ∉ tail
  | _ => False

def ConflictAt (prior : List Use) (u : Use) (q : Path) :=
  (readsPlace u q ∧ (Outstanding prior q .move ∨ ∃ k, Outstanding prior q (.lend k)))
  ∨ (writesPlace u q
      ∧ ∃ k, Outstanding prior q (.lend k) ∨ Outstanding prior q (.share k))

/-- A pair of conflicting events. It suffices to look at places actually
    named by this trace up to the second event. -/
def Conflict (xs : List Use) :=
  ∃ prior u rest,
    xs = prior ++ u :: rest ∧ ∃ q ∈ (u :: prior).map Use.path, ConflictAt prior u q

end Rust.Borrow.Places
