-- Local: Block entry facts for moves, initialization, and outstanding Rust loans.
module

public import Rust.BorrowSafety.Blocks
public import Rust.BorrowSafety.Conflicts

@[expose] public section
namespace Rust.Borrow.Flow
open Places
open Rattle.Language (Function Local local_types)

/-- Each fact is a possibility. At a join a local can be fresh on one
    predecessor and previously assigned on another. Moving it never
    restores the first-assignment permission. -/
structure May where
  fresh : Prop
  assigned : Prop
  active : Path → Access → Prop

namespace May

def entry (parameter : Bool) : May :=
  ⟨parameter = false,parameter = true,fun _ _ => False⟩

def Includes (upper lower : May) :=
  (lower.fresh → upper.fresh)
  ∧ (lower.assigned → upper.assigned)
  ∧ ∀ q a, lower.active q a → upper.active q a

-- A whole write establishes a binding. Otherwise each marked place
-- survives until an enclosing replacement or the end of its own loan.
def transfer (s : May) (u : Use) : May where
  fresh := s.fresh ∧ u ≠ ⟨[],.write⟩
  assigned := s.assigned ∨ (s.fresh ∧ u = ⟨[],.write⟩)
  active q a := (s.assigned ∧ marksPlace q a u) ∨ (s.active q a ∧ ¬ clearsPlace q a u)

def permits (s : May) (p : Path → Permissions) (u : Use) :=
  (s.fresh → u = ⟨[],.write⟩ ∨ ∃ k, u.action = .endLoan k)
  ∧ (s.assigned → Typed p u)
  ∧ ∀ q,
      (readsPlace u q → ¬ s.active q .move ∧ ∀ k, ¬ s.active q (.lend k))
      ∧ (writesPlace u q → ∀ k, ¬ s.active q (.lend k) ∧ ¬ s.active q (.share k))

def valid (p : Path → Permissions) (s : May) : List Use → Prop
  | [] => True
  | u :: us => s.permits p u ∧ valid p (s.transfer u) us

end May

/-- Origins can be correlated across multiple slots. Move and loan
    facts need just one set per block and local, even for loops. -/
structure Analysis where
  origins : Nat → Environment → Prop
  places : Nat → Local → May

def Analysis.Valid (a : Analysis) (src : Source) (f : Function) (g : Graph Step) :=
  a.origins 0 (initial src f)
  ∧ (∀ i,
      i < (local_types f).length
      → (a.places 0 i).Includes (May.entry (decide (i < f.parameters.length))))
  ∧ ∀ b,
      (∃ env, a.origins b env)
      → ∃ xs next,
          g b = some (xs,next)
          ∧ (∀ env,
              a.origins b env
              → Follows src f env xs ∧ ∀ j ∈ next, a.origins j (xs.foldl update env))
          ∧ ∀ i,
              i < (local_types f).length
              → May.valid (src.permissions i) (a.places b i) (Uses xs i)
                ∧ ∀ j ∈ next,
                    (a.places j i).Includes
                      ((Uses xs i).foldl May.transfer (a.places b i))

/-- A proposed analysis only needs to describe the original source
    accesses and satisfy local entry, transfer and edge constraints. -/
def Analyzed (src : Source) (f : Function) :=
  ∃ g a, Matches src f g ∧ Analysis.Valid a src f g

end Rust.Borrow.Flow
