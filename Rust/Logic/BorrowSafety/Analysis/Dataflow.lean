-- Local: Block entry facts for moves, initialization, and outstanding Rust loans.
module

public import Rust.Logic.BorrowSafety.Analysis.Blocks
public import Rust.Logic.BorrowSafety.Analysis.Conflicts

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
  active q a := (s.assigned ∧ MarksPlace q a u) ∨ (s.active q a ∧ ¬ ClearsPlace q a u)

def Permits (s : May) (p : Path → Permissions) (u : Use) :=
  (s.fresh → u = ⟨[],.write⟩ ∨ u = ⟨[],.deinit⟩ ∨ ∃ k, u.action = .endLoan k)
  ∧ (s.assigned → Typed p u)
  ∧ ∀ q,
      (ReadsPlace u q → ¬ s.active q .move ∧ ∀ k, ¬ s.active q (.lend k))
      ∧ (WritesPlace u q → ∀ k, ¬ s.active q (.lend k) ∧ ¬ s.active q (.share k))

def Valid (p : Path → Permissions) (s : May) : List Use → Prop
  | [] => True
  | u :: us => s.Permits p u ∧ Valid p (s.transfer u) us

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
              → May.Valid (src.permissions i) (a.places b i) (uses xs i)
                ∧ ∀ j ∈ next,
                    (a.places j i).Includes
                      ((uses xs i).foldl May.transfer (a.places b i))

/-- A proposed analysis only needs to describe the original source
    accesses and satisfy local entry, transfer and edge constraints. -/
def Analyzed (src : Source) (f : Function) :=
  ∃ g a, Matches src f g ∧ Analysis.Valid a src f g

end Rust.Borrow.Flow
