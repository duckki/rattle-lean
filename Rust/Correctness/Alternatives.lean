-- Local: Universal obligations for disjunctive borrow origins.
module

public import Rust.BorrowSafety.Alternatives
public import Rust.Correctness.Function

@[expose] public section
namespace Rust.Correctness
open Borrow.Flow

/-- Each source of a shared result occurs in at least one complete
    selection, with no changes to the operand accesses. -/
def OriginSelection : Prop :=
  ∀ (r : Route) s d,
    (s,d) ∈ r.links
    → ∃ chosen ∈ r.choices, (s,d) ∈ chosen.links ∧ chosen.events = r.events

/-- Every possible origin must justify its constraints after precisely
    the preceding accesses, including on subsequent visits to a loop. -/
def AllSelections : Prop :=
  ∀ (src : Source) count f,
    let graph := src.distinguish count
    Rust.BorrowSafe graph f
    → ∀ b prior,
        b < count
        → Reaches (graph.accesses f) b prior
        → ∀ rs,
            src.routes b = some rs
            → ∀ n r,
                (n,r) ∈ rs
                → ∀ chosen ∈ r.choices,
                    ∃ xs next before,
                      src.accesses f b = some (xs,next)
                      ∧ before.flatMap Step.source = prior ++ xs.take n
                      ∧ Follows graph f (Borrow.Flow.initial graph f) before
                      ∧ CanRoute graph
                          (before.foldl Borrow.Flow.update (Borrow.Flow.initial graph f))
                          chosen

end Rust.Correctness

namespace Rust.Correctness
open Borrow.Flow Borrow.Places
/-- Accesses to other locals cannot silently replace an input origin.
    Assume no new loan is issued and no loans are live initially. -/
def UntouchedInput : Prop :=
  ∀ src f xs (s : Slot),
    Follows src f (Borrow.Flow.initial src f) xs
    → (∀ e ∈ xs.flatMap Step.source,
        e.2.action = .copy ∨ (e.1 ≠ s.1 ∧ (e.2.action = .move ∨ e.2.action = .write)))
    → let env := xs.foldl Borrow.Flow.update (Borrow.Flow.initial src f)
      env.lookup s = (Borrow.Flow.initial src f).lookup s ∧ env.absent s = false
end Rust.Correctness
