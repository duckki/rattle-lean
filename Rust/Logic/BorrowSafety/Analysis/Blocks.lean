-- Local: Block invariants for Rust borrow safety, independent of lowering and execution.
module

public import Rust.Logic.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow

open Rattle.Language (Function Local local_types)
open Places

/-- Entry facts on a single incoming path. An invariant can retain several
    possible states at a join, preserving correlations between origins,
    initialized places and active loans. -/
structure Point where
  env : Environment
  locals : Local → Option Places.State

def entry (src : Source) (f : Function) : Point :=
  ⟨initial src f, fun i => atEntry (decide (i < f.parameters.length))⟩

def Point.after (s : Point) (xs : List Step) : Point :=
  ⟨xs.foldl update s.env, fun i => (uses xs i).foldl afterUse (s.locals i)⟩

def ValidBlock (src : Source) (f : Function) (s : Point) (xs : List Step) :=
  Follows src f s.env xs
  ∧ ∀ i, i < (local_types f).length → CheckAt (src.permissions i) (s.locals i) (uses xs i)

/-- Local proof obligations. Every outgoing edge carries the same state
    computed from the whole block. This includes edges back to entry. -/
def InductiveBlocks (src : Source) (f : Function) (g : Graph Step)
    (inv : Nat → Point → Prop) :=
  inv 0 (entry src f)
  ∧ ∀ b s,
      inv b s
      → ∃ xs next,
          g b = some (xs,next) ∧ ValidBlock src f s xs ∧ ∀ j ∈ next, inv j (s.after xs)

def Certified (src : Source) (f : Function) :=
  ∃ g, Matches src f g ∧ ∃ inv, InductiveBlocks src f g inv

end Rust.Borrow.Flow
