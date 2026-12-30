-- Local: Function-wide Rust borrow safety on ordered accesses to Rattle MIR.
module

public import Rust.Logic.BorrowSafety.Steps

@[expose] public section
namespace Rust.Borrow.Flow
open Rattle.Language (Function Local local_types)
open Rattle.Typing (Side Key)
open Places

/-- Every reachable block must agree with the ordered source projection,
    including the exact successors. Synthetic ends have no source event. -/
def Matches (src : Source) (f : Function) (g : Graph Step) :=
  ∃ reachable : Nat → Prop,
    reachable 0
    ∧ ∀ b,
        reachable b
        → ∃ xs next,
            g b = some (xs,next)
            ∧ src.accesses f b = some (xs.flatMap Step.source,next)
            ∧ (∀ j ∈ next, reachable j)
            ∧ (∀ i u, (i,u) ∈ xs.flatMap Step.events → i < (local_types f).length)
            ∧ (∀ i, Step.giveBack i ∈ xs → next = [] ∧ xs.getLast? = some (.giveBack i))
            ∧ src.routes b = some (routing xs 0)
            ∧ (next = [] ∧ src.returnsAt b = true
                → src.contains f.parameters.length []
                → xs.getLast? = some (.giveBack f.parameters.length))

def Coherent (src : Source) (f : Function) (g : Graph Step) :=
  Matches src f g ∧ ∀ xs, PrefixOf g 0 xs → Follows src f (initial src f) xs

def projection (f : Function) (g : Graph Step) : Describes Use :=
  fun body i trace => body = f.body ∧ ∃ xs, PrefixOf g 0 xs ∧ uses xs i = trace

/-- Check a proposed placement of loan ends, including all finite
    prefixes of unbounded executions. -/
def Checks (src : Source) (f : Function) (g : Graph Step) :=
  Coherent src f g
  ∧ ∀ xs,
      PrefixOf g 0 xs
      → ∀ i,
          i < (local_types f).length
          → AcceptsFrom (src.permissions i) (decide (i < f.parameters.length)) (uses xs i)

/-- A static result summary covers the specified component on every normal
    return, for the same placement of loan ends used to check the callee. -/
def ReturnsStatic (src : Source) (f : Function) (g : Graph Step) (p : Path) :=
  ∀ xs,
    PrefixOf g 0 (xs ++ [.giveBack f.parameters.length])
    → let env := xs.foldl update (initial src f)
      ∃ o,
        env.lookup (f.parameters.length,p) = some o
        ∧ Ready env o
        ∧ (o.root = some .static ∨ o.root = some .fresh)

end Rust.Borrow.Flow

/-- The source graph and permissions are fixed. Loan ends are witnesses
    shared across all locals. No execution or checker verdict is assumed. -/
def Rust.BorrowSafe (src : Rust.Borrow.Flow.Source) (f : Rattle.Language.Function) :=
  ∃ g, Rust.Borrow.Flow.Checks src f g
