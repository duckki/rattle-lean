-- Local: Paths and return lifetime requirements on the original access graph.
module

public import Rust.Logic.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow
open Places
open Rattle.Language (Function)

/-- A finite walk up to a block boundary, including repeated visits. -/
inductive Walk (blocks : Graph Event) : Nat → List Event → Prop where
  | stop {i xs next} : blocks i = some (xs,next) → Walk blocks i xs
  | edge {i j xs next rest}
    : blocks i = some (xs,next) → j ∈ next → Walk blocks j rest
      → Walk blocks i (xs ++ rest)

/-- Reach a return block after finitely many edges. A loop that never
    reaches a return imposes no result-lifetime obligation. -/
inductive Returns (blocks : Graph Event) (normal : Nat → Bool) : Nat → Prop where
  | here {i xs} : blocks i = some (xs,[]) → normal i = true → Returns blocks normal i
  | next {i j xs edges}
    : blocks i = some (xs,edges) → j ∈ edges → Returns blocks normal j
      → Returns blocks normal i

/-- Source reachability includes the empty path and any finite number
    of traversals of a loop. -/
inductive Reaches (blocks : Graph Event) : Nat → List Event → Prop where
  | entry : Reaches blocks 0 []
  | edge {i j prior xs next}
    : Reaches blocks i prior → blocks i = some (xs,next) → j ∈ next
      → Reaches blocks j (prior ++ xs)

/-- Returning a static requires evidence in the original source graph.
    A proposed placement of loan ends cannot introduce such evidence. -/
def StaticRoute (src : Source) (f : Function) (mutable : Bool := false) :=
  ∃ b prior routes n r,
    Reaches (src.accesses f) b prior
    ∧ src.routes b = some routes
    ∧ (n,r) ∈ routes
    ∧ r.lasting mutable ≠ []

def LifetimeBound (src : Source) (f : Function) (p : Path) (m : Bool) :=
  (∃ root : Slot,
    root.1 < f.parameters.length
    ∧ src.outlivesResult root.1
    ∧ src.regions.Satisfies (some (.input root))
        (src.regions.region (f.parameters.length,p)))
  ∨ StaticRoute src f m

/-- The alternative to an input or a static route is a specific
    external address declared in the source. Address-only bindings,
    ordinary references and parameter slots cannot supply it. -/
def ProviderBound (src : Source) (f : Function) (p : Path) :=
  ∃ key : Slot, f.parameters.length < key.1 ∧ src.coversAddress f.parameters.length key ∧
    src.regions.Satisfies (some (.provider key)) (src.regions.region (f.parameters.length,p))

end Rust.Borrow.Flow

namespace Rust.Coverage
open Rattle.Language (Local local_types)
open Rust.Borrow.Places

abbrev Traces := Local → List Use

/-- The source correspondence mentions only original events. Compiler
    temporaries must be accounted for when the body uses them. -/
def SourcePath (src : Borrow.Flow.Source) (f : Rattle.Language.Function)
    (traces : Traces) :=
  ∃ raw,
    Borrow.Flow.Walk (src.accesses f) 0 raw
    ∧ ∀ i, i < (local_types f).length → onLocal i raw = traces i

end Rust.Coverage
