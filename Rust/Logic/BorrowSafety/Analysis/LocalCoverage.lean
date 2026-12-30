-- Local: Per-local coverage and source trace obligations.
module

public import Rust.Logic.BorrowSafety.Analysis.Conflicts

@[expose] public section
namespace Rust.Coverage
open Rattle.Language (Local local_types)
open Rust.Borrow Rust.Borrow.Places

/-- Coverage for one source function. Include the temporaries introduced
    by lowering as well as the function's parameters. -/
def Covered (result : Option Rattle.Language.Function) (describes : Describes Use)
    (permissions : Local → Path → Permissions)
    : Prop :=
  ∃ f,
    result = some f
    ∧ ∀ i,
        i < (local_types f).length
        → BorrowSafe describes f.body i (permissions i) (decide (i < f.parameters.length))

/-- Coverage goal for a given compiler and source correspondence.
    Fix the lowering, source evidence and permissions independently of the
    verdict. Every accepted safe function must translate, with evidence
    covering each local. An unsupported input cannot satisfy this goal. -/
def PerLocalCoverage {Source : Type}
    (acceptedSafe : Source → Prop)
    (lower : Source → Option Rattle.Language.Function)
    (describes : Source → Describes Use)
    (permissions : Source → Local → Path → Permissions)
    : Prop :=
  ∀ src, acceptedSafe src → Covered (lower src) (describes src) (permissions src)

/-- Source evidence for each local, including the ones introduced during
    lowering. Each described sequence is checked separately. -/
def SourceTraces (f : Rattle.Language.Function) (describes : Describes Use)
    (permissions : Local → Path → Permissions) :=
  ∀ i,
    i < (local_types f).length
    → (∃ xs, describes f.body i xs)
      ∧ ∀ xs,
          describes f.body i xs
          → TraceConditions (permissions i) (decide (i < f.parameters.length)) xs

end Rust.Coverage
