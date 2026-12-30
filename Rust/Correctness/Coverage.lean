-- Local: Universal coverage goal, its criterion, and coverage for open modules.
module

public import Rust.Translation.Projection.OpenBorrow
public import Rust.Logic.BorrowSafety.Analysis.Diagnostics
public import Rust.Logic.BorrowSafety.Analysis.Blocks

@[expose] public section
namespace Rust.Coverage
open Borrow.Flow Translation

/-- Every function has a runtime body and passes the source diagnostics
    before linking. -/
def SourceChecked (c : MIR.Crate) (facts : Nat → BorrowEvidence) :=
  ∀ i src,
    c[i]? = some src
    → Structural.runtime src.body = true
      ∧ let p := (facts i).project c i
        NoErrors p.metadata p.rows src.body.argumentCount src.body.locals.size

/-- Translation succeeds and each original function, including uncalled
    ones, satisfies `BorrowSafe` at its own index in the linked crate. -/
def LinkedCrateCoverage (crate : MIR.Crate) (facts : Nat → BorrowEvidence) :=
  (Rust.translate crate).isOk = true
  ∧ ∀ i,
      i < crate.size
      → ∃ f,
          linkedFunction crate i = some f ∧ Rust.BorrowSafe ((facts i).source crate i) f

/-- Each source index has a lowered function satisfying `BorrowSafe`
    under the supplied external bindings. -/
def OpenCrateCoverage (crate : MIR.Crate) (env : Nat → Structural.Interface)
    (facts : Nat → BorrowEvidence) :=
  ∀ i,
    i < crate.size
    → ∃ f,
        embeddedFunction crate env i = some f
        ∧ Rust.BorrowSafe ((facts i).openSource crate env i) f

end Rust.Coverage

namespace Rust.Correctness
open Borrow.Flow Translation Rust.Coverage

/-- Every accepted input must import to a crate with linked borrow coverage. -/
def LinkedProgramCoverage {Program : Type} (accepted : Program → Prop)
    (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence) :=
  ∀ p, accepted p → ∃ crate, read p = some crate ∧ LinkedCrateCoverage crate (facts p)

/-- Exactly the compiler and block-local obligations for universal coverage.
    No path bound, execution premise or borrow checker verdict occurs in
    the obligations on a translated program.
    Proved by `Rust.Coverage.coverage_criterion` in `Rust.Proofs.Coverage.LinkedCrate`. -/
def CoverageCriterion : Prop :=
  ∀ {Program : Type} (accepted : Program → Prop)
    (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
    LinkedProgramCoverage accepted read facts
    ↔ (∀ p, accepted p → (read p).isSome = true)
      ∧ ∀ p crate,
          accepted p
          → read p = some crate
          → (Rust.translate crate).isOk = true
            ∧ ∀ i,
                i < crate.size
                → ∃ f,
                    linkedFunction crate i = some f
                    ∧ Certified ((facts p i).source crate i) f

/-- A source-checked crate works with every choice of external bindings.
    Proved by `Rust.Coverage.open_coverage_of_source_checked` in
    `Rust.Proofs.Coverage.Diagnostics`. -/
def SourceCheckedImpliesOpenCoverage : Prop :=
  ∀ (c : MIR.Crate) (facts : Nat → BorrowEvidence),
    SourceChecked c facts → ∀ env, OpenCrateCoverage c env facts

end Rust.Correctness
