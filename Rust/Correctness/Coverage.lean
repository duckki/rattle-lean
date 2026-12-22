-- Local: Universal coverage goal, its criterion, and coverage for open modules.
module

public import Rust.Translation.Projection.OpenBorrow
public import Rust.BorrowSafety.Analysis.Diagnostics
public import Rust.BorrowSafety.Analysis.Blocks

@[expose] public section
namespace Rust.Coverage
open Borrow.Flow Translation

/-- Every runtime body passes the source diagnostics before linking.
    `Rust.Coverage.owned_coverage` in `Rust.Proofs.Coverage.Owned` gives a
    sufficient condition for whole-input transfers. -/
def SourceChecked (c : MIR.Crate) (facts : Nat → BorrowEvidence) :=
  ∀ i src,
    c[i]? = some src
    → Structural.runtime src.body = true
      ∧ let p := (facts i).project c i
        NoErrors p.metadata p.rows src.body.argumentCount src.body.locals.size

/-- Every original function, including uncalled ones, must be present at
    its own index and satisfy one judgment for the entire function.
    `Rust.Coverage.linked_coverage_of_source_checked` in
    `Rust.Proofs.Coverage.Diagnostics` derives this from source diagnostics and
    linked frame bounds. -/
def LinkedCrateCoverage (crate : MIR.Crate) (facts : Nat → BorrowEvidence) :=
  (Rust.translate crate).isOk = true
  ∧ ∀ i,
      i < crate.size
      → ∃ f,
          linkedFunction crate i = some f ∧ Rust.BorrowSafe ((facts i).source crate i) f

/-- The same borrow judgment at every source index, without requiring
    a closed executable for library calls. Proved for source-checked
    crates by `Rust.Coverage.open_coverage_of_source_checked` in
    `Rust.Proofs.Coverage.Diagnostics`. -/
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

/-- Acceptance concerns the original input. Failure to read MIR, lower a
    function or project its accesses cannot remove it from the domain.
    Coverage for all safe Rust programs accepted by rustc remains open.
    `Rust.Coverage.linked_program_coverage_of_source_checked` in
    `Rust.Proofs.Coverage.Diagnostics` proves this goal if every accepted
    input imports to a crate satisfying
    `LinkedFrames` and `SourceChecked`. -/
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
