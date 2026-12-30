-- Local: Characterizations of the function-wide Rust borrow judgment.
module

public import Rust.Correctness.Compatibility.Loans
public import Rust.Logic.BorrowSafety.Analysis.Dataflow

@[expose] public section
namespace Rust.Correctness
open Rust.Borrow.Places Rust.Borrow.Flow
open Rattle.Language (local_types)

/-- The part of function-wide borrow safety determined by Rattle loan
    guards. Cross-local reference flow and source permissions stay explicit.
    Proved by `Rust.Borrow.Flow.function_characterization` in `Rust.Proofs.BorrowSafety.Function`. -/
def FunctionCharacterization : Prop :=
  ∀ src f,
    Rust.BorrowSafe src f
    ↔ ∃ g,
        Coherent src f g
        ∧ ∀ i,
            i < (local_types f).length
            → let ready := decide (i < f.parameters.length)
              LoanSafe (projection f g) f.body i ready
              ∧ ∀ xs, projection f g f.body i xs → Permitted (src.permissions i) ready xs

/-- Soundness and completeness for every annotated graph, including
    irreducible control flow, cleanup paths and cyclic reborrows.
    Proved by `Rust.Borrow.Flow.analysis_characterization` in `Rust.Proofs.BorrowSafety.Dataflow`. -/
def AnalysisCharacterization : Prop :=
  ∀ src f g, Checks src f g ↔ Matches src f g ∧ ∃ a, Analysis.Valid a src f g

end Rust.Correctness
