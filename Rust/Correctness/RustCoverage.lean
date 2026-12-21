-- Local: Coverage of accepted safe Rust inputs by the linked, function-wide judgment.
module

public import Rust.BorrowSafety.Blocks
public import Rust.Translation.Borrow

@[expose] public section
namespace Rust.Correctness

open Borrow.Flow Borrow.Places Translation

def BlockCharacterization : Prop :=
  ∀ src f g, Checks src f g ↔ Matches src f g ∧ ∃ inv, InductiveBlocks src f g inv

/-- Every original function, including uncalled ones, must be present at
    its own index and satisfy one judgment for the entire function. -/
def CrateCoverage (crate : MIR.Crate) (facts : Nat → BorrowEvidence) :=
  (Rust.translate crate).isOk = true
  ∧ ∀ i,
      i < crate.size
      → ∃ f,
          linkedFunction crate i = some f ∧ Rust.BorrowSafe ((facts i).source crate i) f

/-- Acceptance concerns the original input. Failure to read MIR, lower a
    function or project its accesses cannot remove it from the domain. -/
def RustCoverage {Program : Type} (accepted : Program → Prop)
    (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence) :=
  ∀ p, accepted p → ∃ crate, read p = some crate ∧ CrateCoverage crate (facts p)

/-- Exactly the compiler and block-local obligations for universal coverage.
    No path bound, execution premise or borrow checker verdict occurs in
    the obligations on a translated program. -/
def UniversalRustCoverage : Prop :=
  ∀ {Program : Type} (accepted : Program → Prop)
    (read : Program → Option MIR.Crate) (facts : Program → Nat → BorrowEvidence),
    RustCoverage accepted read facts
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

end Rust.Correctness
