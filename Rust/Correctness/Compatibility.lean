-- Local: Rust borrow safety and Rattle entry safety for the same lowered bodies.
module

public import Rust.Correctness.Compatibility.Resources
public import Rust.Correctness.Coverage

@[expose] public section
namespace Rust.Correctness
open Rust.Translation Rust.Compatibility Rust.Coverage
open Rattle Rattle.Assertions Rattle.Triples.State Rattle.Checker Rattle.Ownership

variable {C : Type} {D : Language.Declarations} {interpret : C → Pred C}
  {claims : RunClaims} {contracts : Contracts C}
  {Z : Scene D (Stored.setting interpret D claims contracts)}
  (laws : HolderLaws Z) (s : Checker.State) (around : Around)
  (goal : Ends → Models → Prop)

/-- Rattle safety at the actual function entry, with Rattle's own result
    contract. No safety premise about the loop or enclosing function.
    Proved by `Rust.Compatibility.safety_compatibility` in `Rust.Proofs.Compatibility.Function`. -/
def SafetyCompatibility : Prop :=
  ∀ src f count,
    ResourcesFor laws s around goal src f count
    → Rust.BorrowSafe src f
    → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

/-- At each original index the very same typed item lowers to the function
    used by both judgments. Resource contracts are obligations on this
    particular target and are never transported as static loan facts.
    Proved by `Rust.Compatibility.module_compatibility` in `Rust.Proofs.Compatibility.Function`. -/
def ModuleCompatibility : Prop :=
  ∀ (c : MIR.Crate) (env : Nat → Structural.Interface) (facts : Nat → BorrowEvidence),
    (∀ src ∈ c, Structural.runtime src.body = true)
    → OpenCrateCoverage c env facts
    → ∃ m : TypedBody.Module,
        Structural.embedCrate (c.map MIR.Function.body) env = some m
        ∧ ∀ i src,
            c[i]? = some src
            → ∃ item f,
                m.items[i]? = some item
                ∧ m.lower[i]? = some (some f)
                ∧ Typed.lower_function (TypedBody.languageItems m.first) item.body
                  = some f
                ∧ Rust.BorrowSafe ((facts i).openSource c env i) f
                ∧ (ResourcesFor laws s around goal ((facts i).openSource c env i) f
                      src.body.basicBlocks.size
                    → Safe laws s around goal
                        (.about .to_go_on (.before_body f.body .in_function)))

end Rust.Correctness
