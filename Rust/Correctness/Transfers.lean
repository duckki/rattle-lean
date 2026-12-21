-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rust.Logic.Transfers
public import Rust.BorrowSafety.Transfers
public import Rust.Correctness.Coverage

@[expose] public section
namespace Rust.Correctness

open Rattle Rattle.Language Rattle.Checker Rattle.Assertions Rattle.Ownership
  Rattle.Typing
open Rust.Borrow Rust.Borrow.Places Rust.Transfers

universe u
variable {D : Declarations} {R : Resources.{u}} {S : Setting R} {Z : Scene D S}
  (laws : HolderLaws Z) (s : Checker.State) (around : Around)
  (goal : Ends → Models → Prop)
  (f : Language.Function) (traces : Traces) (describes : Describes Use)
  (permissions : Local → Path → Permissions)

/-- The exact part of the access discipline visible in local execution. -/
def TransferInitialization : Prop :=
  Entry laws s around goal f
  → TypedBody Z.typing.frame f.body traces
  → Realized laws s around goal f
  → (Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))
      ↔ ∀ i,
          i < (local_types f).length
          → (fromEntry (decide (i < f.parameters.length)) (traces i)).isSome = true)

/-- The forward implication needs coverage of the actual trace. Extra
    conservative paths in the source evidence are harmless. -/
def TransferSafety : Prop :=
  Entry laws s around goal f
  → TypedBody Z.typing.frame f.body traces
  → (∀ i, i < (local_types f).length → describes f.body i (traces i))
  → Covered (some f) describes permissions
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

/-- With exact source traces and a possible entry, the extra Rust conditions
    are permissions and non-overlap with prior moves since the last write. -/
def TransferEquivalence : Prop :=
  Entry laws s around goal f
  → TypedBody Z.typing.frame f.body traces
  → (∀ i, i < (local_types f).length → ∀ xs, describes f.body i xs ↔ xs = traces i)
  → Realized laws s around goal f
  → (Covered (some f) describes permissions
      ↔ Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))
        ∧ ∀ i,
            i < (local_types f).length
            → Permitted (permissions i) (decide (i < f.parameters.length)) (traces i)
              ∧ NoReuse [] (traces i))

end Rust.Correctness
