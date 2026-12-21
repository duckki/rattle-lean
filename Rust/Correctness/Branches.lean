-- Local: Correctness statements for the Rust adaptation of Rattle.
module

public import Rust.Logic.Branches
public import Rust.Correctness.Coverage

@[expose] public section
namespace Rust.Correctness
open Rattle Rattle.Language Rattle.Checker Rattle.Ownership Rattle.Typing
open Rust.Borrow Rust.Borrow.Places Rust.Transfers

def BranchSafety {D : Declarations} {R : Assertions.Resources} {S : Setting R}
    {Z : Scene D S} (laws : HolderLaws Z) (s : Checker.State) (around : Around)
    (goal : Ends → Models → Prop) (f : Language.Function) (pc : Local) (arms : Arms)
    (xs : List Traces) (desc : Describes Use)
    (permissions : Local → Path → Permissions) :=
  Entry laws s around goal f → f.body = (toBlock pc 0 ⨾ .loop (dispatch pc arms) ⨾ .skip)
  → Routes Z.typing.frame pc arms (toBlock pc 0 ⨾ .skip) xs
  → (∀ x ∈ xs, ∀ i, i < (local_types f).length → desc f.body i (x i))
  → Covered (some f) desc permissions
  → Safe laws s around goal (.about .to_go_on (.before_body f.body .in_function))

end Rust.Correctness
