-- Local: Reachable borrow environments at block boundaries and static edge blocks.
module

public import Rust.Logic.BorrowSafety.Analysis.Blocks

@[expose] public section
namespace Rust.Borrow.Flow
open Places

-- Keep all predecessor states, including distinct visits to a loop header.
-- Reachability itself imposes no safety condition.
inductive Arrives (g : Graph Step) (start : Point) : Nat → Point → Prop where
  | entry : Arrives g start 0 start
  | edge {i p xs next j}
    : Arrives g start i p → g i = some (xs,next) → j ∈ next
      → Arrives g start j (p.after xs)

-- A dispatch arm may account for several static blocks. Call cleanup,
-- tail-call normalization and origin selection introduce intermediate
-- blocks outside the range of the original program counter.
inductive Destination (arm : Nat → Nat) (g : Graph Step) (count : Nat)
    : List Nat → Point → Nat → Point → Prop where
  | direct {next p j} : j ∈ next → arm j < count → Destination arm g count next p j p
  | via {next p k xs rest j q}
    : k ∈ next → count ≤ arm k → g k = some (xs,rest)
      → Destination arm g count rest (p.after xs) j q → Destination arm g count next p j q

-- Logical slots are source slots, including temporaries introduced by the
-- borrow projection. Physical registers for the dispatcher are unrelated.
def Fits (g : Graph Step) (count : Nat) :=
  ∃ live : Nat → Prop,
    live 0
    ∧ ∀ i,
        live i
        → ∃ xs next,
            g i = some (xs,next)
            ∧ (∀ j ∈ next, live j)
            ∧ (∀ j u, (j,u) ∈ xs.flatMap Step.events → j < count)

end Rust.Borrow.Flow
