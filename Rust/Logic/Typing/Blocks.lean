-- Local: A common induction principle for typing lowered control flow.
module

public import Rust.Logic.BorrowSafety.Analysis.Paths

@[expose] public section
namespace Rust
open Borrow.Flow Borrow.Places Rattle.Language

/-- Source rows can share a lowered arm. The key determines where incoming
    states join. Synthetic edge rows are consumed by their predecessor.
    The instruction relation receives the invariant for checking transfers. -/
def TypedBlocks {State : Type} (src : Source) (f : Function)
    (emitted : Nat → Prop) (key : Nat → Nat) (start : State)
    (block : (Nat → State → Prop) → Nat → List Event → List Nat → State → Prop) :=
  ∃ incoming : Nat → State → Prop,
    incoming 0 start
    ∧ ∀ j prior events next,
        emitted j
        → Reaches (src.accesses f) j prior
        → src.accesses f j = some (events,next)
        → ∀ state, incoming (key j) state → block incoming j events next state

end Rust
