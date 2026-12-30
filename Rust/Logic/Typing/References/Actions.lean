-- Local: Recover simultaneous reference transfers from the source route table.
module

public import Rust.Logic.BorrowSafety.Analysis.Paths

@[expose] public section
namespace Rust.References
open Rust.Borrow.Flow Rust.Borrow.Places

/-- Each action is either a source access or an entire simultaneous transfer.
    A loan end has no source action. -/
abbrev Action := Event ⊕ Route

/-- Route offsets count source events from the beginning of the row.
    A checked projection guarantees that offsets and route contents agree. -/
def actions (n : Nat) (raw : List Event) : List (Nat × Route) → List Action
  | [] => raw.map Sum.inl
  | (i,r) :: rest =>
      (raw.take (i - n)).map Sum.inl
      ++ .inr r :: actions (i + r.events.length) (raw.drop (i - n + r.events.length)) rest

end Rust.References
