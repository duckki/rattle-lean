-- Local: Propose register bounds for dispatch rows dominated by a comparison.
module

public import Rust.Proofs.Coverage.Control

@[expose] public section
namespace Rust.Coverage.Ranges
open Rattle Rattle.Language Rattle.Sep.Statements Rattle.Denotation
open Rust.Storage.Linear Rust.Transfers Rust.Borrow.Flow

variable {D : Declarations}

/-- Carry a proposal only through rows where every predecessor supplies
    a compatible bound. Stop at redefinitions and at the dispatch entry. -/
def plan (F : Frame D) (s : Source) (f : Function) (count : Nat)
    (hints : Control.Hints) : List (Nat × Control.Links) := Id.run do
  let .seq _ (.seq (.loop (.seq (.switch _ arms) _)) _) := Storage.dispatchBody f.body | return []
  let keys := (Control.initial s f count hints).keys
  return Control.numericRows F s f keys arms hints.links (Control.divisors f)

def withBounds (F : Frame D) (s : Source) (f : Function) (count : Nat)
    (hints : Control.Hints) : Control.Hints :=
  let rows := plan F s f count hints
  {hints with trackBounds := true,localLinks := fun j => (rows.lookup j).getD []}

end Rust.Coverage.Ranges
