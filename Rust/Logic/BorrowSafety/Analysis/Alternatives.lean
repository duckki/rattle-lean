-- Local: Path-sensitive reference origins for Rust calls and indexed reads.
module

public import Rust.Logic.BorrowSafety.Function

@[expose] public section
namespace Rust.Borrow.Flow

-- Select one source for every destination component, preserving all
-- inputs, constraints and side effects. Independent selections deliberately
-- include every combination when no correlation information is available.
def combinations {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest =>
      let tails := combinations rest
      xs.flatMap fun x => tails.map (x :: ·)

def Route.candidates (r : Route) (d : Slot) :=
  r.links.filter (fun p => p.2 == d)

def Route.choices (r : Route) : List Route :=
  let slots := (r.links.map Prod.snd).eraseDups
  (combinations (slots.map r.candidates)).map fun links => {r with links}

abbrev Transfers := List (Nat × Route)

def choices (rs : Transfers) : List Transfers :=
  combinations (rs.map fun (n,r) => r.choices.map (n,·))

-- A block number below count is the common entry, with a successor
-- for each choice of origins. The copies all retain the original
-- accesses and return to the original successor entries. A back edge
-- thus makes a fresh choice, independently of every earlier visit.
def alternative (count b i : Nat) := b + count * (i + 1)

-- Whole rows preserve correlations between the returned references
-- and stores of a single branch. A missing or empty table fails closed.
abbrev Cases := Nat → Option (List Transfers)

def branchRows (cases : Cases) (count : Nat) (raw : Places.Graph Places.Event) (b : Nat)
    : Option (List Places.Event × List Nat) := do
  if b < count then
    let rows ← cases b
    guard (!rows.isEmpty)
    return ([],(List.range rows.length).map (alternative count b))
  else
    let (xs,next) ← raw (b % count)
    guard (next.all (· < count))
    return (xs,next)

def Source.branch (src : Source) (count : Nat) (cases : Cases) : Source :=
  {
    src with
      arm := fun b => if b < count then src.arm b else b
      accesses :=
        fun f => branchRows cases count (src.accesses f)
      routes :=
        fun b => do
          if b < count then return []
          (← cases (b % count))[b / count - 1]?
      returnsAt := fun b => !(b < count) && src.returnsAt (b % count)
  }

def Source.selections (src : Source) : Cases :=
  fun b => choices <$> src.routes b

def Source.alternatives (src : Source) (count : Nat) :=
  branchRows src.selections count

def Source.distinguish (src : Source) (count : Nat) :=
  src.branch count src.selections

end Rust.Borrow.Flow
