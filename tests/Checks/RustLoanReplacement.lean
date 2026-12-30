-- Local: Exclusive loan succession consumes the old holder and every outdated alias.
import Rust.Translation.Projection.Routes

namespace Tests.LoanReplacement
open Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places Rattle.Typing

private def first : Loan := ⟨0,1,3,[.behind,.left],true⟩
private def next : Loan := ⟨1,2,7,[.behind,.right],true⟩
private def original : Environment where
  lookup s := if s == (0,[]) then some ⟨some (.input (0,[])),[],true⟩ else none
  active _ := none
  lenders s _ := if s == (0,[]) then [some (.input (5,[.left]))] else []

private def chain (a : Loan := first) (reserved : Bool := false) :=
  issue (issue original a reserved) next false

private def move : Route :=
  {arguments := [⟨(2,[]),true⟩],dest := (0,[]),links := [((2,[]),(0,[]))]}

private def keys (r : Route) := replacedKeys (chain) r

-- Moving the child into the original holder must retire both
-- dependencies, while preserving the input and every enclosing bound.
private def after := writeThrough (chain) move

example : keys move = [7,3] := by decide +kernel
example : (after.origins 0).map Origin.keys = some [] := by decide +kernel
example : (after.origins 0).bind Origin.root = some (.input (0,[])) := by decide +kernel
example : after.lenders (0,[]) (fun _ => some true) = [some (.input (5,[.left]))] := by decide +kernel
example : (after.origins 1).map Origin.valid = some false := by decide +kernel
example : (after.origins 2).isNone := by decide +kernel
example : ((expire (expire after 7) 3).origins 0).map Origin.valid = some true := by decide +kernel

-- A different holder, a copy, a merge or a partial remapping is not a succession.
example : keys {move with dest := (4,[]),links := [((2,[]),(4,[]))]} = [] := by decide +kernel
example : keys {move with arguments := [⟨(2,[]),false⟩]} = [] := by decide +kernel
example : keys {move with links := ((4,[]),(0,[])) :: move.links} = [] := by decide +kernel
example : keys {move with links := ((2,[.left]),(0,[.right])) :: move.links} = [] := by decide +kernel

-- A local lender, a shared or reserved loan, and a broken chain cannot
-- yield an independent reference. Nor may a publication or hole be lost.
example : replacedKeys (chain {first with path := [.left]}) move = [] := by decide +kernel
example : replacedKeys (chain {first with mutable := false}) move = [] := by decide +kernel
example : replacedKeys (chain first true) move = [] := by decide +kernel
example : replacedKeys (expire (chain) 3) move = [] := by decide +kernel
example : replacedKeys {(chain) with pins := [(3,some (6,[]))]} move = [] := by decide +kernel
example : replacedKeys {(chain) with holes := [(7,none)]} move = [] := by decide +kernel

-- One finite layer of a recursive reference type. Only the paths
-- declared by that type may inherit the opaque family's obligations.
private def recursive : Rust.MIR.Function :=
  ⟨"recursive",0,#[.unit,.ref .Mut 2,.aggregate (.tuple 1) [1]],
    ⟨.Runtime .Optimized,1,none,#[0,1,1],#[]⟩,#[]⟩

private def inner : Path := .behind :: field 0 ++ [.behind]
private def family : Slot := (0,inner ++ field 1)
private def extra : Slot := (0,inner ++ field 0)
private def view : Loan := ⟨0,2,9,inner,true⟩
private def observed : Slot := (2,.behind :: field 0)
private def recursiveEnv : Environment where
  unfoldings i := Rust.Translation.familyUnfoldings recursive i .whole
  lookup s := if s == family then some ⟨some (.input family),[3],true⟩ else none
  active _ := none
  lenders s _ := if s == family then [some (.input (4,[])),some (.input (5,[]))] else []

example : Family.sourcePath recursiveEnv view (field 0) = family.2 := by decide +kernel
example : Family.sourcePath recursiveEnv view (field 2) = inner ++ field 2 := by decide +kernel
example : ((issue recursiveEnv view false).lookup observed).map Origin.keys = some [3] := by decide +kernel
example : (issue recursiveEnv view false).lenders observed (fun _ => some true) =
    [some (.input (4,[])),some (.input (5,[]))] := by decide +kernel
example : ((issue (expire recursiveEnv 3) view false).lookup observed).map Origin.valid = some false := by
  decide +kernel

-- An inactive or expired concrete component cannot be revived from
-- an overlapping live declaration.
private def stale : Environment := {recursiveEnv with
  lookup := fun s => if s == extra then some ⟨none,[],false⟩ else recursiveEnv.lookup s}

example : ((issue stale view false).lookup observed).map Origin.valid = some false := by decide +kernel
example : (issue {recursiveEnv with absent := (· == extra)} view false).absent observed := by decide +kernel

example : keys {move with arguments := ⟨(5,[]),false⟩ :: move.arguments} = [7,3] := by decide +kernel
example : keys {move with arguments := ⟨(0,[]),false⟩ :: move.arguments} = [] := by decide +kernel
example : keys {move with arguments := ⟨(5,[]),true⟩ :: move.arguments} = [] := by decide +kernel

open Rust.Translation in
private def share (backwards : Bool) (same := true) : Option (List (Slot × Slot)) := do
  let f : Rust.MIR.Function := ⟨"shared",0,#[.unit,.ref .Not 2,.aggregate (.tuple 2) [1,1],
    .ref .Not 2],⟨.Runtime .Optimized,0,none,#[0,1,if same then 1 else 3],#[]⟩,#[]⟩
  let node : Slot := (1,.behind :: field 0)
  let (s,d) := if backwards then ((2,[]),node) else (node,(2,[]))
  return alignedLinks f .whole s d (← belowSlot f d)

private def marker : Slot := (1,inner ++ field 1)
private def nested (i : Nat) : Path := .behind :: field i
private def expected : List Path :=
  [nested 0,nested 0 ++ nested 1,nested 1,nested 1 ++ nested 1]

-- A hidden shared dependency is copied into all exposed members.
-- Folding the opposite way must retain *both* branches, including
-- the member whose ordinary path coincides with the marker path.
example : share false = some (((1,nested 0),(2,[])) ::
    expected.map (fun p => (marker,(2,p)))) := by decide +kernel
example : share true = some (((2,[]),(1,nested 0)) ::
    expected.map (fun p => ((2,p),marker))) := by decide +kernel
example : share false false ≠ share false true := by decide +kernel
example : share true false ≠ share true true := by decide +kernel
