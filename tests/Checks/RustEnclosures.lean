-- Local: Private storage keeps its lenders until unobserving cleanup.
import Rust.Proofs.Coverage.FlowGraph

namespace Tests.Enclosures
open Rust.Coverage Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places

private def modes : Modes := fun _ _ => {copyable := true,writable := true}
private def source (c : Enclosure) : Source where
  accesses := fun _ _ => none
  permissions := permissions modes
  reference := fun i => if i == 3 || i == 4 then some false else none
  outlivesResult := fun _ => False
  regions := {enclosure := c}

-- A second ordinary loan is still active. Reading it is legal before
-- ending the guard. Teardown may only inspect unrelated scalar flags.
private def check (keys : List Nat) (tail : List Step) : Bool :=
  let f : Rattle.Language.Function := ⟨⟨0,[]⟩,[.bool,.bool],.unit,[.unit,.non_null,.non_null],.skip⟩
  let steps := [Step.borrow ⟨0,3,7,[],false⟩,.borrow ⟨1,4,8,[],false⟩,.finish 0 7] ++ tail
  let s := {source {guards := keys} with
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none}
  (LoanPaths.confirm s f modes rfl 4 [(0,steps)]).isSome

example : check [] [.read 4 [] false] := by decide +kernel
example : check [7] [.read 4 [] false] = false := by decide +kernel
example : check [7] [.finish 1 8,.read 0 [] false] := by decide +kernel
example : check [7] [.finish 1 8,.borrow ⟨1,4,8,[],false⟩] = false := by decide +kernel

private def place : Slot := (3,[.behind,.left])
private def value : Slot := (4,[])
private def write : Route := {
  arguments := [⟨(3,[]),false⟩,⟨value,true⟩]
  dest := (2,[])
  links := []
  requires := [(value,.install place)] }

private def install (c : Enclosure) (cursor := false)
    (root : Option Root := none) (extra : List (Option Root) := []) (valid := true) :=
  let s := {source c with
    fields := fun i => if i == 3 then [(place.2,false)] else []
    interior := fun t => t == place}
  let e : Environment := {
    scope := some c
    lookup := fun t =>
      if t == (3,[]) || t == place then some ⟨none,[7],true⟩
      else if t == value then some ⟨root,[8],valid⟩ else none
    active := fun k =>
      if k == 7 then some ⟨⟨0,5,7,[],false⟩,false⟩
      else if k == 8 then some ⟨⟨1,4,8,[],cursor⟩,false⟩ else none
    lenders := fun t _ => if t == value then extra else []}
  (Origins.install s e write value place).isSome

private def contract : Enclosure := {holders := [3],guards := [7,8]}

example : install contract := by decide +kernel
example : install {contract with holders := []} = false := by decide +kernel
example : install {contract with guards := [7]} = false := by decide +kernel
example : install {contract with guards := [8]} = false := by decide +kernel
example : install contract (valid := false) = false := by decide +kernel
example : install contract (root := some (.input (1,[]))) = false := by decide +kernel
example : install contract (extra := [none]) = false := by decide +kernel
example : install contract true = false := by decide +kernel
example : install {contract with guards := [7],delegates := [(8,7)]} true := by decide +kernel
example : install {contract with guards := [7],delegates := [(8,9)]} true = false := by decide +kernel

-- A view supplied by a private guard can have a path that also
-- occurs inside the guard's own representation. Only a true parent
-- projection may overwrite that part of the guard.
private def reflected (c : Enclosure) (child : Nat) (root : Option Root) :=
  let e : Environment := {
    scope := some c
    lookup := fun t => if t == (3,[]) then some ⟨root,[7],true⟩ else none
    active := fun k => if k == 7 then some ⟨⟨0,child,7,[],true⟩,false⟩ else none }
  Flow.view e place (0,[.left])

example : reflected contract 5 none = (0,[.left]) := by decide +kernel
example : reflected contract 3 none = place := by decide +kernel
example : reflected contract 5 (some (.input (0,[]))) = place := by decide +kernel
example : reflected {} 5 none = place := by decide +kernel

end Tests.Enclosures
