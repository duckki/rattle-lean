-- Local: Replay whole-value writes carrying a single exclusive reborrow.
import Rust.Proofs.Coverage.LoanPaths
import Rust.Translation.Projection.Routes

namespace Tests.ProductLoans
open Rust.Coverage Rust.Borrow Rust.Borrow.Flow Rust.Borrow.Places

private def target : Rattle.Language.Function :=
  ⟨⟨0,[]⟩,[.non_null],.unit,[.unit,.named 0],.skip⟩

private def path := field 0

private structure Settings where
  wrapped : Bool := false
  copyable : Bool := false
  key : Nat := 7
  shorter : Bool := false
  sibling : Bool := false
  conditional : Bool := false
  other : Bool := false

private def check (v : Settings) (after : List Step) : Bool :=
  let pre := if v.wrapped then path else []
  let modes : Modes := fun i p => {
    copyable := i == 0 && p.isEmpty && v.copyable
    writable := false
    exclusive := fun k => i == 0 && p == pre ++ [.behind] && k == v.key }
  let a : Loan := ⟨0,2,7,pre ++ [.behind],true⟩
  let op := Step.borrowProduct a pre (if v.other then field 1 else path)
  let steps := op :: after
  let src : Source := {
    accesses := fun _ i => if i == 0 then some (steps.flatMap Step.source,[]) else none
    returnsAt := fun _ => false
    permissions := permissions modes
    reference := fun i => if i == 0 && !v.wrapped then some true else none
    fields := fun i =>
      if i == 0 && v.wrapped then [(path,true)]
      else if i == 2 then [(path,true)] ++ (if v.sibling then [(field 1,false)] else [])
      else []
    variants := fun s => if s.1 == 2 && v.conditional then [[]] else []
    regions := {region := fun s => some (if s.1 == 0 && v.shorter then 1 else 0)}
    outlivesResult := fun _ => False}
  (LoanPaths.confirm src target modes rfl 4 [(0,steps)]).isSome

private def child := Step.inspect 2 path
private def owner := Step.inspect 0 []
private def finish := Step.finish 0 7

-- The owner can be used again only after the child is finished.
example : check {} [child,finish,owner] = true := by decide +kernel
example : check {} [owner,child] = false := by decide +kernel
example : check {} [finish,child] = false := by decide +kernel
example : check {key := 8} [child] = false := by decide +kernel
example : check {shorter := true} [child] = false := by decide +kernel
example : check {sibling := true} [child] = false := by decide +kernel
example : check {conditional := true} [child] = false := by decide +kernel
example : check {other := true} [child] = false := by decide +kernel
example : ∀ copyable : Bool,
    check {wrapped := true,copyable} [child,finish,owner] = copyable := by decide +kernel

open Miri.MIR Rust.Translation in
private def projected (last : Bool) : Option (List Event × List (Nat × Route)) := do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let pack : Statement := ⟨info,.Assign ⟨2,#[]⟩ (.Aggregate .Tuple #[.Copy ⟨1,#[]⟩])⟩
  let move : Statement := ⟨info,.Assign ⟨0,#[]⟩ (.Use (.Move ⟨2,#[]⟩) .No)⟩
  let f : Rust.MIR.Function :=
    ⟨"pack",0,#[.bool,.ref .Mut 0,.aggregate (.tuple 1) [1]],
      ⟨.Runtime .Optimized,1,none,#[2,1,2],#[⟨#[pack,move],⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let policy : BorrowInfo := {productBlocks := [0], moved := fun _ n => last && n == 0}
  let (events,_) ← sourceEvents f policy 0
  return (events,← routesAt f policy 0)

-- The route following the packed loan starts after the expanded write.
-- Final uses keep their original move and both transfer offsets.
private def assignment (last : Bool) : Option (List Access × List Nat) := do
  let (events,routes) ← projected last
  return (events.map (·.2.action),routes.map Prod.fst)

example : assignment false = some ([.inspect,.lend 1,.write,.move,.write,.move],[3]) :=
  by decide +kernel
example : assignment true = some ([.move,.write,.move,.write,.move],[0,2]) :=
  by decide +kernel

end Tests.ProductLoans
