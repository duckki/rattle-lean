-- Local: Repeated receiver traversals and indexed disjoint loans.
import Rust.Translation.Projection.Caller

namespace Tests.ReceiverChains
open Rust Rust.Translation Rust.Translation.Import Miri.MIR

private def info : SourceInfo := ⟨⟨0⟩,0⟩

private def frame (code : List StatementKind) (exclusive := true)
    (later : List StatementKind := []) : Rust.MIR.Function :=
  let block := fun st => BasicBlock.mk ((st : List StatementKind).map (Statement.mk info)).toArray
    ⟨info,.Return⟩ false
  ⟨"receivers",0,#[.unit,.ref (if exclusive then .Mut else .Not) 2,.aggregate (.tuple 2) [3,3],
     .ref .Mut 4,.array 5 3,.bool,.ref .Mut 5,.int .usize],
    ⟨.Runtime .Optimized,1,none,#[0,1,3,6,3,6,7],#[block code,block later]⟩,#[]⟩

private def read (j field : Nat) : StatementKind :=
  .Assign ⟨j,#[]⟩ (.Use (.Copy ⟨1,#[.Deref,.Field field 3]⟩) .No)

private def pick (j offset : Nat) : StatementKind :=
  .Assign ⟨j+1,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨j,#[.Deref,.ConstantIndex offset 3 false]⟩)

private def repeated (field := 0) (exclusive := true) (later : List StatementKind := []) :=
  frame [read 2 0,pick 2 0,read 4 field,pick 4 1] exclusive later

private def code (m : Rust.MIR.Function) :=
  (((shareReceivers m).body.basicBlocks[0]?).map (·.statements.toList.map (·.kind))).getD []

example : code (repeated) = [read 2 0,pick 2 0,.Nop,
    .Assign ⟨5,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨2,#[.Deref,.ConstantIndex 1 3 false]⟩)] :=
  by decide +kernel
example : (code (repeated 1))[2]? = some (read 4 1) := by decide +kernel
example : (code (repeated 0 false))[2]? = some (read 4 0) := by decide +kernel
example : (code (repeated 0 true [.PlaceMention ⟨4,#[]⟩]))[2]? = some (read 4 0) :=
  by decide +kernel
example : (code (repeated 0 true
    [.Assign ⟨5,#[]⟩ (.Ref .Erased .Shared ⟨3,#[]⟩)]))[2]? = some (read 4 0) :=
  by decide +kernel
example : (code (frame [read 2 0,pick 2 0,.Nop,read 4 0,pick 4 1]))[3]? = some (read 4 0) :=
  by decide +kernel

private def update (dst src : Nat) : StatementKind :=
  .Assign ⟨dst,#[.Deref,.ConstantIndex 0 3 false]⟩
    (.Use (.Copy ⟨src,#[.Deref,.ConstantIndex 0 3 false]⟩) .No)

example : code (frame [read 2 0, read 4 0, update 2 4]) =
    [read 2 0, .Nop, update 2 2] := by decide +kernel
example : code (frame [read 2 0, read 4 0, update 4 2]) =
    [read 2 0, .Nop, update 2 2] := by decide +kernel
example : (code (frame [read 2 0, read 4 1, update 2 4]))[1]? = some (read 4 1) :=
  by decide +kernel
example : (code (frame [read 2 0, read 4 0, update 2 4] true [.PlaceMention ⟨2,#[]⟩]))[1]? =
    some (read 4 0) := by decide +kernel

private def init : StatementKind :=
  .Assign ⟨6,#[]⟩ (.Use (.Constant ⟨⟨0⟩,none,.Val (.Scalar (.Int 1 8)) 7⟩) .Yes)

private def select : Place := ⟨2,#[.Deref,.Index 6]⟩
private def indexed (later : List StatementKind := []) :=
  frame [read 2 0,pick 2 0,init,.Assign ⟨5,#[]⟩ (.Ref .Erased (.Mut .Default) select)] true later

example : literalIndex (indexed) 6 = some 1 := by decide +kernel
example : literalIndex (indexed [init]) 6 = none := by decide +kernel
example : literalIndex (indexed [.StorageDead 6]) 6 = none := by decide +kernel
example : literalIndex (indexed [.Assign ⟨4,#[]⟩ (.Ref .Erased (.Mut .Default) ⟨6,#[]⟩)]) 6 = none :=
  by decide +kernel
example : (projectPlace (indexed) select).map (fun (reads,(_,p)) => (reads.map (·.slot),p)) =
    some ([(6,[])],.behind :: elementSlot 1) := by decide +kernel
example : !fixedIndices (indexed [init]) := by decide +kernel

example : fixedIndices (frame [read 2 0,init,
    .Assign ⟨5,#[]⟩ (.Ref .Erased (.Mut .TwoPhaseBorrow) select)]) := by decide +kernel

-- A destination or a diagnostic can be the only indexed place.
-- A variable index on either edge prevents splitting the array.
private def withTerm (t : TerminatorKind) (initial : List StatementKind := []) :=
  let m := frame initial
  let endBlock : BasicBlock := ⟨#[],⟨info,t⟩,true⟩
  {m with body := {m.body with basicBlocks := m.body.basicBlocks.push endBlock}}

private def callInto : TerminatorKind :=
  .Call (.Copy ⟨0,#[]⟩) #[] select (some 0) .Unreachable .Normal ⟨0⟩

example : !fixedIndices (withTerm callInto) := by decide +kernel
example : fixedIndices (withTerm callInto [init]) := by decide +kernel
example : !fixedIndices (withTerm (.Yield (.Copy ⟨1,#[]⟩) 0 select none)) := by decide +kernel
example : !fixedIndices (withTerm (.Assert (.Copy ⟨1,#[]⟩) true
    (.BoundsCheck (.Copy ⟨6,#[]⟩) (.Copy select)) 0 .Continue)) := by decide +kernel

end Tests.ReceiverChains
