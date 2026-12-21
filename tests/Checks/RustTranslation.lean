-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.Rust
import Rust.Translation.Routes

namespace Tests.Rust.Translation
open Miri.MIR

-- A typed identity body, independent of rustc's text format.
def source (arg : Operand) (term : TerminatorKind := .Return) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩, 0⟩
  let assign : Statement := ⟨info, .Assign ⟨0, #[]⟩ (.Use arg .Yes)⟩
  let block : BasicBlock := ⟨#[assign], ⟨info, term⟩, false⟩
  ⟨"identity", 1, #[.param 0], ⟨.Runtime .Optimized, 1, none, #[0, 0], #[block]⟩,#[]⟩

def result (f : Rust.MIR.Function) : Option Rattle.Language.Function := do
  let mir ← (Rust.translate #[f]).toOption
  return (← mir.functions.head?).item

-- Copy obligations are separate from the execution of a read.
#guard result (source (.Copy ⟨1, #[]⟩)) == some Tests.Rust.identity
#guard result (source (.Move ⟨1, #[]⟩)) == some Tests.Rust.identity

def arg : Operand := .Move ⟨1, #[]⟩

#guard (Rust.translate #[source (.Copy ⟨2, #[]⟩)]).isOk == false
#guard (Rust.translate #[source arg (.Goto 3 #[])]).isOk == false
#guard !(Rust.translate #[source arg (.Drop ⟨1, #[]⟩ 0 (.Cleanup 0) false none)]).isOk
#guard !(Rust.translate #[source arg (.Drop ⟨1, #[]⟩ 0 .Continue false (some 0))]).isOk
#guard (Rust.translate #[source arg (.Yield arg 0 ⟨1, #[]⟩ none)]).isOk == false
#guard
  (Rust.translate
    #[source arg (.Assert arg true .NullPointerDereference 0 (.Cleanup 0))]).isOk
  == false

-- The typed body distinguishes copy and move. Both lower to the same MIR.
private def typed (arg : Operand) := (Rust.TypedBody.ofCrate #[source arg]).toOption

private def firstOperand (arg : Operand) : Option Rattle.Typed.Operand := do
  let [f] := (← typed arg).functions | none
  let .seq _ (.scope _ (.seq _ (.assign 1 (.operand op)) _)) _ := f.body | none
  return op

#guard firstOperand arg matches some (.move 0)
#guard firstOperand (.Copy ⟨1,#[]⟩) matches some (.copy 0)
#guard (typed arg).map (·.lower) == (typed (.Copy ⟨1,#[]⟩)).map (·.lower)

#guard (typed arg).map (·.lower) == some [some Tests.Rust.identity]

#guard !(Rust.TypedBody.assemble #[source arg] [none]).isOk
#guard !(Rust.TypedBody.assemble #[source arg] []).isOk

private def statementBody (st : StatementKind) (target : TerminatorKind := .Return)
    : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let blocks : Array BasicBlock :=
    #[
      ⟨#[⟨info,st⟩],⟨info,target⟩,false⟩,
      ⟨#[],⟨info,.Return⟩,false⟩,
      ⟨#[],⟨info,.Unreachable⟩,false⟩
    ]
  ⟨
    "primitive",
    0,
    #[.unit,.bool,.raw .Not 1,.raw .Mut 1,.int .usize],
    ⟨.Runtime .Optimized,4,none,#[0,1,2,3,4],blocks⟩,
    #[]
  ⟩

private def byteCopy (dst : Nat) :=
  StatementKind.Intrinsic
    (.CopyNonOverlapping ⟨.Copy ⟨2,#[]⟩,.Copy ⟨dst,#[]⟩,.Copy ⟨4,#[]⟩⟩)

#guard (result (statementBody (byteCopy 3))).isSome
#guard (result (statementBody (byteCopy 2))).isNone
#guard (result (statementBody (.Intrinsic (.Assume (.Copy ⟨1,#[]⟩))))).isSome
#guard (result (statementBody (.Intrinsic (.Assume (.Copy ⟨4,#[]⟩))))).isNone

-- Ghost edges are checked statically and never dispatched at runtime.
#guard
  result (statementBody .Nop (.FalseEdge 1 2))
  == result (statementBody .Nop (.Goto 1 #[]))
#guard (result (statementBody .Nop (.FalseEdge 1 3))).isNone
#guard
  (Rust.Translation.sourceEvents (statementBody .Nop (.FalseEdge 1 2)) {} 0)
  == some ([],[1,2])

end Tests.Rust.Translation

namespace Tests.Rust.Translation
open Miri.MIR _root_.Rust.Translation

private def fixture (args : Nat) (types : Array Rust.MIR.Ty) (slots : Array TyId)
    (code : List StatementKind) (term : TerminatorKind := .Return)
    : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let block : BasicBlock := ⟨code.toArray.map (⟨info,·⟩),⟨info,term⟩,false⟩
  ⟨"probe",0,types,⟨.Runtime .Optimized,args,none,slots,#[block]⟩,#[]⟩

private def execute (f : Rust.MIR.Function) (args : List Rattle.Language.Value := [])
    (others : Rust.MIR.Crate := #[])
    : Option Rattle.Machine.Outcome := do
  let mir ← (Rust.translate (#[f] ++ others)).toOption
  let (out,[]) ← (mir.interpret "probe" 2000 args).toOption | none
  return out

private def scopedRead (dead : Bool) :=
  let last := StatementKind.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[.Deref]⟩) .Yes)
  fixture 1 #[.bool,.raw .Not 0] #[0,0,0,1]
    ([
        .StorageLive 2,
        .PlaceMention ⟨2,#[]⟩,
        .Assign ⟨2,#[]⟩ (.Use arg .Yes),
        .Assign ⟨3,#[]⟩ (.RawPtr .Const ⟨2,#[]⟩)
      ]
      ++ if dead then [.StorageDead 2,last] else [last,.StorageDead 2])

-- Address formation before initialization cannot read the pointee.
-- Ending storage must invalidate the saved pointer before the load.
#guard execute (scopedRead false) [.bool true] == some (.returned (.bool true))
#guard execute (scopedRead true) [.bool true] == some .faulted
#guard (result (fixture 0 #[.unit] #[0,0] [.StorageDead 1])).isNone
#guard (result (fixture 0 #[.unit] #[0,0] [.StorageLive 1])).isNone
#guard
  (result
    (fixture 0 #[.unit] #[0,0,0]
      [.StorageLive 1,.StorageLive 2,.StorageDead 1,.StorageDead 2])).isNone

private def flag (t : RuntimeChecks)
    (extra : Array Rust.MIR.Ty := #[.checks true false true]) :=
  fixture 0 (#[.bool] ++ extra) #[0] [.Assign ⟨0,#[]⟩ (.Use (.RuntimeChecks t) .No)]

#guard execute (flag .UbChecks) == some (.returned (.bool true))
#guard execute (flag .ContractChecks) == some (.returned (.bool false))
#guard execute (flag .OverflowChecks) == some (.returned (.bool true))
#guard (result (flag .UbChecks #[])).isNone
#guard (result (flag .UbChecks #[.checks false false true,.checks true true true])).isNone

private def tail (storage : Bool) :=
  let callee := Operand.Constant ⟨⟨0⟩,none,.Val .ZeroSized 1⟩
  fixture 1 #[.bool,.fnDef (.direct 1 [])] #[0,0]
    (if storage then [.PlaceMention ⟨1,#[]⟩] else [])
    (.TailCall callee #[⟨⟨0⟩,arg⟩] ⟨0⟩)

private def invert :=
  {fixture 1 #[.bool] #[0,0] [.Assign ⟨0,#[]⟩ (.UnaryOp .Not arg)] with name := "invert"}
#guard execute (tail false) [.bool true] #[invert] == some (.returned (.bool false))
#guard !(Rust.translate #[tail true,invert]).isOk
#guard sourceEvents (tail false) {} 0 == some ([(0,⟨[],.move⟩),(1,⟨[],.write⟩)],[1])
#guard sourceEvents (tail false) {} 1 == some ([(1,⟨[],.move⟩)],[])

private def clear (tag : Nat) :=
  fixture 0 #[.bool,.ref .Not 0,.aggregate .option [1]] #[2]
    [.SetDiscriminant ⟨0,#[]⟩ tag]
#guard (result (clear 0)).isSome
#guard (result (clear 1)).isNone
#guard (result (clear 2)).isNone
#guard
  routesAt (clear 0) {} 0
  == some [(0,⟨[],(0,[]),[],[],[(0,.right :: Rust.Borrow.Places.field 0)],[]⟩)]

end Tests.Rust.Translation
