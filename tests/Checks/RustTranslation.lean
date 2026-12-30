-- Local: Regression proofs for the Rust adaptation of Rattle.
import Checks.Rust
import Rust.Translation.Projection.Routes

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
#guard !(Rust.translate #[source arg .CoroutineDrop]).isOk
private def assembly : InlineAsmTerminator :=
  ⟨
    .Asm,
    #[.String "nop"],
    #[],
    ⟨false,true,false,true,false,true,false,false,false⟩,
    #[],
    #[0],
    .Continue
  ⟩
#guard
  match Rust.translate #[source arg (.InlineAsm assembly)] with
  | .error message => message.contains "inline assembly"
  | .ok _ => false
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

-- The offset is in bytes. Both loading an indirect constant and
-- following a pointer into a promoted array must select the same u16.
private def constant (v : ConstValue) (t : TyId) :=
  Operand.Constant ⟨⟨0⟩,none,.Val v t⟩

private def promoted (off : Nat) (kind : Option Bool) :=
  let code : List StatementKind :=
    match kind with
    | none => [.Assign ⟨0,#[]⟩ (.Use (constant (.Indirect 0 off) 0) .Yes)]
    | some shared =>
        [
          .Assign ⟨1,#[]⟩
            (.Use (constant (.Scalar (.Ptr (.Allocation 0 off true shared))) 2) .Yes),
          .Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)
        ]
  let pointer : Rust.MIR.Ty := if kind == some true then .ref .Not 0 else .raw .Not 0
  let f := fixture 0 #[.int .u16,.array 0 2,pointer] #[0,2] code
  {f with promotions := #[⟨1,.array [81,513]⟩]}

#guard execute (promoted 0 none) == some (.returned (.int .u16 (.pos 81)))
#guard execute (promoted 2 none) == some (.returned (.int .u16 (.pos 513)))
#guard execute (promoted 2 (some true)) == some (.returned (.int .u16 (.pos 513)))
#guard execute (promoted 2 (some false)) == some (.returned (.int .u16 (.pos 513)))
#guard (result (promoted 1 none)).isNone
#guard (result (promoted 4 (some true))).isNone
#guard (routesAt (promoted 2 (some true)) {} 0).isSome
#guard (routesAt (promoted 4 (some true)) {} 0).isNone

-- Multiple uses of a named allocation agree on one initializer and
-- its write permission, even across functions.
private def named (name : String) (writable : Bool) (last : Nat) :=
  {
    promoted 2 (some true) with
      name := name
      promotions := #[⟨1,.named "WORDS" writable (.array [81,last])⟩]
  }
#guard
  execute (named "probe" false 513) [] #[named "other" false 513]
  == some (.returned (.int .u16 (.pos 513)))
#guard !(Rust.translate #[named "probe" false 513,named "other" false 0]).isOk
#guard !(Rust.translate #[named "probe" true 513]).isOk

private def emptyValue (variants : List Nat) :=
  fixture 0 #[.aggregate (.adt "Empty" variants) []] #[0]
    [.Assign ⟨0,#[]⟩ (.Use (constant .ZeroSized 0) .Yes)]
#guard execute (emptyValue [0]) matches some (.returned (.aggregate _ 0 _))
#guard (result (emptyValue [0,0])).isNone
#guard (result (emptyValue [])).isNone

private def addressConstant (width : Nat) :=
  fixture 0 #[.bool,.raw .Not 0] #[1]
    [.Assign ⟨0,#[]⟩ (.Use (constant (.Scalar (.Ptr (.Address 16 width))) 1) .Yes)]
#guard execute (addressConstant 8) == some (.returned (.ptr ⟨16,.no_provenance⟩))
#guard (result (addressConstant 4)).isNone

private def ownerHeader (data : TyId := 3) (target : TyId := 3) :=
  fixture 1 #[.bool,.boxed 0,.aggregate (.adt "Inner" [1]) [data],.raw .Not 0,
    .aggregate (.adt "Outer" [2]) [2,5],.unit,.raw .Not 5] #[target,1]
    [.Assign ⟨0,#[]⟩ (.Cast .Transmute (.Copy ⟨1,#[.Field 0 4,.Field 0 2]⟩) target)]

-- A thin owner already contains the address. Its wrapper fields are
-- absent from the emitted value and cannot be loaded as a product.
#guard execute (ownerHeader) [.ptr ⟨16,.no_provenance⟩] == some (.returned (.ptr ⟨16,.no_provenance⟩))
#guard (sourceEvents (ownerHeader) {} 0).map (·.1.head?) ==
  some (some (0,⟨Rust.Borrow.Places.field 0,.inspect⟩))
#guard boxPointer (ownerHeader 6) (.Cast .Transmute (.Copy ⟨1,#[.Field 0 4,.Field 0 2]⟩) 3)
  matches .Cast .Transmute ..
#guard boxPointer (ownerHeader 3 6) (.Cast .Transmute (.Copy ⟨1,#[.Field 0 4,.Field 0 2]⟩) 6)
  matches .Cast .Transmute ..

private def captured :=
  fixture 2 #[.bool,.aggregate (.closure 0 2) [0,0]] #[0,0,0,1]
    [
      .Assign ⟨3,#[]⟩ (.Aggregate (.CoroutineClosure 0 #[]) #[arg,.Move ⟨2,#[]⟩]),
      .Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[.Field 1 0]⟩) .Yes)
    ]
#guard execute captured [.bool false,.bool true] == some (.returned (.bool true))
#guard execute captured [.bool true,.bool false] == some (.returned (.bool false))

private def rangeWrite (lo hi : Nat) (fromEnd := false) :=
  fixture 2 #[.bool,.array 0 4,.array 0 2] #[0,1,2]
    [
      .Assign ⟨1,#[.Subslice lo hi fromEnd]⟩ (.Use (.Move ⟨2,#[]⟩) .No),
      .Assign ⟨0,#[]⟩
        (.Use (.Copy ⟨1,#[.Subslice 1 3 false,.ConstantIndex 1 2 false]⟩) .No)
    ]

private def bools (xs : List Bool) : Rattle.Language.Value :=
  .aggregate (.array_of (.scalar .bool) xs.length) 0
    (Rattle.Language.to_values (xs.map Rattle.Language.Value.bool))

#guard
  execute (rangeWrite 1 3) [bools [false,false,false,false],bools [false,true]]
  == some (.returned (.bool true))
#guard (result (rangeWrite 3 5)).isNone
#guard (result (rangeWrite 3 1)).isNone
#guard (result (rangeWrite 1 3 true)).isNone

-- CoerceShared has a same-layout contract. Rattle's transmute checks
-- the instantiated sizes and cannot turn one Boolean into a pair.
private def badCoercion (mode : Mutability) :=
  fixture 1 #[.bool,.aggregate (.adt "One" [1]) [0],.aggregate (.adt "Pair" [2]) [0,0]]
    #[2,0,1]
    [
      .Assign ⟨2,#[]⟩ (.Aggregate (.Adt 1 0 #[] none none) #[arg]),
      .Assign ⟨0,#[]⟩ (.Reborrow 2 mode ⟨2,#[]⟩)
    ]
#guard execute (badCoercion .Not) [.bool false] == some .faulted
#guard (result (badCoercion .Mut)).isNone

private def adjusted (toTy : Nat) :=
  fixture 1 #[.bool,.bool,.int .u8] #[1,0]
    [.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.OpaqueCast 1,.UnwrapUnsafeBinder toTy]⟩) .No)]
#guard execute (adjusted 0) [.bool true] == some (.returned (.bool true))
#guard (result (adjusted 2)).isNone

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
#guard execute (fixture 0 #[.unit] #[0,0] [.StorageDead 1]) matches some (.returned _)
#guard (result (fixture 0 #[.unit] #[0,0] [.StorageDead 2])).isNone
#guard execute (fixture 0 #[.unit] #[0,0] [.StorageLive 1]) matches some (.returned _)
#guard
  execute (fixture 0 #[.unit] #[0,0] [.StorageLive 1,.StorageLive 1])
  matches some (.returned _)

private def repeated :=
  fixture 1 #[.bool] #[0,0,0]
    [
      .StorageDead 2,
      .StorageLive 2,
      .Assign ⟨2,#[]⟩ (.Use arg .Yes),
      .StorageLive 2,
      .StorageDead 2,
      .StorageDead 2,
      .Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .Yes)
    ]
#guard execute repeated [.bool true] == some (.returned (.bool true))
#guard
  (sourceEvents repeated {} 0).map
    (fun (events,_) =>
      events.filter (fun (_,a) => a.action == .deinit))
  == some [(2,⟨[],.deinit⟩),(2,⟨[],.deinit⟩)]
-- Private storage may cross another scope. The next visit cannot
-- read the bytes written before StorageDead, even in the same block.
private def crossing (again : Bool) :=
  fixture 1 #[.bool] #[0,0,0,0]
    ([.StorageLive 2,.StorageLive 3,.Assign ⟨3,#[]⟩ (.Use arg .Yes),.StorageDead 2]
      ++ (if again then [.StorageDead 3,.StorageLive 3] else [])
      ++ [.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[]⟩) .Yes),.StorageDead 3])
#guard execute (crossing false) [.bool true] == some (.returned (.bool true))
#guard execute (crossing true) [.bool true] == some .faulted
#guard (sourceEvents (crossing false) {} 0).isSome

-- The first pointer is dangling while the second slot remains live.
-- Taking both addresses would make both allocations observable.
private def crossingPtr (both : Bool) :=
  fixture 1 #[.bool,.raw .Not 0] #[0,0,0,0,1,1]
    ([
        .StorageLive 2,
        .Assign ⟨2,#[]⟩ (.Use arg .Yes),
        .Assign ⟨4,#[]⟩ (.RawPtr .Const ⟨2,#[]⟩),
        .StorageLive 3
      ]
      ++ (if both then [.Assign ⟨5,#[]⟩ (.RawPtr .Const ⟨3,#[]⟩)] else [])
      ++ [
        .StorageDead 2,
        .Assign ⟨0,#[]⟩ (.Use (.Copy ⟨4,#[.Deref]⟩) .Yes),
        .StorageDead 3
      ])
#guard execute (crossingPtr false) [.bool true] == some .faulted
#guard execute (crossingPtr true) [.bool true] == some .faulted

-- Address formation evaluates the pointer and the index but leaves
-- the final place alone. Accesses outside the scope have no projection.
#guard
  sourceEvents
    (fixture 2 #[.unit,.bool,.int .usize,.array 1 3,.ref .Not 3] #[0,4,2]
      [.PlaceMention ⟨1,#[.Deref,.Index 2]⟩])
    {} 0
  == some ([(0,⟨[],.inspect⟩),(1,⟨[],.copy⟩)],[])
#guard
  sourceEvents
    (fixture 1 #[.unit,.bool] #[0,1,1]
      [.StorageLive 2,.Intrinsic (.Assume (.Copy ⟨1,#[]⟩)),.StorageDead 2])
    {} 0
  == some ([(0,⟨[],.copy⟩),(2,⟨[],.deinit⟩)],[])
#guard
  (sourceEvents
    (fixture 0 #[.unit] #[0,0] [.StorageLive 1,.StorageDead 1,.PlaceMention ⟨1,#[]⟩]) {}
    0).isNone
#guard
  (sourceEvents
    (fixture 1 #[.unit,.bool,.int .usize,.array 1 3] #[0,3,2]
      [.StorageLive 2,.StorageDead 2,.FakeRead .ForIndex ⟨1,#[.Index 2]⟩])
    {} 0).isNone

private def bb (st : List StatementKind) (kind : TerminatorKind) (cleanup := false)
    : BasicBlock :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  ⟨st.toArray.map (⟨info,·⟩),⟨info,kind⟩,cleanup⟩

private def flow (blocks : Array BasicBlock) :=
  let f := fixture 1 #[.bool,.raw .Not 0] #[0,0,0,1,0] []
  {f with body := {f.body with basicBlocks := blocks}}

private def save : List StatementKind :=
  [
    .StorageLive 2,
    .Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .Yes),
    .Assign ⟨3,#[]⟩ (.RawPtr .Const ⟨2,#[]⟩)
  ]

private def loadSaved := StatementKind.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[.Deref]⟩) .Yes)

-- A repeated live marker frees the allocation behind the saved pointer.
private def restart :=
  flow #[bb (save ++ [.StorageLive 2,.Assign ⟨2,#[]⟩ (.Use arg .Yes),loadSaved]) .Return]
#guard execute restart [.bool true] == some .faulted

-- Redundant and implicit releases must shift reference routes exactly
-- as they shift the access trace. The loan key remains the statement ID.
private def repeatRoute :=
  fixture 1 #[.bool,.ref .Not 0] #[1,0,0,1]
    [
      .StorageLive 2,
      .StorageLive 2,
      .Assign ⟨3,#[]⟩ (.Ref .Erased .Shared ⟨1,#[]⟩),
      .Assign ⟨0,#[]⟩ (.Use (.Copy ⟨3,#[]⟩) .Yes)
    ]
#guard (routesAt repeatRoute {} 0).map (·.map Prod.fst) == some [3]
#guard
  (sourceEvents repeatRoute {} 0).map (fun (events,_) => events.take 2)
  == some [(2,⟨[],.deinit⟩),(0,⟨[],.share 3⟩)]

private def branch (yes no : Nat) :=
  TerminatorKind.SwitchInt (.Copy ⟨1,#[]⟩) ⟨#[.Case 1 yes],no⟩

-- A pointer remains live across the back edge and an inner allocation.
private def loopScope :=
  flow
    #[
      bb save (.Goto 1 #[]),
      bb [.StorageLive 4] (branch 2 3),
      bb [.Assign ⟨1,#[]⟩ (.UnaryOp .Not (.Copy ⟨1,#[]⟩)),.StorageDead 4] (.Goto 1 #[]),
      bb [loadSaved,.StorageDead 4,.StorageDead 2] .Return
    ]
#guard execute loopScope [.bool true] == some (.returned (.bool true))
#guard execute loopScope [.bool false] == some (.returned (.bool false))

-- Opposite orders for two private temporaries can meet at a join.
private def crossJoin :=
  flow
    #[
      bb [] (branch 1 2),
      bb [.StorageLive 2,.StorageLive 4] (.Goto 3 #[]),
      bb [.StorageLive 4,.StorageLive 2] (.Goto 3 #[]),
      bb
        [
          .Assign ⟨4,#[]⟩ (.Use arg .Yes),
          .StorageDead 2,
          .Assign ⟨0,#[]⟩ (.Use (.Move ⟨4,#[]⟩) .Yes),
          .StorageDead 4
        ]
        .Return
    ]
#guard execute crossJoin [.bool true] == some (.returned (.bool true))
#guard execute crossJoin [.bool false] == some (.returned (.bool false))

-- Two entries to one scope share the continuation. Reusing the same
-- variable in a subsequent scope cannot revive a stale raw pointer.
private def joinedScope (second stale : Bool) :=
  flow
    #[
      bb [] (branch 1 2),
      bb save (.Goto 3 #[]),
      bb (if second then save else []) (.Goto 3 #[]),
      bb
        (if stale then
            [
              .StorageDead 2,
              .StorageLive 2,
              .Assign ⟨2,#[]⟩ (.Use arg .Yes),
              loadSaved,
              .StorageDead 2
            ]
          else
            [loadSaved,.StorageDead 2])
        .Return
    ]
#guard execute (joinedScope true false) [.bool true] == some (.returned (.bool true))
#guard execute (joinedScope true false) [.bool false] == some (.returned (.bool false))
#guard execute (joinedScope true true) [.bool false] == some .faulted
-- The join has two distinct physical entries. On the second path the
-- saved pointer was never initialized. Only that execution faults.
#guard execute (joinedScope false false) [.bool true] == some (.returned (.bool true))
#guard execute (joinedScope false false) [.bool false] == some .faulted
#guard (sourceEvents (joinedScope false false) {} 3).isNone

private def optionalStorage :=
  flow
    #[
      bb [] (branch 1 2),
      bb save (.Goto 3 #[]),
      bb [] (.Goto 3 #[]),
      bb [.StorageDead 2,.Assign ⟨0,#[]⟩ (.Use arg .Yes)] .Return
    ]
#guard execute optionalStorage [.bool true] == some (.returned (.bool true))
#guard execute optionalStorage [.bool false] == some (.returned (.bool false))

private def cleanupScope :=
  flow
    #[
      bb save (.Assert (.Copy ⟨1,#[]⟩) true .NullPointerDereference 1 (.Cleanup 2)),
      bb [loadSaved,.StorageDead 2] .Return,
      bb [loadSaved,.StorageDead 2] .UnwindResume true
    ]
#guard execute cleanupScope [.bool true] == some (.returned (.bool true))
#guard execute cleanupScope [.bool false] matches some (.aborted _)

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
#guard execute (tail true) [.bool true] #[invert] == some (.returned (.bool false))

-- Evaluating a tail argument reads the caller's stack. Dereferencing a
-- pointer to that same allocation from inside the callee must fault.
private def tailScope (passPointer : Bool) :=
  let callee := Operand.Constant ⟨⟨0⟩,none,.Val .ZeroSized 2⟩
  let input := if passPointer then 3 else 2
  fixture 1 #[.bool,.raw .Not 0,.fnDef (.direct 1 [])] #[0,0,0,1]
    (.PlaceMention ⟨0,#[]⟩ :: save)
    (.TailCall callee #[⟨⟨0⟩,.Move ⟨input,#[]⟩⟩] ⟨0⟩)

private def readPtr :=
  {
    fixture 1 #[.bool,.raw .Not 0] #[0,1]
        [.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨1,#[.Deref]⟩) .Yes)] with
      name := "readPtr"
  }
#guard execute (tailScope false) [.bool false] #[invert] == some (.returned (.bool true))
#guard execute (tailScope true) [.bool true] #[readPtr] == some .faulted
#guard sourceEvents (tail false) {} 0 == some ([(0,⟨[],.move⟩),(1,⟨[],.write⟩)],[1])
#guard sourceEvents (tail false) {} 1 == some ([(1,⟨[],.move⟩)],[])

private def clear (tag : Nat) :=
  fixture 0 #[.bool,.ref .Not 0,.aggregate .option [1]] #[2]
    [.SetDiscriminant ⟨0,#[]⟩ tag]
#guard (result (clear 0)).isSome
-- A tag cannot manufacture a missing reference payload.
#guard execute (clear 1) == some .faulted
#guard (result (clear 2)).isNone
#guard
  routesAt (clear 0) {} 0
  == some [(0,⟨[],(0,[]),[],[],[(0,.right :: Rust.Borrow.Places.field 0)],[],none⟩)]

end Tests.Rust.Translation
