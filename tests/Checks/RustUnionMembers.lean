-- Local: Project a union with one member without separating overlapping alternatives.
import Rust.Translation.Projection.Caller
import Rust.Proofs.Coverage.Permissions
import Rust.Logic.Typing.Storage.Linear

namespace Tests.UnionMembers
open Rust Rust.Borrow.Places Rust.Translation Rust.Translation.Import

open Miri.MIR in
private def construct (fields : List Nat) (active : Option Nat := some 0)
    (operand := 1) (count := 1) (variant := 0) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let op := Operand.Copy ⟨1,#[]⟩
  let ctor := AggregateKind.Adt 41 variant #[] none active
  let st := Statement.mk info (.Assign ⟨2,#[]⟩ (.Aggregate ctor (Array.replicate count op)))
  let block : BasicBlock := ⟨#[st],⟨info,.Return⟩,false⟩
  ⟨"construct",0,#[.unit,.bool,.borrowUnion fields,.int .u8],
    ⟨.Runtime .Optimized,1,none,#[0,operand,2],#[block]⟩,#[]⟩

open Miri.MIR in
private def emitted (src : Rust.MIR.Function) : Option Bool := do
  let values ← (singleMemberUnions src).toOption
  let b ← values.body.basicBlocks[0]?
  let st ← b.statements[0]?
  let .Assign ⟨2,#[]⟩ (.Aggregate (.Adt 41 0 #[] none active) #[.Copy ⟨1,#[]⟩]) := st.kind | none
  guard (values.body.locals == src.body.locals && values.types.size == src.types.size)
  let some (.aggregate (.adt _ [1]) [1]) := values.types[2]? | return false
  return active.isNone

example : emitted (construct [1]) = some true := by decide +kernel
example : emitted (construct [1,1]) = some false := by decide +kernel
example : emitted (construct [1,3]) = some false := by decide +kernel
example : emitted (construct [1] none) = none := by decide +kernel
example : emitted (construct [1] (some 1)) = none := by decide +kernel
example : emitted (construct [1] (operand := 3)) = none := by decide +kernel
example : (singleMemberUnions (construct [1] (count := 0))).toOption.isNone := by decide +kernel
example : (singleMemberUnions (construct [1] (count := 2))).toOption.isNone := by decide +kernel
example : (singleMemberUnions (construct [1] (variant := 1))).toOption.isNone := by decide +kernel

open Miri.MIR in
private def path (fs : List Nat) (i : Nat) (t := 1) : Option Path :=
  (slotOf (construct fs) ⟨2,#[.Field i t]⟩).map Prod.snd

example : path [1] 0 = some (field 0) := by decide +kernel
example : path [1] 1 = none := by decide +kernel
example : path [1] 0 3 = none := by decide +kernel
example : path [1,1] 1 = path [1,1] 0 := by decide +kernel
example : path [1,3] 1 3 = some [] := by decide +kernel

open Miri.MIR in
private def normalized (view : Rust.MIR.Ty) : Option Path :=
  let src := construct [4]
  let src := {src with types := src.types ++ #[.ref .Not 1,view]}
  (slotOf src ⟨2,#[.Field 0 5]⟩).map Prod.snd

example : normalized (.ref .Not 1) = some (field 0) := by decide +kernel
example : normalized (.ref .Mut 1) = none := by decide +kernel
example : normalized (.ref .Not 3) = none := by decide +kernel

private def unchanged (member : Nat) (extra : Array Rust.MIR.Ty := #[]) : Bool :=
  let src := construct [member]
  let m := {src with types := src.types ++ extra}
  memberLayout m 2 (.borrowUnion [member]) == .borrowUnion [member]

example : !unchanged 1 := by decide +kernel
example : unchanged 0 := by decide +kernel
example : unchanged 4 := by decide +kernel
example : unchanged 4 #[.aggregate .never []] := by decide +kernel
example : unchanged 4 #[.array 1 0] := by decide +kernel
example : unchanged 1 #[.aggregate (.adt "union#2" [1]) [1]] := by decide +kernel

open Miri.MIR in
private def appendUse (m : Rust.MIR.Function) (kind : StatementKind) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let blocks := m.body.basicBlocks.map fun b =>
    {b with statements := b.statements.push ⟨info,kind⟩}
  {m with body := {m.body with basicBlocks := blocks}}

private def narrowed (m : Rust.MIR.Function) (extra : Array Rust.MIR.Ty := #[])
    (unresolved := false) :=
  ((uniformUnions {m with types := m.types ++ extra} fun _ => unresolved).toOption.bind emitted) ==
    some true

-- A constructor may select any member. Normalizing to one slot
-- must check the index and the operand, including later writes.
example : narrowed (construct [1,3]) = true := by decide +kernel
example : narrowed (construct [3,1] (some 1)) = true := by decide +kernel
example : narrowed (construct [1,3] (some 1)) = false := by decide +kernel
example : narrowed (construct [1,3] (some 2)) = false := by decide +kernel
example : narrowed (construct [1,3] none) = false := by decide +kernel
example : narrowed (construct [1,3] (count := 2)) = false := by decide +kernel
example : narrowed (construct [1,3] (variant := 1)) = false := by decide +kernel
example : narrowed (appendUse (construct [1,1])
    (.Assign ⟨2,#[]⟩ (.Aggregate (.Adt 41 0 #[] none (some 1)) #[.Copy ⟨1,#[]⟩]))) = false :=
  by decide +kernel

-- Only the original selected field can be projected. Equal member
-- types do not authorize a change of field.
private def selection (i : Nat) (t := 1) :=
  appendUse (construct [1,1]) (.PlaceMention ⟨2,#[.Field i t]⟩)

example : narrowed (selection 0) = true := by decide +kernel
example : narrowed (selection 1) = false := by decide +kernel
example : narrowed (selection 0 3) = false := by decide +kernel
example : narrowed (selection 0) #[.ref .Not 2] = false := by decide +kernel

-- Allow a whole, full-width transport. Exclude incoming storage,
-- representation observations and transmutation through a container.
example : narrowed (construct [1,3]) #[.ref .Not 2] = true := by decide +kernel
example : narrowed (construct [1,3]) #[.ref .Not 2] true = false := by decide +kernel
example : narrowed (construct [1,4]) #[.int .u16,.ref .Not 2] = false := by decide +kernel
example : narrowed (construct [1,4]) #[.int .u16] = true := by decide +kernel
example : narrowed (construct [1,3]) #[.raw .Not 2] = false := by decide +kernel
example : narrowed (construct [1,3]) #[.array 2 2,.layoutOf false 4 3] = false := by decide +kernel
example : narrowed (construct [1,3]) #[.array 2 2,.raw .Not 4] = false := by decide +kernel
example : narrowed (appendUse (construct [1,3])
    (.Assign ⟨1,#[]⟩ (.Cast .Transmute (.Copy ⟨2,#[]⟩) 1))) = false := by decide +kernel

private def incoming : Rust.MIR.Function :=
  let m := construct [1,3]
  {m with body := {m.body with argumentCount := 2}}

example : narrowed incoming = false := by decide +kernel
example : sameMember {construct [1] with types := #[.manuallyDrop 2,.manuallyDrop 2,.bool]}
  0 1 = true := by decide +kernel
example : sameMember {construct [1] with types := #[.manuallyDrop 2,.manuallyDrop 3,.bool,.bool]}
  0 1 = false := by decide +kernel

-- Separate local carriers still share one loan root per union. A read
-- of another full-width member is an explicit transmute. Partial views
-- must fit, and a subsequent whole use prevents the narrowing.
private def carrier (src : Rust.MIR.Function) : Option Nat := do
  let (m,vs) := localUnions src
  guard ((vs.lookup 2).isSome)
  m.body.locals[2]?

private def alternate (view : Nat) :=
  appendUse (construct [1,3])
    (.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨2,#[.Field 1 view]⟩) .No))

private def converts (src : Rust.MIR.Function) : Bool := Id.run do
  let some b := (localUnions src).1.body.basicBlocks[0]? | return false
  let some st := b.statements[1]? | return false
  return st.kind matches .Assign _ (.Cast .Transmute (.Copy ⟨2,#[]⟩) 3)

example : carrier (selection 1) = some 1 := by decide +kernel
example : carrier (selection 1 3) = none := by decide +kernel
example : carrier (selection 2) = none := by decide +kernel
example : converts (alternate 3) := by decide +kernel
example : !converts (alternate 1) := by decide +kernel
example : carrier (appendUse (selection 0) (.PlaceMention ⟨2,#[]⟩)) = none := by decide +kernel
example : carrier (appendUse (selection 0) (.PlaceMention ⟨1,#[.Index 2]⟩)) = none :=
  by decide +kernel
example : carrier (appendUse (selection 0) (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No))) =
    none := by decide +kernel
example : carrier incoming = none := by decide +kernel

private def partialView (wide : Bool) :=
  let m := construct [1,3]
  let m := {m with types := m.types.set! 1 (if wide then .int .u16 else .int .u8)}
  let m := {m with types := m.types.set! 3 (if wide then .int .u8 else .int .u16)}
  appendUse m (.PlaceMention ⟨2,#[.Field 1 3]⟩)

example : carrier (partialView true) = some 1 := by decide +kernel
example : carrier (partialView false) = none := by decide +kernel

-- The constant for a zero-sized argument may have no constructor.
-- The loan projection checks the read of an existing parameter.
open Miri.MIR in
private def elided (ty : Rust.MIR.Ty) (slot := 1) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let op := Operand.Constant ⟨⟨0⟩,none,.Val .ZeroSized slot⟩
  let st := Statement.mk info (.Assign ⟨2,#[]⟩ (.Aggregate .Tuple #[op]))
  let term := TerminatorKind.Call (.Constant ⟨⟨0⟩,none,.Val .ZeroSized 6⟩)
    #[⟨⟨0⟩,op⟩] ⟨0,#[]⟩ (some 1) .Continue .Normal ⟨0⟩
  ⟨"elided",0,#[.unit,ty,.aggregate .never [],.bool,.aggregate (.tuple 1) [1],
    .aggregate (.tuple 2) [2,3],.fnDef (.direct 0 [])],
    ⟨.Runtime .Optimized,1,none,#[0,1,4],#[⟨#[st],⟨info,term⟩,false⟩,⟨#[],⟨info,.Return⟩,false⟩]⟩,#[]⟩

open Miri.MIR in
private def reuses (m : Rust.MIR.Function) : Bool := Id.run do
  let some b := (restoreArguments m).body.basicBlocks[0]? | return false
  let some st := b.statements[0]? | return false
  let .Assign _ (.Aggregate .Tuple #[.Copy ⟨1,#[]⟩]) := st.kind | return false
  let .Call (.Constant _) #[⟨_,.Copy ⟨1,#[]⟩⟩] .. := b.terminator.kind | return false
  return true

open Miri.MIR in
private def restoredSlot (mutable replace : Bool) (other := false) (used := false)
    (value : Rust.MIR.Ty := .unit) (clean := true) : Bool := Id.run do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let p : Place := ⟨1,#[.Deref]⟩
  let term := TerminatorKind.Drop p 1 (if clean then .Cleanup 2 else .Continue) replace none
  let code := if used then #[Statement.mk info (.PlaceMention p)] else #[]
  let mut blocks : Array BasicBlock := #[⟨#[],⟨info,term⟩,false⟩,
    ⟨#[],⟨info,.Return⟩,false⟩,⟨code,⟨info,.UnwindResume⟩,true⟩]
  if other then blocks := blocks.push ⟨#[],⟨info,.Goto 2 #[]⟩,false⟩
  let m : Rust.MIR.Function := ⟨"restore",0,
    #[.unit,.ref (if mutable then .Mut else .Not) 2,value],
    ⟨.Runtime .Optimized,1,none,#[0,1],blocks⟩,#[]⟩
  let (out,_) := materializeLocals m {}
  return Projection.replacesPlace out p 1 (.Cleanup 2)

example : restoredSlot true true := by decide +kernel
example : !restoredSlot false true := by decide +kernel
example : !restoredSlot true false := by decide +kernel
example : !restoredSlot true true (other := true) := by decide +kernel
example : !restoredSlot true true (used := true) := by decide +kernel
example : !restoredSlot true true (value := .bool) := by decide +kernel
example : !restoredSlot true true (clean := false) := by decide +kernel

private def opaqueUnion := elided (.borrowUnion [2])

example : reuses (elided (.aggregate .never [])) := by decide +kernel
example : reuses opaqueUnion := by decide +kernel
example : !emptyType opaqueUnion 8 1 := by decide +kernel
example : !reuses (elided (.borrowUnion [2]) 2) := by decide +kernel
example : !reuses (elided (.borrowUnion [2,3])) := by decide +kernel
example : !reuses (elided (.borrowUnion [5])) := by decide +kernel
example : !reuses (elided (.borrowUnion [17])) := by decide +kernel
example : !reuses (elided (.borrowUnion [])) := by decide +kernel
example : !reuses (elided .unit) := by decide +kernel
example : !reuses (appendUse opaqueUnion (.StorageDead 1)) := by decide +kernel
example : !reuses (appendUse opaqueUnion (.PlaceMention ⟨1,#[]⟩)) := by decide +kernel
example : !reuses (appendUse opaqueUnion (.PlaceMention ⟨2,#[.Index 1]⟩)) := by decide +kernel
example : !reuses {opaqueUnion with body := {opaqueUnion.body with argumentCount := 0}} :=
  by decide +kernel


-- Equal-sized alternatives can require a stronger alignment than the
-- constructor. The selected storage has to admit all addressable views.
private def pairUnion : Rust.MIR.Function :=
  {construct [1,3] with types :=
    #[.unit,.aggregate (.tuple 2) [4,4],.borrowUnion [1,3],.int .u16,.int .u8]}

example : !fitsView pairUnion 1 3 := by decide +kernel
example : fitsView pairUnion 3 1 := by decide +kernel
example : storageCarrier pairUnion [1,3] 1 = 3 := by decide +kernel

private def marked (bytes alignment : Nat) : Bool :=
  let m := {pairUnion with types := pairUnion.types.set! 1 (.array 4 3)}
  match unionStorage m 2 1 [1,3] (bytes,alignment) with
  | some (.aggregate (.adt _ [2]) [1,5],some (.array 3 0)) => true
  | _ => false

example : marked 4 2 := by decide +kernel
example : !marked 3 2 := by decide +kernel
example : !marked 4 1 := by decide +kernel
example : !marked 8 4 := by decide +kernel
example : (unionStorage pairUnion 2 3 [1,3] (2,1)).isNone := by decide +kernel
example : (unionStorage pairUnion 2 3 [1,3] (2,0)).isNone := by decide +kernel

private def selectedRead (field : Nat) (move := false) :=
  let m := construct [1,1]
  let m := if move then appendUse m (.Assign ⟨1,#[]⟩ (.Use (.Move ⟨2,#[.Field 0 1]⟩) .No)) else m
  appendUse m (.Assign ⟨1,#[]⟩ (.Use (.Copy ⟨2,#[.Field field 1]⟩) .No))

example : (privateSelections (selectedRead 0) 2 [1,1]).isSome := by decide +kernel
example : (privateSelections (selectedRead 1) 2 [1,1]).isNone := by decide +kernel
example : (privateSelections (selectedRead 0 true) 2 [1,1]).isNone := by decide +kernel
example : (privateSelections (appendUse (selectedRead 0) (.PlaceMention ⟨2,#[]⟩)) 2 [1,1]).isNone :=
  by decide +kernel

private def projectedSelection (m : Rust.MIR.Function) : Bool :=
  let body := closedSelections m
  match body.types[2]? with
  | some (Rust.MIR.Ty.aggregate (.adt _ [1,1]) [1,1]) => true
  | _ => false

example : projectedSelection (selectedRead 0) := by decide +kernel
example : !projectedSelection (selectedRead 1) := by decide +kernel
example : !projectedSelection (selectedRead 0 true) := by decide +kernel
example : !projectedSelection (appendUse (selectedRead 0) (.PlaceMention ⟨2,#[]⟩)) :=
  by decide +kernel

-- Only a transitive by-value use can request an unsized opaque field
-- representation. Unused type entries and pointers do not suffice.
private def needed (owner : Nat) : Bool :=
  let m := construct [1,1]
  let m := {m with
    types := #[.unit,.borrowFamily,.aggregate (.tuple 1) [1],
      .array 2 1,.ref .Not 3,.aggregate (.tuple 1) [4]]
    body := {m.body with locals := #[0,owner]}}
  storedField m 1

example : needed 3 := by decide +kernel
example : !needed 0 := by decide +kernel
example : !needed 1 := by decide +kernel
example : !needed 4 := by decide +kernel
example : !needed 5 := by decide +kernel

open Miri.MIR in
private def reads (fields : List Nat) (e : Nat := 3) (whole := false) : Rust.MIR.Function :=
  let m := construct fields
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let read := fun k t => Statement.mk info
    (.Assign ⟨2,#[]⟩ (.Use (.Copy ⟨1,#[.Field k t]⟩) .No))
  let last := if whole then Statement.mk info
    (.Assign ⟨3,#[]⟩ (.Use (.Copy ⟨1,#[]⟩) .No)) else read 1 e
  let block : BasicBlock := ⟨#[read 0 3,last],⟨info,.Return⟩,false⟩
  {m with body := {m.body with locals := #[0,2,3,if whole then 2 else 3],basicBlocks := #[block]}}

example : observedMember (reads [3,3]) 2 [3,3] (1,1) = some (3,[1]) := by decide +kernel
example : observedMember (reads [3,3]) 2 [3,3] (2,1) = none := by decide +kernel
example : observedMember (reads [3,1] 1) 2 [3,1] (1,1) = none := by decide +kernel
example : observedMember (reads [3,3] 3 true) 2 [3,3] (1,1) = none := by decide +kernel

private def copied (whole : Bool) :=
  let m := reads [3,3] 3 whole
  let x : OpenItem := {
    name := m.name, definition := 0, dropBody := false
    types := m.types.map fun t => {display := "field", function := none, shape? := some t}
    constants := #[], storage := #[], spans := #[⟨"read",0,0⟩], scopes := 1, body := m.body}
  Coverage.memberCopies x m .whole

example : copied false = [(0,[])] := by decide +kernel
example : copied true = [] := by decide +kernel

example : Coverage.overlappingPlaces (reads [3,3]) = [(0,[])] := by decide +kernel
example : Coverage.overlappingPlaces (reads [3]) = [] := by decide +kernel

open Rust.Storage.Linear

-- Only the explicitly shared subobject can absorb a field selection.
example : overlapPath [(1,field 1)] 1 [] (field 1 ++ field 0) = field 1 := by decide +kernel
example : overlapPath [(1,field 1)] 1 [] (field 0 ++ field 1) = field 0 ++ field 1 := by decide +kernel
example : overlapPath [(1,[])] 2 [] (field 1) = field 1 := by decide +kernel
example : overlapPath [(1,[])] 1 [] [.behind,.left] = [.behind,.left] := by decide +kernel
-- A derived address consumes only its own suffix, preserving the pending base.
example : overlapPath [(1,field 1)] 1 (field 1) (field 0) = [] := by decide +kernel
example : overlapPath [(1,[])] 1 (field 1) (field 0) = field 0 := by decide +kernel

-- One physical slot is read even when different arms select different
-- members. A partial read or a write needs a different representation.
open Miri.MIR in
private def nestedInput (other := Rust.MIR.Ty.float .binary32) : Rust.MIR.Function :=
  let field := fun k e => Operand.Copy ⟨1,#[.Field 0 2,.Field k e]⟩
  let code := #[StatementKind.Assign ⟨2,#[]⟩ (.Use (field 0 3) .No),
    .Assign ⟨3,#[]⟩ (.Use (field 1 4) .No)]
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let b : BasicBlock := ⟨code.map (Statement.mk info),⟨info,.Return⟩,false⟩
  ⟨"nested",0,#[.unit,.aggregate (.tuple 1) [2],.borrowUnion [3,4],.int .i32,other],
    ⟨.Runtime .Optimized,1,none,#[0,1,3,4],#[b]⟩,#[]⟩

example : scalarMember nestedInput 2 [3,4] (4,4) == some (.int .i32) := by decide +kernel
example : (scalarMember nestedInput 2 [3,4] (4,1)).isNone := by decide +kernel
example : (scalarMember (nestedInput (.int .u8)) 2 [3,4] (4,4)).isNone := by decide +kernel
example : (scalarMember (appendUse nestedInput
    (.Assign ⟨1,#[.Field 0 2,.Field 1 4]⟩ (.Use (.Copy ⟨3,#[]⟩) .No)))
    2 [3,4] (4,4)).isNone := by decide +kernel

open Miri.MIR in
private def transported : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let st := Statement.mk info (.Assign ⟨2,#[]⟩ (.Cast .Transmute (.Move ⟨1,#[]⟩) 2))
  let b : BasicBlock := ⟨#[st],⟨info,.Return⟩,false⟩
  ⟨"transported",0,#[.unit,.raw .Not 3,.borrowUnion [4,0],.int .u8,.ref .Not 3],
    ⟨.Runtime .Optimized,1,none,#[0,1,2],#[b]⟩,#[]⟩

example : castStorage transported 2 (8,8) == some (.raw .Not 3) := by decide +kernel
example : (castStorage transported 2 (4,4)).isNone := by decide +kernel
example : (castStorage (appendUse transported
    (.Assign ⟨0,#[]⟩ (.Use (.Copy ⟨2,#[.Field 0 4]⟩) .No))) 2 (8,8)).isNone :=
  by decide +kernel

open Miri.MIR in
private def zeroUnion (e : Rust.MIR.Ty := .aggregate (.adt "Unit" [0]) []) : Rust.MIR.Function :=
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let drop := fun next unwind => TerminatorKind.Drop ⟨1,#[]⟩ next unwind false none
  let read := Statement.mk info (.PlaceMention ⟨1,#[]⟩)
  let b := fun code term clean => BasicBlock.mk code ⟨info,term⟩ clean
  ⟨"elided",0,#[.unit,.borrowUnion [2],e],
    ⟨.Runtime .Optimized,0,none,#[0,1],
      #[b #[] (drop 1 (.Cleanup 2)) false,b #[read] (drop 3 .Continue) false,
        b #[] (drop 3 .Unreachable) true,b #[] .Return false]⟩,#[]⟩

example : (elidedUnion zeroUnion 1 2 (0,1)).isSome := by decide +kernel
example : (elidedUnion zeroUnion 1 2 (0,8)).isNone := by decide +kernel
example : (elidedUnion (zeroUnion (.aggregate .never [])) 1 2 (0,1)).isNone := by decide +kernel
example : (elidedUnion (zeroUnion .bool) 1 2 (0,1)).isNone := by decide +kernel
example : (elidedUnion (appendUse zeroUnion (.StorageDead 1)) 1 2 (0,1)).isNone := by decide +kernel

private def definitions : Option (List Nat) := do
  let m := zeroUnion
  let repr ← elidedUnion m 1 2 (0,1)
  let (f,_) := materializeLocals {m with types := m.types.set! 1 repr} {}
  return f.body.basicBlocks.toList.map (·.statements.size)

example : definitions = some [1,2,1,0] := by decide +kernel

private def typeParameters : Rust.MIR.Function :=
  let m := alternate 3
  {m with
    parameters := 2
    body := {m.body with locals := #[3,1,2]}
    types := #[.unit,.param 0,.borrowUnion [1,3],.param 1]}

private def retainedField : Bool := Id.run do
  let some m := parameterCarrier typeParameters 2 [1,3] | return false
  let some b := m.body.basicBlocks[0]? | return false
  let some st := b.statements[1]? | return false
  return m.types[2]? == some (.aggregate (.tuple 1) [1]) &&
    (st.kind matches .Assign _ (.Cast .Transmute (.Copy ⟨2,#[.Field 0 1]⟩) 3))

example : retainedField := by decide +kernel
example : (parameterCarrier (appendUse typeParameters (.PlaceMention ⟨2,#[]⟩))
    2 [1,3]).isNone := by decide +kernel

-- A write to the only data member has the same canonical path in
-- the emitted value and the loan projection. Another field use,
-- including an inspection, must preclude the single-cell layout.
open Miri.MIR in
private def output (fields : List Nat) (observe : Bool := false) (index := 1) : Bool := Id.run do
  let info : SourceInfo := ⟨⟨0⟩,0⟩
  let dst := Place.mk 1 #[.Deref,.Field index 1]
  let code := #[Statement.mk info (.Assign dst (.Use (.Move ⟨2,#[]⟩) .No))]
  let code := if observe then code.push (Statement.mk info (.PlaceMention ⟨1,#[.Deref,.Field 0 0]⟩)) else code
  let m : Rust.MIR.Function := ⟨"output",1,#[.unit,.param 0,.borrowUnion fields,.raw .Mut 2],
    ⟨.Runtime .Optimized,2,none,#[0,3,1],#[⟨code,⟨info,.Return⟩,false⟩]⟩,#[]⟩
  let some next := outputMember m 2 fields | return false
  let some (.aggregate (.adt _ [1]) [1]) := next.types[2]? | return false
  return (next.body.basicBlocks[0]?.bind (·.statements[0]?)).any fun st =>
    st.kind matches .Assign ⟨1,#[.Deref,.Field 0 1]⟩ (.Use (.Move ⟨2,#[]⟩) .No)

example : output [0,1] := by decide +kernel
example : output [1,0,0] false 0 := by decide +kernel
example : !output [0,1] true := by decide +kernel
example : !output [0,1] false 0 := by decide +kernel
example : !output [1,1] := by decide +kernel

end Tests.UnionMembers
