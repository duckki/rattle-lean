-- Local: Extract access and transfer sites from the vendored lean-miri runtime syntax.
module

public import Rust.Translation.Import.Open

@[expose] public section
namespace Rust.Translation.Projection
open Miri.MIR

/-- A use of a MIR place or of a local's storage. Place projections retain compiler indices,
    including the index locals and pointer crossings needed to compute an address. -/
inductive PlaceUse where
  | copy (place : Place)
  | move (place : Place)
  | copyForDeref (place : Place)
  | borrow (region : Region) (kind : BorrowKind) (place : Place)
  | reborrow (type : TyId) (mutability : Mutability) (place : Place)
  | rawAddress (kind : RawPtrKind) (place : Place)
  | discriminant (place : Place)
  | write (place : Place)
  | writeDiscriminant (place : Place) (variant : VariantIndex)
  | storageLive (id : LocalId)
  | storageDead (id : LocalId)
  | fakeRead (place : Place)
  | mention (place : Place)
  | ascribeUserType (place : Place)
  | dropHint (place : Place)
  | drop (place : Place)
  | returnValue
deriving Repr, DecidableEq

/-- Storage boundaries and the implicit return use name a whole
    local. All other uses retain their complete projection. -/
def PlaceUse.place : PlaceUse → Place
  | .copy p | .move p | .copyForDeref p | .borrow _ _ p | .reborrow _ _ p
  | .rawAddress _ p | .discriminant p | .write p | .writeDiscriminant p _
  | .fakeRead p | .mention p | .ascribeUserType p | .dropHint p | .drop p => p
  | .storageLive j | .storageDead j => ⟨j,#[]⟩
  | .returnValue => ⟨0,#[]⟩

/-- A local can occur as the base of a place, as an index, or at a storage boundary. -/
def PlaceUse.mentions (i : LocalId) (use : PlaceUse) : Bool :=
  use.place.localId == i || use.place.projection.any fun
    | .Index j => i == j
    | _ => false

/-- The operation whose value origins or memory effects may need to be resolved. A call
    destination is assigned on the normal return edge, when present. Assembly outputs and
    coroutine resume assignments stay with the operations that determine when they occur. -/
inductive TransferSite where
  | assign (destination : Place) (value : Rvalue)
  | setDiscriminant (place : Place) (variant : VariantIndex)
  | copyNonOverlapping (args : CopyNonOverlapping)
  | drop (place : Place) (target : BasicBlockId) (unwind : UnwindAction)
    (replace : Bool) (asyncDrop : Option BasicBlockId)
  | call (function : Operand) (arguments : Array SpannedOperand) (destination : Place)
    (target : Option BasicBlockId) (unwind : UnwindAction)
  | tailCall (function : Operand) (arguments : Array SpannedOperand)
  | yieldValue (value : Operand) (resume : BasicBlockId) (resumeArgument : Place)
    (drop : Option BasicBlockId)
  | asm (site : InlineAsmTerminator)
  | returnValue
deriving Repr, DecidableEq

structure Site where
  uses : List PlaceUse := []
  /-- Operands of an assertion's diagnostic payload, kept apart from its condition. -/
  diagnosticUses : List PlaceUse := []
  transfer : Option TransferSite := none
deriving Repr, DecidableEq

structure BlockSites where
  statements : Array Site
  terminator : Site

/-- Block and statement indices line up with the input body. The original item supplies the
    types, constants, spans, and control-flow metadata referenced by the extracted sites. -/
structure BodySites where
  item : Import.OpenItem
  blocks : Array BlockSites

def operandUses : Operand → List PlaceUse
  | .Copy p => [.copy p]
  | .Move p => [.move p]
  | .Constant _ | .RuntimeChecks _ => []

def rvalueUses : Rvalue → List PlaceUse
  | .Use op _ | .Repeat op _ | .Cast _ op _ | .UnaryOp _ op | .WrapUnsafeBinder op _ =>
      operandUses op
  | .Ref region kind p => [.borrow region kind p]
  | .RawPtr kind p => [.rawAddress kind p]
  | .Reborrow ty mutability p => [.reborrow ty mutability p]
  | .CopyForDeref p => [.copyForDeref p]
  | .Discriminant p => [.discriminant p]
  | .BinaryOp _ lhs rhs => operandUses lhs ++ operandUses rhs
  | .Aggregate _ ops => ops.toList.flatMap operandUses
  | .ThreadLocalRef _ => []

def statementSite : StatementKind → Site
  | .Assign p v => ⟨rvalueUses v ++ [.write p], [], some (.assign p v)⟩
  | .SetDiscriminant p v => ⟨[.writeDiscriminant p v], [], some (.setDiscriminant p v)⟩
  | .Intrinsic (.CopyNonOverlapping args) =>
      ⟨
        operandUses args.source ++ operandUses args.destination ++ operandUses args.count,
        [],
        some (.copyNonOverlapping args)
      ⟩
  | .Intrinsic (.Assume op) => {uses := operandUses op}
  | .StorageLive id => {uses := [.storageLive id]}
  | .StorageDead id => {uses := [.storageDead id]}
  | .FakeRead _ p => {uses := [.fakeRead p]}
  | .PlaceMention p => {uses := [.mention p]}
  | .AscribeUserType p _ _ => {uses := [.ascribeUserType p]}
  | .BackwardIncompatibleDropHint p _ => {uses := [.dropHint p]}
  | .Coverage _ | .ConstEvalCounter | .Nop => {}

def diagnosticUses : AssertKind → List PlaceUse
  | .BoundsCheck lhs rhs | .Overflow _ lhs rhs | .MisalignedPointerDereference lhs rhs =>
      operandUses lhs ++ operandUses rhs
  | .OverflowNeg op
  | .DivisionByZero op
  | .RemainderByZero op
  | .InvalidEnumConstruction op =>
      operandUses op
  | .ResumedAfterReturn _
  | .ResumedAfterPanic _
  | .ResumedAfterDrop _
  | .NullPointerDereference
  | .NullReferenceConstructed => []

def asmInputUses : InlineAsmOperand → List PlaceUse
  | .In _ input | .InOut _ _ input _ => operandUses input
  | .Out .. | .Const _ | .SymFn _ | .SymStatic _ | .Label _ => []

def terminatorSite : TerminatorKind → Site
  | .Call fn args dst target unwind _ _ =>
      ⟨
        operandUses fn ++ args.toList.flatMap (fun arg => operandUses arg.operand),
        [],
        some (.call fn args dst target unwind)
      ⟩
  | .TailCall fn args _ =>
      ⟨
        operandUses fn ++ args.toList.flatMap (fun arg => operandUses arg.operand),
        [],
        some (.tailCall fn args)
      ⟩
  | .Drop p target unwind replace asyncDrop =>
      ⟨[.drop p], [], some (.drop p target unwind replace asyncDrop)⟩
  | .InlineAsm site => ⟨site.operands.toList.flatMap asmInputUses, [], some (.asm site)⟩
  | .Yield value resume arg drop =>
      ⟨operandUses value, [], some (.yieldValue value resume arg drop)⟩
  | .Return => ⟨[.returnValue], [], some .returnValue⟩
  | .SwitchInt op _ => {uses := operandUses op}
  | .Assert condition _ message _ _ =>
      {uses := operandUses condition, diagnosticUses := diagnosticUses message}
  | .Goto ..
  | .UnwindResume
  | .UnwindTerminate _
  | .Unreachable
  | .CoroutineDrop
  | .FalseEdge ..
  | .FalseUnwind .. => {}

end Rust.Translation.Projection

namespace Rust.Translation.Import
open Projection

/-- Extract the borrow-relevant syntax of an open body without resolving its type or call
    parameters. Every MIR statement and terminator has a site in the result. -/
def OpenItem.extractBorrow (item : OpenItem) : BodySites :=
  ⟨
    item,
    item.body.basicBlocks.map
      fun block =>
        ⟨
          block.statements.map (fun stmt => statementSite stmt.kind),
          terminatorSite block.terminator.kind
        ⟩
  ⟩

def OpenDocument.extractBorrow (doc : OpenDocument) : Array BodySites :=
  doc.bodies.map OpenItem.extractBorrow

end Rust.Translation.Import
