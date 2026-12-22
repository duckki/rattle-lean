-- Local: Derive the wire format from the pinned lean-miri syntax without modifying vendor files.
module

public import Lean.Data.Json
public import Rust.Translation.MIR

@[expose] public section
namespace Rust.Translation.Import
open Lean (FromJson ToJson)
open Miri.MIR

local instance : ToJson Char := ⟨fun c => .str (String.singleton c)⟩

local instance : FromJson Char :=
  ⟨fun j => do
    let [c] := (← j.getStr?).toList | throw "expected one character"
    return c⟩

deriving instance FromJson, ToJson for IntegerKind
deriving instance FromJson, ToJson for BinOp
deriving instance FromJson, ToJson for UnOp
deriving instance FromJson, ToJson for Rattle.Ieee.Format
deriving instance FromJson, ToJson for Mutability
deriving instance FromJson, ToJson for Rust.MIR.Suspension
deriving instance FromJson, ToJson for Rust.MIR.Aggregate
deriving instance FromJson, ToJson for RuntimeChecks
deriving instance FromJson, ToJson for Rust.MIR.Initializer
deriving instance FromJson, ToJson for Rust.MIR.Callee
deriving instance FromJson, ToJson for Rust.MIR.Implementation
deriving instance FromJson, ToJson for Rust.MIR.Ty
deriving instance FromJson, ToJson for AnalysisPhase
deriving instance FromJson, ToJson for RuntimePhase
deriving instance FromJson, ToJson for MirPhase
deriving instance FromJson, ToJson for SpanRef
deriving instance FromJson, ToJson for SourceInfo
deriving instance FromJson, ToJson for ProjectionElem
deriving instance FromJson, ToJson for Place
deriving instance FromJson, ToJson for ConstPointer
deriving instance FromJson, ToJson for ScalarValue
deriving instance FromJson, ToJson for ConstValue
deriving instance FromJson, ToJson for MirConst
deriving instance FromJson, ToJson for ConstOperand
deriving instance FromJson, ToJson for Operand
deriving instance FromJson, ToJson for WithRetag
deriving instance FromJson, ToJson for BoundVarIndexKind
deriving instance FromJson, ToJson for BoundRegionKind
deriving instance FromJson, ToJson for LateParamRegionKind
deriving instance FromJson, ToJson for Region
deriving instance FromJson, ToJson for FakeBorrowKind
deriving instance FromJson, ToJson for MutBorrowKind
deriving instance FromJson, ToJson for BorrowKind
deriving instance FromJson, ToJson for RawPtrKind
deriving instance FromJson, ToJson for Safety
deriving instance FromJson, ToJson for PointerCoercion
deriving instance FromJson, ToJson for CoercionSource
deriving instance FromJson, ToJson for CastKind
deriving instance FromJson, ToJson for GenericArg
deriving instance FromJson, ToJson for AggregateKind
deriving instance FromJson, ToJson for Rvalue
deriving instance FromJson, ToJson for FakeReadCause
deriving instance FromJson, ToJson for ProjectionKind
deriving instance FromJson, ToJson for UserTypeProjection
deriving instance FromJson, ToJson for Variance
deriving instance FromJson, ToJson for CoveragePointKind
deriving instance FromJson, ToJson for HirId
deriving instance FromJson, ToJson for CoverageKind
deriving instance FromJson, ToJson for CopyNonOverlapping
deriving instance FromJson, ToJson for NonDivergingIntrinsic
deriving instance FromJson, ToJson for BackwardIncompatibleDropReason
deriving instance FromJson, ToJson for StatementKind
deriving instance FromJson, ToJson for Statement
deriving instance FromJson, ToJson for LoopHintAttr
deriving instance FromJson, ToJson for SwitchTarget
deriving instance FromJson, ToJson for SwitchTargets
deriving instance FromJson, ToJson for UnwindTerminateReason
deriving instance FromJson, ToJson for UnwindAction
deriving instance FromJson, ToJson for SpannedOperand
deriving instance FromJson, ToJson for CallSource
deriving instance FromJson, ToJson for CoroutineDesugaring
deriving instance FromJson, ToJson for CoroutineSource
deriving instance FromJson, ToJson for Movability
deriving instance FromJson, ToJson for CoroutineKind
deriving instance FromJson, ToJson for AssertKind
deriving instance FromJson, ToJson for InlineAsmMacro
deriving instance FromJson, ToJson for InlineAsmTemplatePiece
deriving instance FromJson, ToJson for InlineAsmArch
deriving instance FromJson, ToJson for InlineAsmRegOrRegClass
deriving instance FromJson, ToJson for InlineAsmOperand
deriving instance FromJson, ToJson for InlineAsmOptions
deriving instance FromJson, ToJson for InlineAsmTerminator
deriving instance FromJson, ToJson for TerminatorKind
deriving instance FromJson, ToJson for Terminator
deriving instance FromJson, ToJson for BasicBlock
deriving instance FromJson, ToJson for Body
deriving instance FromJson, ToJson for Rust.MIR.Promotion
deriving instance FromJson, ToJson for Rust.MIR.Function

abbrev Result := Except String

/-- Both forms carry the same pin. Round-trip the decoded value to reject
    unexpected fields, including those nested inside MIR constructors. -/
def decode {α : Type} [FromJson α] [ToJson α] (text : String) : Result α := do
  let json ← Lean.Json.parse text
  let schema : String ← json.getObjValAs? String "schema"
  unless schema == "rust-mir-1" do
    throw s!"unsupported MIR schema {schema}"
  let compiler ← json.getObjValAs? String "compiler"
  let target ← json.getObjValAs? String "target"
  unless compiler == "20ddd01716a87c0fcf06ae4752d85a4abc15bcdf" && !target.isEmpty do
    throw "wrong compiler or missing target"
  let doc : α ← Lean.fromJson? json
  unless json == Lean.toJson doc do
    throw "unexpected fields in MIR document"
  return doc

end Rust.Translation.Import
