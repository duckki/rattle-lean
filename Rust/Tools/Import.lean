-- Local: Reflect the structured export as Lean data for kernel-checked proofs.
module

public import Rust.Translation.Import
public meta import Rust.Translation.Import
public meta import Lean.Elab.Term

meta import Lean.Elab.Deriving.ToExpr
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Meta.Tactic.AuxLemma

namespace Rust.Tools.Import
open Lean Rust.Translation.Import

meta section
open Miri.MIR
deriving instance ToExpr for IntegerKind
deriving instance ToExpr for BinOp
deriving instance ToExpr for UnOp
deriving instance ToExpr for Rattle.Ieee.Format
deriving instance ToExpr for Mutability
deriving instance ToExpr for Rust.MIR.Suspension
deriving instance ToExpr for Rust.MIR.Aggregate
deriving instance ToExpr for RuntimeChecks
deriving instance ToExpr for Rust.MIR.Initializer
deriving instance ToExpr for Rust.MIR.Callee
deriving instance ToExpr for Rust.MIR.Implementation
deriving instance ToExpr for Rust.MIR.Ty
deriving instance ToExpr for AnalysisPhase
deriving instance ToExpr for RuntimePhase
deriving instance ToExpr for MirPhase
deriving instance ToExpr for SpanRef
deriving instance ToExpr for Miri.MIR.SourceInfo
deriving instance ToExpr for ProjectionElem
deriving instance ToExpr for Place
deriving instance ToExpr for ConstPointer
deriving instance ToExpr for ScalarValue
deriving instance ToExpr for ConstValue
deriving instance ToExpr for MirConst
deriving instance ToExpr for ConstOperand
deriving instance ToExpr for Operand
deriving instance ToExpr for WithRetag
deriving instance ToExpr for BoundVarIndexKind
deriving instance ToExpr for BoundRegionKind
deriving instance ToExpr for LateParamRegionKind
deriving instance ToExpr for Region
deriving instance ToExpr for FakeBorrowKind
deriving instance ToExpr for MutBorrowKind
deriving instance ToExpr for BorrowKind
deriving instance ToExpr for RawPtrKind
deriving instance ToExpr for Safety
deriving instance ToExpr for PointerCoercion
deriving instance ToExpr for CoercionSource
deriving instance ToExpr for CastKind
deriving instance ToExpr for GenericArg
deriving instance ToExpr for AggregateKind
deriving instance ToExpr for Rvalue
deriving instance ToExpr for FakeReadCause
deriving instance ToExpr for ProjectionKind
deriving instance ToExpr for UserTypeProjection
deriving instance ToExpr for Variance
deriving instance ToExpr for CoveragePointKind
deriving instance ToExpr for HirId
deriving instance ToExpr for CoverageKind
deriving instance ToExpr for CopyNonOverlapping
deriving instance ToExpr for NonDivergingIntrinsic
deriving instance ToExpr for BackwardIncompatibleDropReason
deriving instance ToExpr for StatementKind
deriving instance ToExpr for Statement
deriving instance ToExpr for LoopHintAttr
deriving instance ToExpr for SwitchTarget
deriving instance ToExpr for SwitchTargets
deriving instance ToExpr for UnwindTerminateReason
deriving instance ToExpr for UnwindAction
deriving instance ToExpr for SpannedOperand
deriving instance ToExpr for CallSource
deriving instance ToExpr for CoroutineDesugaring
deriving instance ToExpr for CoroutineSource
deriving instance ToExpr for Movability
deriving instance ToExpr for CoroutineKind
deriving instance ToExpr for AssertKind
deriving instance ToExpr for InlineAsmMacro
deriving instance ToExpr for InlineAsmTemplatePiece
deriving instance ToExpr for InlineAsmArch
deriving instance ToExpr for InlineAsmRegOrRegClass
deriving instance ToExpr for InlineAsmOperand
deriving instance ToExpr for InlineAsmOptions
deriving instance ToExpr for InlineAsmTerminator
deriving instance ToExpr for TerminatorKind
deriving instance ToExpr for Terminator
deriving instance ToExpr for BasicBlock
deriving instance ToExpr for Body
deriving instance ToExpr for Rust.MIR.Promotion
deriving instance ToExpr for Rust.MIR.Function
deriving instance ToExpr for Rust.MIR.Iterators.Lazy.Kind
deriving instance ToExpr for Helper
deriving instance ToExpr for BinderKind
deriving instance ToExpr for Binder
deriving instance ToExpr for Bound
deriving instance ToExpr for Span
deriving instance ToExpr for Template
deriving instance ToExpr for LinkedDocument
deriving instance ToExpr for Rust.Translation.KnownCallEffect
deriving instance ToExpr for FunctionRef
deriving instance ToExpr for TypeRef
deriving instance ToExpr for Rust.Translation.Import.Storage
deriving instance ToExpr for RepeatLength
deriving instance ToExpr for StaticVariant
deriving instance ToExpr for OpenItem
deriving instance ToExpr for OpenDocument

-- Paths are relative to the Lean source. For incremental builds, declare
-- the JSON as a Lake input_file in the library's needs (see docs/rust.md).
public def readDoc {α : Type} (decode : String → Except String α)
    (path : Lean.TSyntax `str)
    : Lean.Elab.Term.TermElabM α := do
  let file := System.FilePath.mk (← readThe Lean.Core.Context).fileName
  let dir := file.parent.getD "."
  let text ← IO.FS.readFile (dir / path.getString)
  match decode text with
  | .ok d => return d
  | .error e => throwError "invalid MIR export {path}: {e}"

/-- Reflect a validated open document, with compiler identities available
    to the caller supplying the structural interface. -/
elab "rust_open% " path:str : term => do
  return toExpr (← readDoc parseOpen path)

/-- Decode a linked document. Apply `LinkedDocument.toCrate` to validate and
    resolve its indices. -/
elab "rust_mir% " path:str : term => do
  return toExpr (← readDoc Rust.Translation.Import.decodeLinked path)

/-- Decode the linked document and run `LinkedDocument.toCrate` during
    elaboration. The resulting Lean term contains the crate as constructor data. -/
elab "rust_crate% " path:str add:(num)? : term => do
  let doc ← readDoc Rust.Translation.Import.decodeLinked path
  match doc.toCrate (add.map (·.getNat)) with
  | .ok c => return toExpr c
  | .error msg => throwError "invalid MIR crate {path}: {msg}"

open Lean Meta Elab Tactic in
/-- Like `decide +kernel` for a closed universal theorem whose body
    reduces without inspecting its arguments. Abstract the arguments
    before asking the kernel to check the entire proof. -/
elab "rattle_uniform" : tactic => do
  closeMainGoalUsing `rattle_uniform fun expected _ => do
    let ty ← instantiateMVars expected
    if ty.hasFVar || ty.hasMVar then throwError "expected a closed goal"
    let value ← forallTelescope ty fun xs body => do
      mkLambdaFVars xs (← mkDecideProof body)
    let levels := (collectLevelParams {} ty).params.toList
    let name ← withOptions (Elab.async.set · false) do mkAuxLemma levels ty value
    return mkConst name (levels.map .param)

end
end Rust.Tools.Import
