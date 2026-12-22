-- Local: Shared reference and control-flow validation for Rust 1.100.1 runtime MIR.
module

public import Rust.Translation.Import.Codec
public import Rust.Translation.Structural

@[expose] public section
namespace Rust.Translation.Import
open Lean (FromJson ToJson)
open Miri.MIR

structure Span where
  file : String
  lo : Nat
  hi : Nat
deriving FromJson, ToJson

-- Open bodies refer to compiler types and constants in separate tables.
-- Linked bodies have an executable type table containing const arguments.
inductive Tables where
  | compiler (types constants : Nat)
  | linked (size : Nat) (types : Array Rust.MIR.Ty)

def Tables.typeCount : Tables → Nat
  | .compiler n _ => n
  | .linked _ ts => ts.size

structure BodyRefs where
  body : Body
  spans : Array Span
  scopes : Nat
  allocations : Nat
  tables : Tables

namespace BodyRefs
variable (f : BodyRefs)

def span (s : SpanRef) : Result Unit := do
  unless s.id < f.spans.size do
    throw "invalid span index"

def info (s : SourceInfo) : Result Unit := do
  f.span s.span
  unless s.scope < f.scopes do
    throw "invalid scope"

def checkType (i : Nat) : Result Unit := do
  unless i < f.tables.typeCount do
    throw s!"invalid type index {i}"

def checkPlace (p : Place) : Result Unit := do
  for step in p.projection do
    match step with
    | .Field _ t | .OpaqueCast t | .UnwrapUnsafeBinder t => f.checkType t
    | _ => pure ()

def checkInput (x : Operand) : Result Unit := do
  match x with
  | .Copy p | .Move p => f.checkPlace p
  | .Constant ⟨s,_,.Val v ty⟩ =>
      f.span s
      f.checkType ty
      match v with
      | .Scalar (.Ptr (.Allocation i ..)) | .Slice i _ | .Indirect i _ =>
          unless i < f.allocations do
            throw "invalid allocation index"
      | .Scalar (.Int n w) =>
          unless [1,2,4,8,16].contains w && n < 2 ^ (8 * w) do
            throw "invalid scalar width"
      | _ => pure ()
  | .RuntimeChecks _ => pure ()

def localType (x : Operand) : Option TyId :=
  match x with
  | .Move p | .Copy p => if p.projection.isEmpty then f.body.locals[p.localId]? else none
  | _ => none

def checkFunction (size id : Nat) : Result Unit := do
  unless id < size do
    throw "invalid function index"

def statement (s : Statement) : Result Unit := do
  f.info s.sourceInfo
  match s.kind with
  | .Assign p r =>
      f.checkPlace p
      let dest := if p.projection.isEmpty then f.body.locals[p.localId]? else none
      match r with
      | .Use x _ =>
          f.checkInput x
          if let .linked .. := f.tables then
            if let some ty := f.localType x then
              unless dest.all (· == ty) do
                throw "assignment type mismatch"
      | .Repeat x n =>
          f.checkInput x
          match f.tables with
          | .compiler _ count =>
              unless n < count do
                throw "invalid repeat count"
          | .linked _ types =>
              if let some k := dest then
                match types[k]? with
                | some (.arrayParam t m) | some (.array t m) =>
                    unless n == m && (f.localType x).all (· == t) do
                      throw "repeat type mismatch"
                | _ => throw "repeat destination"
      | .Cast _ x t | .WrapUnsafeBinder x t => f.checkInput x; f.checkType t
      | .BinaryOp _ x y => f.checkInput x; f.checkInput y
      | .UnaryOp _ x => f.checkInput x
      | .Aggregate k xs =>
          for x in xs do
            f.checkInput x
          match f.tables, k with
          | .linked size _, .Closure id _
          | .linked size _, .Coroutine id _
          | .linked size _, .CoroutineClosure id _ => checkFunction size id
          | .linked size _, .Adt id .. =>
              if id < size then throw "nominal definition overlaps function index"
          | _, _ => pure ()
          match k with
          | .Array t | .RawPtr t _ => f.checkType t
          | .Adt _ _ args ..
          | .Closure _ args
          | .Coroutine _ args
          | .CoroutineClosure _ args =>
              for a in args do
                match a with
                | .Type i => f.checkType i
                | .Const i =>
                    match f.tables with
                    | .compiler _ count =>
                        unless i < count do
                          throw "invalid constant index"
                    | .linked .. => f.checkType i
                | _ => pure ()
          | _ => pure ()
      | .Ref _ _ p | .RawPtr _ p | .Discriminant p | .CopyForDeref p => f.checkPlace p
      | .Reborrow t _ p => f.checkType t; f.checkPlace p
      | .ThreadLocalRef _ => pure ()
  | .SetDiscriminant p _
  | .PlaceMention p
  | .FakeRead _ p
  | .AscribeUserType p ..
  | .BackwardIncompatibleDropHint p _ => f.checkPlace p
  | .Intrinsic (.Assume x) => f.checkInput x
  | .Intrinsic (.CopyNonOverlapping c) =>
      for x in [c.source,c.destination,c.count] do
        f.checkInput x
  | .Nop | .ConstEvalCounter | .StorageLive _ | .StorageDead _ => pure ()
  | .Coverage .. => pure ()

def terminator (t : Terminator) (cleanup : Bool) : Result Unit := do
  f.info t.sourceInfo
  let edge (i : Nat) (isCleanup : Bool) : Result Unit := do
    let some b := f.body.basicBlocks[i]? | throw "invalid target"
    unless b.cleanup == isCleanup do
      throw "inconsistent cleanup edge"
  let unwind (u : UnwindAction) : Result Unit := do
    match u with
    | .Cleanup i => edge i true
    | .Continue => if cleanup then throw "cleanup cannot unwind"
    | _ => pure ()
  match t.kind with
  | .Return => if cleanup then throw "return in cleanup"
  | .UnwindResume | .UnwindTerminate _ =>
      unless cleanup do
        throw "expected cleanup"
  | .Unreachable => pure ()
  | .Goto b _ => edge b cleanup
  | .SwitchInt x ts =>
      f.checkInput x
      for .Case _ b in ts.cases do
        edge b cleanup
      edge ts.otherwise cleanup
  | .Drop p b u _ none => f.checkPlace p; edge b cleanup; unwind u
  | .Call g xs p b u _ s =>
      f.span s
      f.checkPlace p
      f.checkInput g
      for x in xs do
        f.span x.span; f.checkInput x.operand
      if let some i := b then edge i cleanup
      unwind u
      if let .linked _ types := f.tables then
        if let .Constant ⟨_,_,.Val _ k⟩ := g then
          if let some (.fnDef (.method w 0 _ _)) := types[k]? then
            let some (.bound _ i 0 ..) := types[w]? | throw "missing Add witness"
            let dest := f.body.locals[p.localId]?
            unless xs.size == 2
                    && dest.bind (types[·]?) == some (.param i)
                    && xs.all (fun x => (f.localType x.operand).all (some · == dest)) do
              throw "Add signature"
  | .TailCall g xs s =>
      f.span s
      f.checkInput g
      for x in xs do
        f.span x.span; f.checkInput x.operand
  | .Assert x _ msg b u =>
      f.checkInput x
      edge b cleanup
      unwind u
      for a
          in (match msg with
              | .Overflow _ l r | .BoundsCheck l r | .MisalignedPointerDereference l r =>
                  [l,r]
              | .DivisionByZero a
              | .RemainderByZero a
              | .OverflowNeg a
              | .InvalidEnumConstruction a => [a]
              | _ => []) do
        f.checkInput a
        unless Structural.localOperand f.body.locals.size a do
          throw "invalid assertion local"
  | .FalseEdge b j => edge b cleanup; edge j cleanup
  | .FalseUnwind b u => edge b cleanup; unwind u
  | .InlineAsm asm =>
      for s in asm.lineSpans do
        f.span s
      for piece in asm.template do
        if let .Placeholder i _ s := piece then
          unless i < asm.operands.size do
            throw "invalid assembly operand"
          f.span s
      for op in asm.operands do
        match op with
        | .In _ x => f.checkInput x
        | .Out _ _ p => if let some dest := p then f.checkPlace dest
        | .InOut _ _ x p =>
            f.checkInput x
            if let some dest := p then f.checkPlace dest
        | .Const c | .SymFn c => f.checkInput (.Constant c)
        | .Label i =>
            unless i < asm.targets.size do
              throw "invalid assembly label"
        | .SymStatic _ => pure ()
      for b in asm.targets do
        edge b cleanup
      unwind asm.unwind
  | .Drop _ _ _ _ (some _) | .Yield .. | .CoroutineDrop =>
      throw "expected post-transform runtime MIR"

def check : Result Unit := do
  let body := f.body
  if let some i := body.spreadArgument then
    unless i != 0 && i == body.argumentCount do
      throw "invalid spread argument"
  for s in f.spans do
    unless !s.file.isEmpty && s.lo ≤ s.hi do
      throw "invalid source span"
  for t in body.locals do
    f.checkType t
  for b in body.basicBlocks, i in [:body.basicBlocks.size] do
    (do
      for s in b.statements do
        f.statement s
      f.terminator b.terminator b.cleanup
      : Result Unit).mapError
      fun e => s!"bb{i}: {e}"

end BodyRefs
end Rust.Translation.Import
