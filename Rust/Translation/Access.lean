-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Rust.Logic.Places
public import Miri.MIR.Syntax

@[expose] public section
namespace Rust.Borrow

open Miri.MIR Rattle.Typing

-- Read destinations after operands. Unsupported input fails the projection,
-- since an omitted subexpression might also use the local (e.g. an index).
abbrev Visit (α : Type) := Place → Access → Option (List α)

def readOperand {α : Type} (visit : Visit α) : Operand → Option (List α)
  | .Copy place => visit place .copy
  | .Move place => visit place .move
  | .Constant _ | .RuntimeChecks _ => some []

def readValue {α : Type} (visit : Visit α) (key : Key) : Rvalue → Option (List α)
  | .CopyForDeref p => visit p .copy
  -- &raw const *p transports the pointer value without reading its pointee.
  -- Dereferencing the resulting raw pointer requires independent evidence.
  | .RawPtr .FakeForPtrMetadata ⟨i,#[.Deref]⟩
  | .RawPtr .Const ⟨i,#[.Deref]⟩ => visit ⟨i,#[]⟩ .copy
  | .Use x _ | .Repeat x _ | .UnaryOp _ x => readOperand visit x
  | .BinaryOp _ x y => do return (← readOperand visit x) ++ (← readOperand visit y)
  | .Cast (.PointerCoercion (.ReifyFnPointer .Safe) _)
      (.Constant ⟨_,_,.Val .ZeroSized _⟩) _ => some []
  | .Cast .BoxDerefTransmute x _
  | .Cast (.PointerCoercion .MutToConstPointer _) x _
  | .Cast (.PointerCoercion .ArrayToPointer _) x _
  | .Cast (.PointerCoercion .UnsafeFnPointer _) x _
  | .Cast .Subtype x _
  | .Cast .PtrToPtr x _
  | .Cast .PointerExposeProvenance x _
  | .Cast .PointerWithExposedProvenance x _
  | .Cast .Transmute x _
  | .Cast .IntToInt x _
  | .Cast .FloatToInt x _
  | .Cast .FloatToFloat x _
  | .Cast .IntToFloat x _
  | .Cast (.PointerCoercion .Unsize _) x _ => readOperand visit x
  | .Aggregate .Tuple xs
  | .Aggregate (.Array _) xs
  | .Aggregate (.Closure ..) xs
  | .Aggregate (.Coroutine ..) xs
  | .Aggregate (.Adt ..) xs => List.flatten <$> xs.toList.mapM (readOperand visit)
  | .Discriminant place => visit place .copy
  | .Ref _ .Shared place => visit place (.share key)
  | .Ref _ (.Mut .ClosureCapture) place | .Ref _ (.Mut .Default) place =>
      visit place (.lend key)
  | _ => none

def readStatement {α : Type} (visit : Visit α) (key : Key)
    : StatementKind → Option (List α)
  | .Assign dst value => do return (← readValue visit key value) ++ (← visit dst .write)
  | .AscribeUserType ..
  | .Coverage ..
  | .ConstEvalCounter
  | .BackwardIncompatibleDropHint ..
  | .Nop => some []
  | _ => none

-- Keep the whole-local interface conservative even for other locals.
def atLocal (i : LocalId) (place : Place) (action : Access) : Option (List Access) := do
  guard place.projection.isEmpty
  return if place.localId == i then [action] else []

def operand (i : LocalId) := readOperand (atLocal i)
def rvalue (i : LocalId) := readValue (atLocal i)
def accesses (i : LocalId) := readStatement (atLocal i)

namespace Places

-- For typed products and references. A normal reference reborrow is a Ref
-- whose place passes through Deref. Dynamic indices need overlap evidence.
def pathOf (place : Place) : Option Path := do
  let parts ←
    place.projection.toList.mapM
      fun step =>
        match step with
        | .Field i _ => some (field i)
        | .Deref => some [.behind]
        | _ => none
  return parts.flatten

def atLocal (i : LocalId) (place : Place) (action : Access) : Option (List Use) := do
  let path ← pathOf place
  return if place.localId == i then [⟨path, action⟩] else []

/-- The caller supplies fresh keys and loan ends. The result records MIR
    syntax. Optimized Copy operands need separate source justification. -/
def accesses (i : LocalId) := readStatement (atLocal i)

/-- Number borrow sites by statement position. Blocks supply an offset so
    different sites in different arms never share a key. -/
def statements (i : LocalId) (xs : Array Statement) (offset : Nat := 0)
    : Option (List Use) :=
  List.flatten
  <$> (xs.toList.zipIdx (offset + 1)).mapM fun (s, key) => accesses i key s.kind

/-- A two-phase borrow at a known place. The source must supply the argument
    accesses between reservation and activation and a fresh key. A bare Ref
    does not tell us where activation belongs. -/
def twoPhase (path : Path) (key : Key) (arguments : List Use) : List Use :=
  ⟨path, .share key⟩ :: (arguments ++ [release key, ⟨path, .lend key⟩])

end Places
end Rust.Borrow
