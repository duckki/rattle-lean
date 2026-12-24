-- Local: Project whole-local and place accesses from Rust MIR operands and statements.
module

public import Rust.BorrowSafety.Access
public import Miri.MIR.Syntax

@[expose] public section
namespace Rust.Translation.Projection
open Rust.Borrow Rust.Borrow.Places

open Miri.MIR Rattle.Typing

-- Read destinations after operands. Unsupported input fails the projection,
-- since an omitted subexpression might also use the local (e.g. an index).
abbrev Visitor (α : Type) := Place → Access → Option (List α)

def readOperand {α : Type} (visit : Visitor α) : Operand → Option (List α)
  | .Copy place => visit place .copy
  | .Move place => visit place .move
  | .Constant _ | .RuntimeChecks _ => some []

def readValue {α : Type} (visit : Visitor α) (key : Key) : Rvalue → Option (List α)
  | .ThreadLocalRef _ => some []
  | .CopyForDeref p => visit p .copy
  -- &raw const *p transports the pointer value without reading its pointee.
  -- Dereferencing the resulting raw pointer requires independent evidence.
  -- rustc only inspects the header here. Copying an exclusive Rust
  -- reference would demand a Copy permission for the entire reference.
  | .RawPtr .FakeForPtrMetadata ⟨i,#[.Deref]⟩ => visit ⟨i,#[]⟩ .inspect
  | .RawPtr .Const ⟨i,#[.Deref]⟩ => visit ⟨i,#[]⟩ .copy
  | .WrapUnsafeBinder x _ | .Use x _ | .Repeat x _ | .UnaryOp _ x => readOperand visit x
  | .BinaryOp _ x y => do return (← readOperand visit x) ++ (← readOperand visit y)
  | .Cast (.PointerCoercion (.ReifyFnPointer _) _) (.Constant ⟨_,_,.Val .ZeroSized _⟩) _
  | .Cast (.PointerCoercion (.ClosureFnPointer _) _)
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
  | .Aggregate (.RawPtr ..) xs
  | .Aggregate .Tuple xs
  | .Aggregate (.Array _) xs
  | .Aggregate (.Closure ..) xs
  | .Aggregate (.CoroutineClosure ..) xs
  | .Aggregate (.Coroutine ..) xs
  | .Aggregate (.Adt ..) xs => List.flatten <$> xs.toList.mapM (readOperand visit)
  | .Discriminant place => visit place .copy
  | .Ref _ .Shared place => visit place (.share key)
  | .Ref _ (.Mut .ClosureCapture) place | .Ref _ (.Mut .Default) place =>
      visit place (.lend key)
  | _ => none

-- Address formation evaluates all indices and the pointers crossed on
-- the way to the place. It never reads the contents of the final place.
def mention {α : Type} (visit : Visitor α) (p : Place) : Option (List α) := do
  let mut base := Place.mk p.localId #[]
  let mut reads := #[]
  for step in p.projection do
    match step with
    | .Deref => reads := reads ++ (← visit base .inspect).toArray
    | .Index i => reads := reads ++ (← visit ⟨i,#[]⟩ .copy).toArray
    | _ => pure ()
    base := {base with projection := base.projection.push step}
  return reads.toList

def readStatement {α : Type} (visit : Visitor α) (key : Key)
    : StatementKind → Option (List α)
  | .Assign dst value => do return (← readValue visit key value) ++ (← visit dst .write)
  | .FakeRead _ p => visit p .inspect
  | .PlaceMention p => mention visit p
  | .Intrinsic (.Assume op) => readOperand visit op
  | .AscribeUserType ..
  | .Coverage ..
  | .ConstEvalCounter
  | .BackwardIncompatibleDropHint ..
  | .Nop => some []
  | _ => none

namespace WholeLocal

-- Keep the whole-local interface conservative even for other locals.
def atLocal (i : LocalId) (place : Place) (action : Access) : Option (List Access) := do
  guard place.projection.isEmpty
  return if place.localId == i then [action] else []

def operand (i : LocalId) := readOperand (atLocal i)
def rvalue (i : LocalId) := readValue (atLocal i)
def accesses (i : LocalId) := readStatement (atLocal i)

end WholeLocal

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

end Rust.Translation.Projection
