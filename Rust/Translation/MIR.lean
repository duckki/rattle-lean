-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Miri.MIR.Syntax
public import Rattle.Logic.Semantics.Ieee.Float

@[expose] public section
namespace Rust.MIR
open Miri.MIR

-- Compiler information referenced by lean-miri's Body. Type indices are local
-- to a function. Function indices refer to the surrounding crate.
inductive Aggregate where
  | never
  -- One type argument per instantiated field in declaration order.
  | adt (name : String) (arities : List Nat)
  | tuple (arity : Nat)
  | option
  | result
  | range
  | closure (body : DefId) (arity : Nat)
  -- State, scalar captures and one optional child per suspension state.
  | frame (poll : DefId) (captures saved : Nat)
  | sliceRef
deriving Repr, BEq

inductive Callee where
  -- The literal is compiler metadata. It has no place accesses.
  | panic (literal : String)
  | direct (body : DefId) (args : List TyId)
  | method (witness trait slot : Nat)
  | closure (body : DefId)
  | pin
  | pinMut
  | pinNew
  | pinGet
  | intoFuture
  | tryBranch
  | fromResidual
  | intoIter
  | rangeNext (element : TyId)
  | boxNew (element : TyId)
  | boxDrop (element : TyId)
  | strBytes
  | strLen
  | pointerMethod (method : String)
  | memory (operation : String)
  | numeric (method : String) (receiver : TyId)
  | intFrom (src dest : TyId)
deriving Repr, BEq

-- Local trait evidence. Method IDs use the order in the trait declaration.
structure Implementation where
  trait : Nat
  methods : List DefId
deriving Repr, BEq

-- A function item is a zero-sized constant whose type identifies the callee.
-- A slice is unsized. Only its reference and metadata pointer have layouts.
inductive Ty where
  | unit
  | taskContext
  | bool
  | int (kind : IntegerKind)
  | float (format : Rattle.Ieee.Format)
  | param (index : Nat)
  | array (element : TyId) (length : Nat)
  | slice (element : TyId)
  | ref (kind : Mutability) (pointee : TyId)
  | raw (kind : Mutability) (pointee : TyId)
  | boxed (pointee : TyId)
  | fnPtr (parameters : List TyId) (result : TyId)
  | metadataPtr (pointee : TyId)
  | aggregate (kind : Aggregate) (args : List TyId)
  -- A compiler layout constant, evaluated by the target's layout operations.
  | layoutOf (align : Bool) (target result : TyId)
  -- Session options referenced by RuntimeChecks operands.
  | checks (ub contracts overflow : Bool)
  | fnDef (fn : Callee)
  -- Evidence is indexed alongside function items. A generic destructor
  -- needs the original type arguments in addition to the layout's fields.
  | dropArgs (owner : TyId) (actual : List TyId)
  | bound (index self trait methods : Nat)
  -- The instance supplies receiver parameters and bounds at this use.
  -- The same declaration is shared across callers and substitutions.
  | implementation (self : TyId) (evidence : Implementation) (actual : List TyId)
deriving Repr

-- Function-local allocation IDs in lean-miri constant operands index
-- this table of immutable promotions and literal data.
inductive Initializer where
  | scalar (bits : Nat)
  | array (values : List Nat)
  | repeat (bits : Nat)
deriving Repr

structure Promotion where
  pointee : TyId
  initial : Initializer
deriving Repr

structure Function where
  name : String
  parameters : Nat
  types : Array Ty
  body : Body
  promotions : Array Promotion := #[]
deriving Repr

-- A pattern proves a lower bound on the scrutinee's length. A negative
-- index is one-based from the end. Array lengths are known statically.
def validIndex (offset minimum : Nat) (fromEnd : Bool) (length : Option Nat) : Bool :=
  (length.all (minimum ≤ ·))
  && (if fromEnd then 0 < offset && offset ≤ minimum else offset < minimum)

def Function.hasTail (f : Function) :=
  f.body.basicBlocks.toList.any (fun b => b.terminator.kind matches .TailCall ..)

-- Expand a tail call to a call into _0 followed by a common return.
-- Emit.function requires the caller to have no stack storage, so the
-- callee cannot observe storage which should already have ended.
def Function.calls (f : Function) : Function :=
  Id.run do
    if !f.hasTail then return f
    let blocks := f.body.basicBlocks
    let mapped :=
      blocks.map
        fun b =>
          match b.terminator.kind with
          | .TailCall fn args span =>
              let kind :=
                TerminatorKind.Call fn args ⟨0,#[]⟩ (some blocks.size) .Continue .Normal
                  span
              {b with terminator := {b.terminator with kind}}
          | _ => b
    let done : BasicBlock := ⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩
    return {f with body := {f.body with basicBlocks := mapped.push done}}

abbrev Crate := Array Function

end Rust.MIR
