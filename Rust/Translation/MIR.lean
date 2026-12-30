-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Miri.MIR.Syntax
public import Rattle.Logic.Semantics.Ieee.Float

@[expose] public section
namespace Rust.MIR
open Miri.MIR

/-- The first MIR local holds the result. Rattle places it immediately
    after the parameters and leaves subsequent local indices unchanged. -/
def logicalLocal (arity i : Nat) :=
  if i == 0 then arity else if i ≤ arity then i - 1 else i

/-- Recover the MIR slot from the logical local used by borrow traces. -/
def sourceLocal (arity i : Nat) :=
  if i < arity then i + 1 else if i == arity then 0 else i

-- Compiler information referenced by lean-miri's Body. Type indices are local
-- to a function. Function indices refer to the surrounding crate.
-- Each variant lists rustc saved-local IDs in projection order.
-- Active locals can have a different cancellation order.
structure Suspension where
  fields : List Nat
  dropOrder : Option (List Nat)
deriving Repr, BEq

def savedCount (states : List Suspension) := (states.flatMap (·.fields)).eraseDups.length

def savedSlot (states : List Suspension) (tag field : Nat) : Option Nat := do
  guard (tag ≥ 3)
  let state ← states[tag - 3]?
  state.fields[field]?

inductive Aggregate where
  | never
  -- One type argument per instantiated field in declaration order.
  | adt (name : String) (arities : List Nat)
  | tuple (arity : Nat)
  | option
  | result
  | range
  | arrayIter
  | tagged (name : String) (arities : List Nat) (tag : IntegerKind) (values : List Int)
  | closure (body : DefId) (arity : Nat) (args : List TyId := [])
  -- State, captures and one optional slot per saved local, shared across variants.
  | frame (poll : DefId) (captures : Nat) (states : List Suspension)
  | sliceRef
deriving Repr, BEq

/-- Number of type indices in the wire representation. For example,
    Range has two fields of the same type, so it takes one argument. -/
def Aggregate.arity : Aggregate → Nat
  | .never | .sliceRef => 0
  | .option | .range | .arrayIter => 1
  | .result => 2
  | .tuple n | .closure _ n _ => n
  | .adt _ ns | .tagged _ ns .. => ns.sum
  | .frame _ n states => n + 1 + savedCount states

def Aggregate.ordering : Aggregate :=
  .tagged "std::cmp::Ordering" [0,0,0] .i8 [-1,0,1]

def Aggregate.nominal : Aggregate → Option (String × List Nat)
  | .adt name fields | .tagged name fields .. => some (name,fields)
  | _ => none

inductive Callee where
  -- The literal is compiler metadata. It has no place accesses.
  | panic (literal : String)
  -- Literal formatting builds Arguments from a string slice. The panic
  -- reads the value and follows its unwind edge.
  | formatLiteral
  | panicFmt
  | direct (body : DefId) (args : List TyId)
  -- The witness is a type-table entry, including bounds on associated types.
  | method (witness : TyId) (trait slot : Nat) (own : List TyId := [])
  | virtual (trait slot : Nat)
  | closure (body : DefId) (args : List TyId := [])
  | pin
  | pinMut
  | pinNew
  | pinGet
  | intoFuture
  | tryBranch
  | fromResidual
  | intoIter
  | sliceNext (back : Bool)
  | arrayNext (back : Bool)
  | rangeNext (element : TyId)
  | boxNew (element : TyId)
  | strBytes
  | strLen
  | pointerMethod (method : String)
  | memory (operation : String)
  | storage (method : String) (element : TyId)
  | ordCmp (receiver : TyId)
  | layoutQuery (align value : Bool) (target : TyId)
  | numeric (method : String) (receiver : TyId)
  | intFrom (src dest : TyId)
deriving Repr, BEq

-- Local trait evidence. Method IDs use the order in the trait declaration.
structure Implementation where
  trait : Nat
  methods : List DefId
  associated : Nat := 0
  bounds : Nat := 0
deriving Repr, BEq

inductive Initializer where
  | scalar (bits : Nat)
  | array (values : List Nat)
  | repeat (bits : Nat)
  | construct (variant : Nat) (fields : List Initializer)
  | fill (element : Initializer)
  | address (name : String)
  | named (name : String) (writable : Bool) (value : Initializer)
deriving Repr, BEq

def Initializer.zero : Initializer → Bool
  | .scalar n | .repeat n => n == 0
  | .array xs => xs.all (· == 0)
  | .construct .. | .fill _ | .address _ | .named .. => false

-- A function item is a zero-sized constant whose type identifies the callee.
-- Slices and trait objects are unsized. Only pointers to them have layouts.
inductive Ty where
  | unit
  | taskContext
  | bool
  | int (kind : IntegerKind)
  | float (format : Rattle.Ieee.Format)
  | param (index : Nat)
  | array (element : TyId) (length : Nat)
  -- A scalar const parameter is both a generic argument and a runtime constant.
  | constParam (index : Nat) (type : TyId)
  | constArg (value : Nat)
  | arrayParam (element length : TyId)
  | maybeUninit (element : TyId)
  | manuallyDrop (element : TyId)
  | slice (element : TyId)
  | sliceIter (kind : Mutability) (element : TyId)
  | dynamic (trait methods : Nat)
  | dynMetadata (object : TyId)
  | ref (kind : Mutability) (pointee : TyId)
  | raw (kind : Mutability) (pointee : TyId)
  -- Value emission only. Borrow paths stay those of the base raw pointer.
  | nonNullRaw (kind : Mutability) (pointee : TyId)
  | boxed (pointee : TyId)
  | fnPtr (parameters : List TyId) (result : TyId)
  | aggregate (kind : Aggregate) (args : List TyId)
  -- A compiler layout constant, evaluated by the target's layout operations.
  | layoutOf (align : Bool) (target result : TyId)
  -- Session options referenced by RuntimeChecks operands.
  | checks (ub contracts overflow : Bool)
  -- The same initializer syntax as a promotion, without a nested name.
  -- The definition ID is crate-wide, the element type index is local.
  | threadLocal (id : DefId) (mutable : Bool) (element : TyId) (initial : Initializer)
  | fnDef (fn : Callee)
  -- Evidence is indexed alongside function items. A generic destructor
  -- needs the original type arguments in addition to the layout's fields.
  | dropArgs (owner : TyId) (actual : List TyId)
  | bound (index self trait methods : Nat) (associated : Nat := 0)
  -- Zero-based associated type number in the witness's declaration.
  | associated (witness : TyId) (slot : Nat)
  -- A witness required by the named associated type. Its index is
  -- relative to the bounds following all the associated types and drops.
  | projectedBound (self : TyId) (index trait methods associated : Nat)
  -- Positions of method-specific parameters, in call-site order. All
  -- other parameters are fixed by the receiver's implementation.
  | methodParams (own : List Nat)
  -- Only for the open borrow projection. A family moves a hidden
  -- payload as a whole. Repeat operands index the compiler constant table.
  | borrowFamily
  -- A compiler Copy bound rules out exclusive components in an opaque value.
  | borrowShared
  -- A zero-sized marker can stand for storage held by an enclosing owner.
  | borrowMarker
  -- A nontrivial allocator occupies Box.1. Keep the owned payload
  -- separate from both physical header fields in the projection.
  | borrowAllocated (pointee allocator : TyId)
  -- Borrow projection only. Every union field aliases the same place.
  | borrowUnion (fields : List TyId)
  | repeatLengths (counts : List (Option Nat))
  -- The instance supplies receiver parameters and bounds at this use.
  -- The same declaration is shared across callers and substitutions.
  | implementation (self : TyId) (evidence : Implementation) (actual : List TyId)
    (parts : List TyId := []) (bounds : List TyId := [])
deriving Repr, BEq

def Ty.withoutPointerValidity : Ty → Ty
  | .nonNullRaw kind pointee => .raw kind pointee
  | t => t

def Ty.nominalFields : Ty → Option (List Nat × List TyId)
  | .aggregate kind ts => do return ((← kind.nominal).2,ts)
  | _ => none

-- Function-local allocation IDs in lean-miri constant operands index
-- this table of promotions, literal data and named crate allocations.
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

def Function.methodParams (f : Function) : List Nat :=
  (f.types.findSome?
    fun t =>
      match t with
      | .methodParams own => some own
      | _ => none).getD
    []

def Function.receiverParams (f : Function) : List Nat :=
  (List.range f.parameters).filter fun i => !f.methodParams.contains i

-- core::mem::drop<T> takes its argument by value and has an empty body.
-- The comparison checks this MIR against rustc 1.100.1's output for
-- drop_value in tests/rust/library.rs, up to the function name.
def dropValue : Function :=
  ⟨
    "core::mem::drop",
    1,
    #[.unit,.param 0],
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[0,1],
      #[
        ⟨#[],⟨⟨⟨0⟩,0⟩,.Drop ⟨1,#[]⟩ 1 .Continue false none⟩,false⟩,
        ⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩
      ]
    ⟩,
    #[]
  ⟩

-- ptr::drop_in_place destroys the pointee without taking ownership of
-- its storage. Unlike mem::drop the MIR place is a dereference.
def dropInPlace (slice : Bool) : Function :=
  let (name,types) :=
    if slice then
      ("drop_in_place::<[T]>", #[Ty.unit,.param 0,.slice 1,.raw .Mut 2])
    else
      ("drop_in_place::<T>", #[Ty.unit,.param 0,.raw .Mut 1])
  let dest : Place := ⟨1,#[.Deref]⟩
  ⟨
    name,
    1,
    types,
    ⟨
      .Runtime .Optimized,
      1,
      none,
      #[0,types.size - 1],
      #[
        ⟨#[],⟨⟨⟨0⟩,0⟩,.Drop dest 1 .Continue false none⟩,false⟩,
        ⟨#[],⟨⟨⟨0⟩,0⟩,.Return⟩,false⟩
      ]
    ⟩,
    #[]
  ⟩

-- A pattern proves a lower bound on the scrutinee's length. A negative
-- index is one-based from the end. Array lengths are known statically.
def validIndex (offset minimum : Nat) (fromEnd : Bool) (length : Option Nat) : Bool :=
  (length.all (minimum ≤ ·))
  && (if fromEnd then 0 < offset && offset ≤ minimum else offset < minimum)

def Function.hasTail (f : Function) :=
  f.body.basicBlocks.toList.any (fun b => b.terminator.kind matches .TailCall ..)

-- A common call signature and return edge for linking and source flow.
-- The emitter retains the original tail sites to close stack scopes
-- after evaluating the arguments and before actually calling.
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
