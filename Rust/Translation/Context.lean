-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Rust.Translation.Unwind
public import Rust.Translation.Range

@[expose] public section
namespace Rust

open Rattle.Language

-- Ordinary Rattle type declarations. Each tuple field is a type parameter.
def tuple (arity : Nat) : TypeDefinition :=
  ⟨⟨arity, []⟩, [(List.range arity).map Ty.generic], default_repr, false⟩

def sliceRef : TypeDefinition :=
  ⟨⟨0, []⟩, [[.non_null, .usize]], default_repr, false⟩

def option : TypeDefinition :=
  ⟨⟨1, []⟩, [[], [.generic 0]], default_repr, false⟩

def result : TypeDefinition :=
  ⟨⟨2, []⟩, [[.generic 0], [.generic 1]], default_repr, false⟩

end Rust

namespace Rust.Translate

open Miri.MIR
open Rattle.Language (Ty)

def integer : IntegerKind → Ty
  | .u8 => .int .u8
  | .u16 => .int .u16
  | .u32 => .int .u32
  | .u64 => .int .u64
  | .u128 => .int .u128
  | .usize => .usize
  | .i8 => .int .i8
  | .i16 => .int .i16
  | .i32 => .int .i32
  | .i64 => .int .i64
  | .i128 => .int .i128
  | .isize => .isize

def layout : MIR.Aggregate → Rattle.Language.TypeDefinition
  | .adt _ arities =>
      Id.run do
        let mut start := 0
        let mut variants := #[]
        for n in arities do
          variants := variants.push ((List.range n).map fun i => Ty.generic (start + i))
          start := start + n
        return ⟨⟨start,[]⟩,variants.toList,Rattle.Language.default_repr,false⟩
  | .never => ⟨⟨0,[]⟩,[],Rattle.Language.default_repr,false⟩
  | .frame _ n slots => Rust.tuple (n + 1 + slots)
  | .tuple n | .closure _ n => Rust.tuple n
  | .option => Rust.option
  | .result => Rust.result
  | .sliceRef => Rust.sliceRef
  | .range => ⟨⟨1, []⟩, [[.generic 0, .generic 0]], Rattle.Language.default_repr, false⟩

structure Context where
  source : MIR.Function
  functions : MIR.Crate

abbrev WithContext (σ : Type) := ReaderT Context (StateT σ (Except String))
variable {σ : Type}

def getAt {α : Type} (xs : Array α) (i : Nat) : WithContext σ α := do
  let some x := xs[i]? | throw s!"invalid index {i} in table of size {xs.size}"
  return x

def srcTy (i : TyId) : WithContext σ MIR.Ty := do
  getAt (← read).source.types i

def slotTy (i : LocalId) : WithContext σ TyId := do
  getAt (← read).source.body.locals i

-- MIR _0 is the result. Rattle numbers the parameters from zero.
def reg (i : Nat) : WithContext σ Nat := do
  let n := (← read).source.body.argumentCount
  return if i == 0 then n else if i <= n then i - 1 else i

def binary (op : BinOp) : WithContext σ Rattle.Language.BinaryOp :=
  match op with
  | .Add => pure (.add .wrapping)
  | .Sub => pure (.sub .wrapping)
  | .Mul => pure (.mul .wrapping)
  | .AddUnchecked => pure (.add .strict)
  | .SubUnchecked => pure (.sub .strict)
  | .MulUnchecked => pure (.mul .strict)
  | .ShlUnchecked => pure (.shl .strict)
  | .ShrUnchecked => pure (.shr .strict)
  | .Div => pure (.div .strict)
  | .Rem => pure (.rem .strict)
  | .Shl => pure (.shl .wrapping)
  | .Shr => pure (.shr .wrapping)
  | .BitAnd => pure .bit_and
  | .BitOr => pure .bit_or
  | .BitXor => pure .bit_xor
  | .Eq => pure .eq
  | .Ne => pure .ne
  | .Lt => pure .lt
  | .Gt => pure .gt
  | .Le => pure .le
  | .Ge => pure .ge
  | _ => throw s!"unsupported operator {repr op}"

def placeTy (p : Place) : WithContext σ TyId := do
  let mut t ← slotTy p.localId
  for step in p.projection do
    match step, ← srcTy t with
    | .Deref, .ref _ i | .Deref, .raw _ i | .Index _, .array i _ | .Index _, .slice i =>
        t := i
    | .ConstantIndex .., .array i _ | .ConstantIndex .., .slice i => t := i
    | .Field _ i, _ => t := i
    | .OpaqueCast i, _ | .UnwrapUnsafeBinder i, _ =>
        unless i == t do
          throw "non-identity place adjustment"
    | .Downcast .., _ => pure ()
    | _, _ => throw "invalid assignment projection"
  return t

def aggregateTag (dest : TyId) (kind : AggregateKind) (count : Nat)
    : WithContext σ Nat := do
  match kind, ← srcTy dest with
  | .Adt _ i _ none none, .aggregate k _ => do
      let some fields := (layout k).variants[i]? | throw "unknown variant"
      unless fields.length == count do
        throw "bad variant arity"
      pure i
  | .Array _, .array _ n | .Tuple, .aggregate (.tuple n) _ => do
      unless n == count do
        throw "bad aggregate arity"
      pure 0
  | .Coroutine id #[], .aggregate (.frame body n _) _
  | .Closure id _, .aggregate (.closure body n) _ => do
      unless id == body && n == count do
        throw "inconsistent closure or coroutine"
      let _ ← getAt (← read).functions id
      pure 0
  | _, _ => throw "unsupported aggregate"

def unsizeLength (t dest : TyId) : WithContext σ Nat := do
  let .ref _ inner ← srcTy t | throw "expected array reference"
  let .array e n ← srcTy inner | throw "expected array"
  let .ref _ slice ← srcTy dest | throw "expected slice reference"
  let .slice elem ← srcTy slice | throw "expected slice"
  unless elem == e do
    throw "incompatible slice element"
  return n

def checkSlice (t : TyId) : WithContext σ Unit := do
  let inner ←
    match ← srcTy t with
    | .ref _ inner | .metadataPtr inner => pure inner
    | _ => throw "expected a slice pointer"
  let .slice _ ← srcTy inner | throw "expected a slice"
  pure ()

-- Dereferencing a reference needs only the pointee's address.
def planStorage (body : Miri.MIR.Body) (reserve : LocalId → WithContext σ Unit)
    : WithContext σ Unit := do
  let address :=
    fun (p : Place) (borrow : Bool) => do
      if let some .Deref := p.projection[0]? then return
      if !borrow && p.projection.isEmpty then return
      reserve p.localId
  for i in [:body.locals.size] do
    if let .array .. ← srcTy (← slotTy i) then reserve i
  for b in body.basicBlocks do
    for stmt in b.statements do
      if let .PlaceMention p := stmt.kind then address p true
      if let .StorageLive i := stmt.kind then
        unless i > body.argumentCount do
          throw "storage marker for result or argument"
        reserve i
      if let .Assign p rhs := stmt.kind then
        address p false
        if let .Ref _ _ q := rhs then address q true
        if let .RawPtr _ q := rhs then address q true
    match b.terminator.kind with
    | .Call _ _ p .. => address p false
    | .Drop p .. => address p true
    | _ => pure ()

end Rust.Translate
