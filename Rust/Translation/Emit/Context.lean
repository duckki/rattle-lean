-- Local: Translation from lean-miri syntax to Rattle typed bodies.
module

public import Rust.Translation.Emit.Unwind
public import Rust.Translation.Emit.Range
public import Rattle.Logic.Semantics.Language.Value

@[expose] public section
namespace Rust.Translation

open Miri.MIR
open Rattle.Language (Ty TypeDefinition default_repr)

/-- A bare chain of one-field wrappers has no prefix displacement
    in the nominal product representation. -/
def tailPlace (f : MIR.Function) (p : Place) (endTy : TyId) (exclusive : Bool) : Option Place := do
  let .Deref :: fields := p.projection.toList | none
  guard (!fields.isEmpty)
  let .ref kind pointee ← f.types[← f.body.locals[p.localId]?]? | none
  guard (!exclusive || kind == .Mut)
  let mut t := pointee
  for step in fields do
    let .Field 0 next := step | none
    let .aggregate (.adt _ [1]) [u] ← f.types[t]? | none
    guard (next == u)
    t := u
  guard (t == endTy)
  return ⟨p.localId,#[]⟩

/-- Only the actual wide tail can reuse the original header. -/
def tailHeader (f : MIR.Function) (p : Place) (endTy : TyId) (exclusive : Bool) : Option Place := do
  guard (f.types[endTy]? matches some (.slice _) | some (.dynamic ..))
  tailPlace f p endTy exclusive

-- Ordinary Rattle type declarations. Each tuple field is a type parameter.
def tupleDef (arity : Nat) : TypeDefinition :=
  ⟨⟨arity, []⟩, [(List.range arity).map Ty.generic], default_repr, false⟩

def sliceRefDef : TypeDefinition :=
  ⟨⟨0, []⟩, [[.non_null, .usize]], default_repr, false⟩

def optionDef : TypeDefinition :=
  ⟨⟨1, []⟩, [[], [.generic 0]], default_repr, false⟩

def resultDef : TypeDefinition :=
  ⟨⟨2, []⟩, [[.generic 0], [.generic 1]], default_repr, false⟩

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

def tagType (k : IntegerKind) : Rattle.Language.IntTy :=
  match integer k with
  | .int t => t
  | .isize => .i64
  | _ => .u64

-- Whole promoted values include aggregates. An interior byte offset
-- must designate one complete element of a scalar array.
def promotedAt (src : MIR.Function) (id offset t : Nat) : Bool :=
  Id.run do
    let some data := src.promotions[id]? | return false
    if t == data.pointee then return offset == 0
    let some (.array e n) := src.types[data.pointee]? | return false
    if t != e then return false
    let size ←
      match src.types[e]? with
      | some .bool => pure 1
      | some (.int k) => pure (Rattle.Language.width (tagType k) / 8)
      | some (.float .binary32) => pure 4
      | some (.float .binary64) => pure 8
      | _ => pure 0
    return offset < n * size && offset % size == 0 && offset < 2 ^ 63

def nominalLayout (arities : List Nat) (repr := Rattle.Language.default_repr)
    : Rattle.Language.TypeDefinition :=
  Id.run do
    let mut start := 0
    let mut variants := #[]
    for n in arities do
      variants := variants.push ((List.range n).map fun i => Ty.generic (start + i))
      start := start + n
    return ⟨⟨start,[]⟩,variants.toList,repr,false⟩

def layout : MIR.Aggregate → Rattle.Language.TypeDefinition
  | .adt _ arities => nominalLayout arities
  | .tagged _ arities tag values =>
      let discriminants :=
        values.map
          fun (n : Int) =>
            match n with
            | .ofNat i => Rattle.Integers.ℤ.pos i
            | .negSucc i => Rattle.Integers.ℤ.negsuc i
      nominalLayout arities
        {Rattle.Language.default_repr with tag := some (tagType tag), discriminants}
  | .never => ⟨⟨0,[]⟩,[],Rattle.Language.default_repr,false⟩
  | k@(.frame ..) | k@(.tuple _) | k@(.closure ..) => tupleDef k.arity
  | .option => optionDef
  | .result => resultDef
  | .sliceRef => sliceRefDef
  | .arrayIter =>
      ⟨⟨1, []⟩, [[.generic 0, .usize, .usize]], Rattle.Language.default_repr, false⟩
  | .range => ⟨⟨1, []⟩, [[.generic 0, .generic 0]], Rattle.Language.default_repr, false⟩

structure Context where
  source : MIR.Function
  functions : MIR.Crate

abbrev WithContext (σ : Type) := ReaderT Context (StateT σ (Except String))
variable {σ : Type}

def getAt {α : Type} (xs : Array α) (i : Nat) (table : String := "table") : WithContext σ α := do
  let some x := xs[i]? | throw s!"invalid index {i} in {table} of size {xs.size}"
  return x

def srcTy (i : TyId) : WithContext σ MIR.Ty := do
  return (← getAt (← read).source.types i "source types").withoutPointerValidity

def slotTy (i : LocalId) : WithContext σ TyId := do
  getAt (← read).source.body.locals i "local types"

-- MIR _0 is the result. Rattle numbers the parameters from zero.
def reg (i : Nat) : WithContext σ Nat := do
  let n := (← read).source.body.argumentCount
  return MIR.logicalLocal n i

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
  | .AddWithOverflow | .SubWithOverflow | .MulWithOverflow | .Cmp | .Offset =>
      throw s!"operator {repr op} needs its dedicated lowering"

-- A fixed-size array pattern has a sized result and can itself be a
-- place. The type table also contains intermediate range types.
def arrayRange (e n lo hi : Nat) (fromEnd : Bool) : WithContext σ TyId := do
  unless !fromEnd && lo ≤ hi && hi ≤ n do
    throw "invalid array range"
  let some index :=
    (← read).source.types.findIdx?
      (fun t =>
        match t with
        | .array a len => a == e && len == hi - lo
        | _ => false)
  | throw "missing array range type"
  return index

def placeTy (p : Place) : WithContext σ TyId := do
  let mut t ← slotTy p.localId
  for step in p.projection do
    match step, ← srcTy t with
    | .Deref, .ref _ i
    | .Deref, .raw _ i
    | .Index _, .array i _
    | .Index _, .arrayParam i _
    | .Index _, .slice i =>
        t := i
    | .ConstantIndex .., .array i _ | .ConstantIndex .., .slice i => t := i
    | .Field _ i, _ => t := i
    | .Subslice lo hi fromEnd, .array e n => t ← arrayRange e n lo hi fromEnd
    | .Subslice _ _ true, .slice _ => pure ()
    | .OpaqueCast i, _ | .UnwrapUnsafeBinder i, _ => t := i
    | .Downcast .., _ => pure ()
    | .PhantomDeref, _ => throw "PhantomDeref only exists during borrow checking"
    | .Deref, _ | .Index _, _ | .ConstantIndex .., _ | .Subslice .., _ =>
        throw "invalid assignment projection"
  return t

def aggregateTag (dest : TyId) (kind : AggregateKind) (count : Nat)
    (imports : List (Nat × Nat) := [])
    : WithContext σ Nat := do
  match kind, ← srcTy dest with
  -- User ascriptions are indices into rustc debug metadata. Only the active union field affects construction.
  | .Adt _ i _ _ none, .aggregate k _ => do
      let some fields := (layout k).variants[i]? | throw "unknown variant"
      unless fields.length == count do
        throw "bad variant arity"
      pure i
  | .Array _, .array _ n | .Tuple, .aggregate (.tuple n) _ => do
      unless n == count do
        throw "bad aggregate arity"
      pure 0
  -- The instantiated frame records the types of its captures and saved
  -- slots. Emission checks the operands against those declarations.
  | .Coroutine id _, .aggregate (.frame body n _) _
  | .CoroutineClosure id _, .aggregate (.closure body n _) _
  | .Closure id _, .aggregate (.closure body n _) _ => do
      unless id == body && n == count do
        throw "inconsistent closure or coroutine"
      if (imports.lookup id).isNone then
        let _ ← getAt (← read).functions id "functions"
      pure 0
  | .RawPtr .., _ => throw "raw pointer construction requires data and metadata"
  | .Adt .., _
  | .Tuple, _
  | .Array .., _
  | .Closure .., _
  | .Coroutine .., _
  | .CoroutineClosure .., _ => throw "unsupported aggregate or incompatible destination"

-- Dereferencing a reference needs only the pointee's address.
def planStorage (body : Miri.MIR.Body) (reserve : LocalId → WithContext σ Unit)
    (releaseByValue : Bool := false)
    : WithContext σ Unit := do
  let address :=
    fun (p : Place) (borrow : Bool) => do
      if let some .Deref := p.projection[0]? then return
      if !borrow && p.projection.isEmpty then return
      reserve p.localId
  for i in [:body.locals.size] do
    if (← srcTy (← slotTy i)) matches .array .. | .arrayParam .. then reserve i
  for b in body.basicBlocks do
    for stmt in b.statements do
      if let .PlaceMention p := stmt.kind then address p true
      if let .SetDiscriminant p _ := stmt.kind then address p true
      match stmt.kind with
      | .StorageLive i | .StorageDead i =>
          unless i > body.argumentCount do
            throw "storage marker for result or argument"
          reserve i
      | _ => pure ()
      if let .Assign p rhs := stmt.kind then
        address p false
        if let .Ref _ _ q := rhs then address q true
        if let .RawPtr _ q := rhs then address q true
    match b.terminator.kind with
    | .Call _ _ p .. => address p false
    | .Drop p .. =>
        -- An imported release moves the entire owner into an argument.
        -- It observes the allocation, but never takes the address of
        -- the register holding the owner. Other uses can still force a
        -- spill, including taking a reference to the owner itself.
        if releaseByValue && p.projection.isEmpty &&
            ((← srcTy (← slotTy p.localId)) matches .boxed _) then continue
        address p true
    | _ => pure ()

end Rust.Translation
