-- Local: closed Rust MIR initializer trees for Rattle statics and per-thread storage.
module

public import Rust.Translation.Emit.Context
public import Rattle.Logic.Semantics.Language.Floats

@[expose] public section
namespace Rust.TypedBody.Emit
open Miri.MIR

def scalarBytes : MIR.Ty → Option Nat
  | .bool => some 1
  | .int k => some (Rattle.Language.width (Translation.tagType k) / 8)
  | .float k => some (Rattle.Language.float_size k)
  | _ => none

def scalarType (f : MIR.Function) (t : Nat) : Except String Rattle.Language.Ty :=
  match f.types[t]? with
  | some .unit => pure .unit
  | some .bool => pure .bool
  | some (.int k) => pure (Translation.integer k)
  | some (.float fmt) => pure (.float fmt)
  | _ => throw "expected a scalar static type"

def checkScalar (t : Rattle.Language.Ty) (n : Nat) : Except String Unit := do
  match t with
  | .unit =>
      unless n == 0 do
        throw "invalid static unit"
  | .bool =>
      unless n < 2 do
        throw "invalid static bool"
  | .float fmt =>
      unless Rattle.Language.is_pattern fmt n do
        throw "invalid static float"
  | .int k =>
      unless n < 2 ^ Rattle.Language.width k do
        throw "invalid static integer"
  | .usize | .isize =>
      unless n < 2 ^ 64 do
        throw "invalid static word"
  | _ => throw "invalid static scalar"

-- A static has its own closed term environment. Project only the types
-- of this value, independent of its users' binders and type numbering.
abbrev StaticM := StateT (Array Rattle.Language.Term) (Except String)

def staticTerm (t : Rattle.Language.Term) : StaticM Nat := do
  let terms ← get
  let index := terms.idxOf t
  if index == terms.size then set (terms.push t)
  return index

def staticType (f : MIR.Function) (base : Nat) (layouts : Array MIR.Aggregate)
    : Nat → TyId → StaticM Rattle.Language.Ty
  | 0, _ => throw "recursive static type"
  | fuel + 1, id => do
      match f.types[id]? with
      | some (.ref .Not e) =>
          if f.types[e]? matches some (.slice _) | some (.dynamic ..) then
            throw "unsized static reference"
          return .non_null
      | some (.array e n) => return .array (← staticType f base layouts fuel e) n
      | some (.aggregate kind args) =>
          let some k := layouts.idxOf? kind | throw "missing static layout"
          let mut indices := #[]
          for arg in args do
            let t ← staticType f base layouts fuel arg
            let i ←
              match t with
              | .generic i => pure i
              | _ => staticTerm (.type_term t)
            indices := indices.push i
          return .generic (← staticTerm (.named_term (base + k) indices.toList))
      | _ => ofExcept (scalarType f id)

-- Traverse the same variant and field indices for a static constant
-- and for the code that initializes a thread-local on first access.
structure InitOps (m : Type → Type) (α : Type) where
  scalar : TyId → Nat → m α
  address : TyId → String → m α
  construct : TyId → Nat → List α → m α
  fill : TyId → Nat → α → m α

def initializer {m : Type → Type} [Monad m] [MonadExceptOf String m]
    {α : Type} (f : MIR.Function) (ops : InitOps m α)
    : Nat → TyId → MIR.Initializer → m α
  | 0,_,_ => throw "initializer exceeds type depth"
  | fuel + 1,id,value => do
      let some t := f.types[id]? | throw "missing initializer type"
      let visit := initializer f ops fuel
      match value,t with
      | .address name,.ref .Not elem =>
          unless f.promotions.any
                  (fun p =>
                    p.pointee == elem
                    && match p.initial with
                        | .named key false _ => key == name
                        | _ => false) do
            throw "missing immutable static of the requested type"
          ops.address id name
      | .scalar bits,_ =>
          let st ← ofExcept (scalarType f id)
          ofExcept (checkScalar st bits)
          ops.scalar id bits
      | .array values,.array e n =>
          unless values.length == n do
            throw "wrong array length"
          ops.construct id 0 (← values.mapM fun v => visit e (.scalar v))
      | .repeat bits,.array e n => ops.fill id n (← visit e (.scalar bits))
      | .fill item,.array e n => ops.fill id n (← visit e item)
      | .construct 0 xs,.array e n =>
          unless xs.length == n do
            throw "wrong array length"
          ops.construct id 0 (← xs.mapM (visit e))
      | .construct tag xs,.aggregate kind args =>
          let some fields := (Translation.layout kind).variants[tag]?
          | throw "bad static variant"
          unless fields.length == xs.length do
            throw "wrong static field count"
          let mut items := #[]
          for field in fields, x in xs do
            let .generic k := field | throw "invalid static field"
            let some elem := args[k]? | throw "missing static field"
            items := items.push (← visit elem x)
          ops.construct id tag items.toList
      | _,_ => throw "initializer type mismatch"

-- References to a named allocation resolve to its first declaration
-- across the crate, including references within static initializers.
def namedId (crate : MIR.Crate) (start : Nat) (name : String) : Option Nat := do
  let mut id := start
  for f in crate do
    for item in f.promotions do
      if let .named key .. := item.initial then
        if key == name then return id
      id := id + 1
  none

def promotion (crate : MIR.Crate) (start base : Nat) (layouts : Array MIR.Aggregate)
    (f : MIR.Function) (id : Nat) (data : MIR.Promotion)
    : Except String Rattle.Language.Static := do
  let fuel := f.types.size + 1
  let ty := staticType f base layouts fuel
  let ops : InitOps StaticM Rattle.Language.Constant :=
    {
      scalar := fun t bits => do return .scalar_constant (← ty t) bits
      address :=
        fun _ name => do
          let some target := namedId crate start name | throw "unlinked static"
          return .static_constant target 0
      construct :=
        fun t tag xs => do
          return .aggregate_constant (← ty t) tag (xs.foldr .next_constant .no_constants)
      fill := fun t n x => do return .repeat_constant (← ty t) n x
    }
  let (type,terms) ← (ty data.pointee).run #[]
  let (init,terms) ← (initializer f ops fuel data.pointee data.initial).run terms
  return ⟨id,terms.toList,type,init,false⟩

-- Use the same order here and when linking. Two functions can give
-- the same definition different local type numbers.
def threadLocals (start base : Nat) (layouts : Array MIR.Aggregate) (crate : MIR.Crate)
    : Except String
        (List (DefId × (Bool × Rattle.Language.ThreadLocal × MIR.Initializer))) := do
  let mut ids := []
  for f in crate do
    for t in f.types do
      if let .threadLocal id mutable elem initial := t then
        let value ← promotion crate start base layouts f id ⟨elem,initial⟩
        let decl :=
          (mutable,Rattle.Language.ThreadLocal.mk value.terms value.type,initial)
        if let some old := ids.lookup id then
          unless old == decl do
            throw s!"conflicting thread-local declarations for {id}"
        else
          ids := ids ++ [(id,decl)]
  return ids

end Rust.TypedBody.Emit
