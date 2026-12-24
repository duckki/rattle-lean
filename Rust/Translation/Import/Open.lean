-- Local: Capture rustc runtime bodies for Rust.Structural independently of executable linkage.
module

public import Rust.Translation.Import.Body
public import Rust.Translation.Projection.KnownCalls
public import Std.Data.HashSet.Basic

@[expose] public section
namespace Rust.Translation.Import
open Lean (FromJson ToJson)
open Miri.MIR

structure FunctionRef where
  definition : DefId
  path : String
  effect? : Option KnownCallEffect := none
  hasLocalBody? : Option Bool := none
deriving FromJson, ToJson

structure TypeRef where
  display : String
  function : Option FunctionRef
  -- Optional compiler shape for the static projection. The structural
  -- decoder and embedding continue to accept opaque types.
  shape? : Option Rust.MIR.Ty := none
  -- Payload behind a marker or an allocator omitted from the Box shape.
  hidden? : Option Nat := none
  -- An unresolved associated type. Its table index distinguishes arguments.
  associated? : Option DefId := none
  copyable? : Option Bool := none
deriving FromJson, ToJson

/-- Open constant slots preserve the difference between compiler allocations,
    type-system constants and unevaluated items. Display strings are diagnostic. -/
inductive Storage where
  | allocation : Nat → Storage
  | typeConstant : TypeConstId → Storage
  | unevaluated (definition : DefId) (promotion : Option Nat) (arguments : String)
deriving FromJson, ToJson

-- Only usize constants used by Repeat. A parameter is a rustc binder
-- number, independent of the operand's compiler constant index.
inductive RepeatLength where
  | known : Nat → RepeatLength
  | param : Nat → RepeatLength
deriving FromJson, ToJson

-- Each step gives the active variant and its field in the initializer.
structure StaticVariant where
  slot : Nat
  ty : TyId
  path : List (Nat × Nat)
  tag : Nat
deriving FromJson, ToJson

structure OpenItem where
  name : String
  definition : DefId
  dropBody : Bool
  types : Array TypeRef
  constants : Array String
  repeatLengths? : Option (Array (Option RepeatLength)) := none
  storage : Array Storage
  -- Compiler-provided byte lengths for immutable global memory slots.
  immutableBytes? : Option (Array (Option Nat)) := none
  -- Storage slot and reference type attested by rustc constant evaluation.
  staticRefs? : Option (Array (Nat × TyId)) := none
  staticValues? : Option (Array (Nat × TyId)) := none
  staticVariants? : Option (Array StaticVariant) := none
  emptyMutRefs? : Option (Array (Nat × TyId)) := none
  spans : Array Span
  scopes : Nat
  body : Body
deriving FromJson, ToJson

structure OpenDocument where
  schema : String
  compiler : String
  target : String
  bodies : Array OpenItem
deriving FromJson, ToJson

def OpenDocument.mir (d : OpenDocument) := d.bodies.map (·.body)

-- An out-of-range tag must never make all reference fields look
-- inactive. Check each step against this item's compiler type table.
def OpenItem.variantFields (f : OpenItem) (ty tag : Nat) : Option (List TyId) := do
  match ← f.types[ty]?.bind (·.shape?) with
  | .aggregate .option [t] => [[],[t]][tag]?
  | .aggregate .result [t,e] => [[t],[e]][tag]?
  | .aggregate kind ts =>
      if let some (_,arities) := kind.nominal then
        let n ← arities[tag]?
        let fields := (ts.drop (arities.take tag).sum).take n
        guard (fields.length == n)
        return fields
      guard (tag == 0)
      return ts
  | .borrowUnion fields => guard (tag == 0); return fields
  | .unit => guard (tag == 0); return []
  | _ => none

def OpenItem.validVariant (f : OpenItem) (fact : StaticVariant) : Bool :=
  Id.run do
    let some (.ref .Not t) := f.types[fact.ty]?.bind (·.shape?) | return false
    let mut ty := t
    for (tag,k) in fact.path do
      let some field := (f.variantFields ty tag).bind (·[k]?) | return false
      ty := field
    return (f.variantFields ty fact.tag).isSome

def OpenItem.check (f : OpenItem) : Result Unit := do
  if f.name.isEmpty then throw "missing body name"
  if let some lengths := f.repeatLengths? then
    unless lengths.size == f.constants.size do
      throw "invalid repeat length table"
  for slot in f.storage do
    if let .typeConstant i := slot then
      unless i < f.constants.size do
        throw "invalid constant index"
  if let some bytes := f.immutableBytes? then
    unless bytes.size == f.storage.size do
      throw "invalid immutable allocation table"
    for entry in bytes, slot in f.storage do
      if entry.isSome then
        unless slot matches .allocation _ do
          throw "immutable allocation is not compiler memory"
  for (slot,t) in f.staticRefs?.getD #[] do
    unless slot < f.storage.size
            && (f.types[t]?.bind (·.shape?) matches some (.ref .Not _)) do
      throw "invalid shared constant reference"
  for (slot,t) in f.staticValues?.getD #[] do
    unless (f.storage[slot]? matches some (.unevaluated ..))
            && (f.types[t]?.bind (·.shape?) matches some (.aggregate ..)) do
      throw "invalid static aggregate"
  let mut seen : Std.HashSet (Nat × TyId × List (Nat × Nat)) := {}
  for fact in f.staticVariants?.getD #[] do
    unless f.staticRefs?.any (·.contains (fact.slot,fact.ty)) do
      throw "variant without a static reference"
    let key := (fact.slot,fact.ty,fact.path)
    if seen.contains key || !f.validVariant fact then
      throw "invalid or repeated constant variant"
    seen := seen.insert key
  for (slot,t) in f.emptyMutRefs?.getD #[] do
    let some (.ref .Mut e) := f.types[t]?.bind (·.shape?)
    | throw "invalid empty mutable reference"
    unless (f.types[e]?.bind (·.shape?) matches some (.array _ 0))
            && (f.storage[slot]? matches some (.unevaluated _ (some _) _)) do
      throw "expected a promoted empty array"
  let refs : BodyRefs :=
    ⟨f.body, f.spans, f.scopes, f.storage.size, .compiler f.types.size f.constants.size⟩
  refs.check

def OpenDocument.check (d : OpenDocument) : Result Unit := do
  let mut seen : Std.HashSet (DefId × Bool) := {}
  let mut next := 0
  for f in d.bodies do
    let key := (f.definition, f.dropBody)
    if seen.contains key then throw s!"duplicate definition {f.name}"
    if f.dropBody && !seen.contains (f.definition, false) then throw "orphaned drop body"
    seen := seen.insert key
    for slot in f.storage do
      if let .allocation i := slot then
        unless i ≤ next do
          throw "invalid compiler allocation"
        if i == next then next := next + 1
    f.check.mapError fun e => s!"{f.name}: {e}"

def parseOpen (text : String) : Result OpenDocument := do
  let doc : OpenDocument ← decode text
  doc.check
  unless doc.mir.all Rust.Structural.runtime do
    throw "invalid runtime MIR body"
  return doc

end Rust.Translation.Import
