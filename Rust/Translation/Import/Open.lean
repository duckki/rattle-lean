-- Local: Capture rustc runtime bodies for Rust.Structural independently of executable linkage.
module

public import Rust.Translation.Import.Body
public import Std.Data.HashSet.Basic

@[expose] public section
namespace Rust.Translation.Import
open Lean (FromJson ToJson)
open Miri.MIR

structure FunctionRef where
  definition : DefId
  path : String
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

structure OpenItem where
  name : String
  definition : DefId
  dropBody : Bool
  types : Array TypeRef
  constants : Array String
  repeatLengths? : Option (Array (Option RepeatLength)) := none
  storage : Array Storage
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

def OpenItem.check (f : OpenItem) : Result Unit := do
  if f.name.isEmpty then throw "missing body name"
  if let some lengths := f.repeatLengths? then
    unless lengths.size == f.constants.size do
      throw "invalid repeat length table"
  for slot in f.storage do
    if let .typeConstant i := slot then
      unless i < f.constants.size do
        throw "invalid constant index"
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
