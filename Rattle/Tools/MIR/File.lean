-- File framing follows rattle/compiler/cli/src/{disk,mir_file,steps}.rt.
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
module

public import Rattle.Logic.Semantics.Language.Limits
public import Rattle.Tools.MIR.Checksum
public import Rattle.Tools.MIR.Decode.Items
public import Std.Data.HashMap

@[expose] public section
namespace Rattle

structure Named (α : Type) where
  id : Nat
  name : String
  item : α
deriving Repr, BEq

/-- MIR definitions with their file metadata. Whole programs also name an entry point. -/
structure MIR where
  compiler : Option String
  limits : Language.CompilationConfig
  main : Option Language.FunctionId
  functions : List (Named Language.Function)
  declarations : List (Named Codec.Declaration)
  foreign : List String
deriving Repr, BEq

namespace Codec
def name : Parser String := do
  text (← compact)

def named {α : Type} (action : Parser α) : Parser (Named α) := do
  let id ← word64
  let path ← name
  return ⟨id, path, ← packedField action⟩

def header : Parser String := do
  let c ← get
  let some len := c.bytes.data.findIdx? (· == 10) | failureAt "missing file header"
  let ["rattle", compiler, "mir"] := (← text len).splitOn " "
  | failureAt "expected rattle COMPILER mir"
  if compiler.isEmpty then failureAt "missing compiler id"
  let _ ← byte
  -- cli/steps.rt uses Versions::none(), a pair of empty lists.
  unless (← word64) == 10 do
    failureAt "unexpected link versions"
  checked 2 do
    unless (← number 2) == 0 do
      failureAt "nonempty link versions"
  return compiler

def decode (bytes : ByteArray) (limit := 512) : Except String MIR :=
  parse bytes do
    let compiler ← header
    let depth ← checked 4 word32
    checked ((← remaining) - 8) do
      let functions ← many (← compact) (named (getFunction limit))
      let declarations ← many (← compact) (named (getDeclaration limit))
      let foreign ← many (← compact) name
      return ⟨some compiler, ⟨depth⟩, none, functions, declarations, foreign⟩

/-- Whole-program MirFile from verdict --mir. The final rope contains opaque
    optimization hints. We validate its framing without expanding zero runs. -/
def decodeWhole (bytes : ByteArray) (limit := 512) : Except String MIR :=
  parse bytes
  <| checked (bytes.size - 8) do
    let depth ← word32
    let main ← word64
    let units ←
      many (← compact) do
        let fs ← many (← compact) (named (getFunction limit))
        let ds ← many (← compact) (named (getDeclaration limit))
        return (fs, ds)
    let mut hintLength := 0
    for _ in [:(← compact)] do
      let len ← word64
      let _ ← takeBytes len
      hintLength := hintLength + len + (← word64)
      if hintLength >= 2 ^ 64 then failureAt "optimizer hint length overflow"
    return ⟨none, ⟨depth⟩, some main, units.flatMap Prod.fst, units.flatMap Prod.snd, []⟩

end Codec

namespace MIR

def checkIds (mir : MIR) : Except String Unit := do
  let mut ids : Std.HashMap Nat String := {}
  for (id, name)
      in mir.functions.map (fun f => (f.id, f.name))
          ++ mir.declarations.map (fun d => (d.id, d.name)) do
    if let some other := ids[id]? then
      throw s!"duplicate item id {id} ({name} and {other})"
    ids := ids.insert id name

def decode (bytes : ByteArray) (limit := 512) : Except String MIR := do
  let mir ←
    if bytes.extract 0 7 == "rattle ".toUTF8 then
      Codec.decode bytes limit
    else
      Codec.decodeWhole bytes limit
  mir.checkIds
  return mir

def load (path : System.FilePath) (limit := 512) : IO MIR := do
  match decode (← IO.FS.readBinFile path) limit with
  | .ok mir => return mir
  | .error e => throw (IO.userError s!"{path}: {e}")

end MIR
end Rattle
