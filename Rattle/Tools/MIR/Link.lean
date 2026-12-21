-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Reference: rattle/compiler/interpreter/src/program.rt
-- Reference: rattle/compiler/base/src/item.rt
module

public import Rattle.Logic.Semantics.Denotation.Program
public import Rattle.Tools.MIR.File

@[expose] public section
namespace Rattle.MIR

def link (a b : MIR) : Except String MIR := do
  unless a.compiler.isSome && a.compiler == b.compiler && a.limits == b.limits do
    throw "expected crates from the same compiler with the same limits"
  let mir :=
    {
      a with
        functions := a.functions ++ b.functions
        declarations := a.declarations ++ b.declarations,
        foreign := a.foreign ++ b.foreign
    }
  mir.checkIds
  return mir

def entryId (mir : MIR) (path : String) : Except String Nat := do
  if path == "@main" then
    let some id := mir.main | throw "crate MIR requires an entry name or id"
    return id
  if let some id := path.toNat? then return id
  match mir.functions.filter (·.name == path) with
  | [f] => return f.id
  | [] => throw s!"no function named {path}"
  | _ => throw s!"ambiguous entry {path}, use a numeric id"

-- ItemId.root("core").child("any").child("spelling").child("Identity")
-- from compiler/interpreter/src/program.rt and compiler/base/src/item.rt.
def core_any_trait : Language.TraitId :=
  let mix := fun (hash : UInt64) (b : UInt8) => (hash ^^^ b.toUInt64) * 0x100000001b3
  let child := fun hash (s : String) => mix (s.toUTF8.data.foldl mix hash) 0xff
  (["core", "any", "spelling", "Identity"].foldl child 0xcbf29ce484222325).toNat

def program (mir : MIR) (target := Language.x86_64) : Denotation.Program :=
  let fs := Std.HashMap.ofList (mir.functions.map fun f => (f.id, f.item))
  let ds := Std.HashMap.ofList (mir.declarations.map fun d => (d.id, d.item))
  {
    declarations :=
      {
        target,
        limits := mir.limits,
        any_trait := core_any_trait
        types :=
          fun id =>
            match (ds[id]? : Option Codec.Declaration) with
            | some (.type_definition t) => some t
            | _ => none
        impls :=
          fun id =>
            match (ds[id]? : Option Codec.Declaration) with
            | some (.impl i) => some i
            | _ => none
        thread_locals :=
          fun id =>
            match (ds[id]? : Option Codec.Declaration) with
            | some (.thread_local t) => some t
            | _ => none
      }
    functions := fun id => fs[id]?
    statics :=
      mir.declarations.filterMap
        fun d =>
          match d.item with
          | .static s => some s
          | _ => none
    foreign := Denotation.no_foreign_code
    system_calls := fun _ => none
  }

end Rattle.MIR
