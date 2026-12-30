-- Local: Run the executable premises of the judgment tactics across open captures.
import Rust.Proofs.Coverage.ResultBounds

open Rust Rust.Coverage Rust.Translation Rust.Translation.Import
open Rattle.Language Rattle.Sep.Statements

namespace Scan
def scan (doc : OpenDocument) (i : Nat) (env : LinkInputs := {symbolic := true})
    : String :=
  Id.run do
    let root ←
      match doc.linkRoot i env with
      | .ok r => pure r
      | .error msg => return s!"resolve\t-\t-\t{msg}"
    let some m := root.crate[0]? | return "resolve\t-\t-\tmissing root"
    let out ←
      match Rust.translate root.crate with
      | .ok file => pure file
      | .error msg => return s!"lower\t-\t-\t{msg}"
    let some entry := out.functions[0]? | return "lower\t-\t-\tmissing lowered root"
    unless entry.id == 0 do return "lower\t-\t-\tunexpected root identifier"
    let f := entry.item
    let some item := doc.bodies[i]? | return "resolve\t-\t-\tmissing item"
    let p := linkedModes root item m
    let s :=
      (ResultBounds.project root p (fun _ => False)).bind (some f)
    let n := m.body.basicBlocks.size
    let live := List.range n
    if !live.all (fun b => (s.accesses f b).isSome) then
      return "rows\t-\t-\tmissing access projection"
    let safe := checkBorrow root p f n
    let generic := m.parameters > 0
    let typed := if generic then uniformCheck s f else typing out m s f
    let stage := if generic then "generic" else "ok"
    let detail := if generic then s!"{m.parameters} binders" else "-"
    let bounds :=
      if typed && !safe && ResultBounds.check root p f then
        let projection := ResultBounds.project root p (fun _ => False)
        s!" outlivesResult={repr (ResultBounds.required projection).eraseDups}"
      else ""
    return s!"{stage}\t{typed}\t{safe}\t{detail}{bounds}"
end Scan

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected captures directory")
  IO.println "capture\tindex\tstage\ttyped\tborrow\tdetail"
  for file
      in (← System.FilePath.readDir dir).qsort (fun a b => a.fileName < b.fileName) do
    unless file.fileName.endsWith ".json" do
      continue
    let .ok doc := Rust.Translation.Import.parseOpen (← IO.FS.readFile file.path)
    | throw (IO.userError file.fileName)
    for i in [:doc.bodies.size] do
      IO.println s!"{file.fileName}\t{i}\t{Scan.scan doc i}"
