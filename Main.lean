-- Local: Command line interface to the Lean interpreter.
import Rattle

open Rattle

def usage := "lake exe rattle list FILE [DEPENDENCY ...]\n\
  lake exe rattle interpret ENTRY FUEL FILE [DEPENDENCY ...]\n\
  lake exe rattle dump OUTPUT.lean FILE [DEPENDENCY ...]\n\
  ENTRY is a qualified name, a decimal item ID, or @main for a whole program."

def loadFiles (file : String) (dependencies : List String) : IO MIR := do
  let mut mir ← MIR.load file
  for path in dependencies do
    mir ← IO.ofExcept (mir.link (← MIR.load path))
  return mir

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "list" :: file :: deps =>
        let mir ← loadFiles file deps
        for f in mir.functions do
          let mark := if mir.main == some f.id then " (@main)" else ""
          IO.println s!"{f.id}\t{f.name}{mark}"
    | "interpret" :: entry :: fuel :: file :: deps =>
        let some n := fuel.toNat? | throw (IO.userError "expected nonnegative fuel")
        let mir ← loadFiles file deps
        let (outcome, trace) ← IO.ofExcept (mir.interpret entry n)
        IO.println (reprStr outcome)
        unless trace.isEmpty do
          IO.println (reprStr trace)
    | "dump" :: output :: file :: deps =>
        let mir ← loadFiles file deps
        unless output.endsWith ".lean" do
          throw (IO.userError "expected a .lean output file")
        IO.FS.writeFile output mir.dumpLean
    | ["--help"] | ["-h"] => IO.println usage
    | _ =>
        IO.eprintln usage
        return 2
    return 0
  catch e =>
    IO.eprintln e
    return 1
