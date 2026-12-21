-- Local: Lean source printer for decoded Rattle MIR.
module

public import Rattle.Tools.MIR.Link

@[expose] public section
namespace Rattle.MIR

-- Use generated numeric identifiers only. Item names and compiler IDs are
-- string literals, including when they contain quotes or Lean keywords.
def dumpLean (mir : MIR) : String :=
  Id.run do
    let mut out :=
      "module\n\npublic import Rattle\nmeta import Rattle\n\n@[expose] public section\nnamespace RattleDump\n\n"
    out := out ++ "set_option maxRecDepth 65536\nset_option maxHeartbeats 0\n\n"
    for f in mir.functions do
      out :=
        out
        ++ s!"def function_{f.id} : Rattle.Language.Function :=\n  {(reprStr f.item).replace "\n" "\n  "}\n\n"
    for d in mir.declarations do
      out :=
        out
        ++ s!"def declaration_{d.id} : Rattle.Codec.Declaration :=\n  {(reprStr d.item).replace "\n" "\n  "}\n\n"
    let fs := mir.functions.map fun f => s!"⟨{f.id}, {reprStr f.name}, function_{f.id}⟩"
    let ds :=
      mir.declarations.map fun d => s!"⟨{d.id}, {reprStr d.name}, declaration_{d.id}⟩"
    out := out ++ "def mir : Rattle.MIR := {\n"
    out :=
      out ++ s!"  compiler := {reprStr mir.compiler}\n  limits := {reprStr mir.limits}\n"
    out := out ++ s!"  main := {reprStr mir.main}\n"
    out := out ++ "  functions := [" ++ String.intercalate ",\n    " fs ++ "]\n"
    out := out ++ "  declarations := [" ++ String.intercalate ",\n    " ds ++ "]\n"
    out := out ++ s!"  foreign := {reprStr mir.foreign}\n"
    return out
    ++ "}\n\ndef program : Rattle.Denotation.Program := mir.program\n\nend RattleDump\n"

end Rattle.MIR
