# Local: Verification tooling for the Lean port of Rattle.
"""Compare the Lean port of typed-body lowering with the pinned Rattle specification."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from common import OUT, RATTLE, ROOT, SEMANTICS, check_source, require
from observations import tokens
from reference import antt, mounts, project

sys.path.insert(0, str(ROOT / "tools"))
import rust_mir


def typed_project(work):
    libraries = mounts(SEMANTICS / "machine/tests")
    for crate, modules in [
        ("base", ["Text", "Item"]),
        ("body", ["Types", "Syntax", "Moves", "Intrinsics", "Erasure", "Lowering"]),
    ]:
        directory = "Typed" + crate.title()
        libraries[f"Rattle.{crate}.specs"] = work / directory
        src = project(directory, libraries, work)
        for name in modules:
            text = (RATTLE / "compiler" / crate / "specs" / f"{name}.antt").read_text()
            # Types declares child proof modules that need generated compiler libraries.
            if name == "Types":
                text = "".join(line for line in text.splitlines(True) if not line.startswith("pub mod "))
            (src / f"{name}.antt").write_text(text)
        (src / "Lib.antt").write_text("".join(f"pub mod {name}\n" for name in modules))
    probe = project("TypedRust", libraries, work)
    (probe / "Lib.antt").write_text("pub mod Probe\n")
    return probe / "Probe.antt"


def emit(data):
    prelude = Path(__file__).with_name("Typed.antt").read_text()
    module = rust_mir.run_lean(data + """
def main : IO Unit := do
  let m ← IO.ofExcept (Rust.TypedBody.ofCrate RustMir.source)
  IO.print (← IO.ofExcept (Rust.Tools.AnTT.emitModule m))
""")
    for lib, alias in [("Float", "F"), ("Arithmetic", "A")]:
        if alias + "." not in module:
            prelude = prelude.replace(f"use RattleIeee.{lib} as {alias}\n", "")
    return prelude + module


def lean_term(value):
    # Closed constructor data only. All other notation, strings, names and
    # comments are rejected before the result goes back into Lean.
    allowed = (r"[MFA]\.[a-z][a-z0-9_]*|\d+|[;(){}=∷]|\[\]|"
               r"\b(?:none|some|record|generics|parameter_count|terms|parameters|"
               r"result|variables|body)\b")
    require(not re.sub(allowed, "", value).strip(), "Unexpected syntax in AnTT output")
    return (value.replace("record {", "{").replace("M.", ".").replace("F.", ".").replace("A.", ".").replace(" = ", " := ")
            .replace(";", ",").replace(" ∷ ", " :: "))


def convert(text, metadata, body_only=False):
    data = "import Rust.Tools.AnTT\n" + rust_mir.source(text, metadata)
    module = emit(data)
    if body_only:
        return module
    check_source()
    # Each invocation checks and evaluates the same module even if another
    # conversion runs concurrently.
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        probe = typed_project(Path(tmp))
        probe.write_text(module)
        subprocess.run(antt("check", probe), check=True, stdout=sys.stderr)
        value = subprocess.check_output(antt("nf", probe, "observed", "--whole"), text=True)
    functions = """
set_option maxHeartbeats 0
set_option maxRecDepth 65536
def lowered : List (Option Rattle.Language.Function) :=
  """ + lean_term(value)
    # Compare all constructors and their grouping before linking, including
    # the results that no execution fixture reaches.
    printed = rust_mir.run_lean(data + functions + """
def main : IO Unit := do
  let m ← IO.ofExcept (Rust.TypedBody.ofCrate RustMir.source)
  let actual := m.lower
  let (_,instances) ← IO.ofExcept (Rust.TypedBody.Emit.signatures RustMir.source)
  let expected := RustMir.source.size + (Rust.Translation.workers RustMir.source).length
    + 2 * instances.length + (Rust.Translation.closureAdapters RustMir.source).length
    + (!(Rust.Translation.ownedTraits RustMir.source).isEmpty).toNat
  unless actual.length == lowered.length && actual.length == expected do
    throw (IO.userError "different function counts")
  for a in actual, b in lowered, i in [:expected] do
    unless a == b do
      throw (IO.userError s!"item {i}: lowering differs\\nLean {repr a}\\nAnTT {repr b}")
  IO.print (reprStr lowered)
""")
    require(list(tokens(value)) == list(tokens(printed)), "AnTT to Lean MIR round trip differs")
    count = len(rust_mir.declarations(text, metadata=metadata))
    print(f"Lean and AnTT lowering agree for {count} function{'s' if count != 1 else ''}", file=sys.stderr)
    return rust_mir.dump(data)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mir", type=Path, nargs="?")
    parser.add_argument("--check", action="store_true", help="run compiler comparisons")
    parser.add_argument("--metadata", type=Path)
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--body", action="store_true", help="only emit the AnTT module")
    args = parser.parse_args()
    if args.check:
        from check_rust_mir import check_execution, scope_fixture
        convert(*scope_fixture())
        check_execution(convert)
        sys.exit()
    if args.mir is None:
        parser.error("expected a MIR file or --check")
    try:
        metadata = json.loads(args.metadata.read_text()) if args.metadata else {}
        print(convert(rust_mir.link_text(args.mir, args.library), metadata, args.body), end="")
    except (ValueError, KeyError, IndexError, TypeError, subprocess.CalledProcessError) as e:
        parser.error(str(e))
