# Local: Repository checks for the Rust MIR translation.
"""Compare Rust and Lean execution for a fresh rustc MIR capture."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/rust"
TOOLCHAIN = (FIXTURES / "rust-toolchain").read_text().strip()
RUSTC = ("rustup", "run", TOOLCHAIN, "rustc")
EXPORTER = ROOT / "build/mir-export/debug/mir-export"
BINDINGS = {"client", "suspend", "dispatch", "iterators"}
MODELS = {"strings": ["string"], "collections": ["vec", "iter"],
          "iterators": ["iter"], "views": ["views"]}


def run(*command):
    return subprocess.check_output(command, cwd=ROOT, text=True)


def scope_fixture():
    return (FIXTURES / "ScopeBodies.lean.in").read_text()


def fixture(out, stem, *flags, path=None, proofs=True):
    args = [EXPORTER, path or FIXTURES / f"{stem}.rs", *flags]
    if proofs:
        # The older equality lemmas use source position zero everywhere.
        args.append("--erase-locations")
    if stem in BINDINGS:
        args.extend(["--bindings", FIXTURES / f"{stem}.json"])
    if stem == "client":
        args.extend(["--library", FIXTURES / "library.rs"])
    if stem == "vector":
        args.extend(["-O", "-Coverflow-checks=yes"])
    for name in MODELS.get(stem, []):
        args.extend(["--model", name])
    wire = out / f"{stem}.json"
    wire.write_text(run(*args))
    return source(wire, stem)


def source(wire, stem=None):
    binding = "imported" if stem == "vector" else "source"
    data = f'''import Rust
import Rust.Tools.Import
namespace RustMir
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def {binding} : Rust.MIR.Crate := rust_crate% {json.dumps(str(wire.resolve()), ensure_ascii=False)} 1001
'''
    if stem == "vector":
        data += (FIXTURES / "VectorProbe.lean.in").read_text()
    return data + "end RustMir\n"


def run_lean(data):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        path = Path(tmp) / "Import.lean"
        path.write_text(data)
        result = subprocess.run(["lake", "env", "lean", "--run", path], cwd=ROOT,
                                text=True, capture_output=True)
        if result.returncode:
            raise ValueError(result.stdout + result.stderr)
        return result.stdout


def dump(data):
    return run_lean(data + """
def main : IO Unit := do
  let mir ← IO.ofExcept (Rust.translate RustMir.source)
  IO.ofExcept mir.checkIds
  IO.print mir.dumpLean
  IO.println "namespace RustMir"
  IO.println "export RattleDump (mir)"
  for f in mir.functions do
    if f.name == "identity" then
      IO.println s!"abbrev fn_identity := RattleDump.function_{f.id}"
  IO.println "end RustMir"
""")


def check_coverage():
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        extra = scope_fixture()
        probe = out / "Scopes.lean"
        probe.write_text("import Checks.RustStorage\nimport Checks.RustRoutes\n"
                         + extra + (FIXTURES / "Scopes.lean.in").read_text())
        subprocess.run(["lake", "env", "lean", probe], cwd=ROOT, check=True)
        for name, expected, claim in [
            ("discard", "discard", """
example : (Tests.Rust.Translation.result RustMir.source[0]).isSome = true := generic_drop
"""),
            ("discard_pair", "discardPair", """
example : (Tests.Rust.Translation.result RustMir.source[0]).isSome = true := pair_drop
example : ∃ f, Tests.Rust.Translation.result RustMir.source[0] = some f ∧
    Rust.BorrowSafe (dropSource RustMir.source[0]) f := discard_pair_safe
"""),
        ]:
            data = fixture(out, name)
            lean = out / "Discard.lean"
            lean.write_text("import Checks.RustCoverage\n" + data
                            + f"open Tests.Rust.Coverage\nexample : RustMir.source = #[{expected}] := rfl\n"
                            + claim)
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        for panic, variant, claim in [
            ("abort", "false", """
example : Rust.Coverage.LinkedCrateCoverage RustMir.source drops := abort_covered
"""),
            ("unwind", "true", """
example : Rust.Coverage.LinkedCrateCoverage RustMir.source drops := unwind_covered
"""),
        ]:
            data = fixture(out, "drop_two", f"-Cpanic={panic}")
            lean = out / "Drops.lean"
            lean.write_text("import Checks.RustUniversal\n" + data
                            + "open Tests.Rust.Universal\n"
                            + f"example : RustMir.source = #[dropTwo {variant}] := rfl\n"
                            + claim)
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked generic drops, aggregate glue and both panic strategies against fresh MIR")

        for stem, flags, namespace in [
            ("exclusive_tree", [], ".Original"),
            ("exclusive_tree", ["--cfg", "with_pack"], ""),
            ("exclusive_chain", [], ".Chain"),
        ]:
            lean = out / "Exclusive.lean"
            body = fixture(out, stem, *flags)
            lean.write_text("import Checks.RustExclusiveTree\n" + body + f"""
open Tests.Rust.ExclusiveTree{namespace}
example : RustMir.source = crate := rfl
example : Rust.Coverage.SourceChecked RustMir.source facts := source_checked
example : Rust.Coverage.LinkedCrateCoverage RustMir.source facts := covered
example (env) : Rust.Coverage.OpenCrateCoverage RustMir.source env facts := open_covered env
""")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked recursive exclusive references in trees, new boxes and linked lists")

        (out / "open-recursive.json").write_text(run(EXPORTER, FIXTURES / "recursive.rs", "--open"))
        lean = out / "Recursive.lean"
        lean.write_text("import Rust.Proofs.Coverage.Owned\n"
                        "import Rust.Proofs.BorrowSafety.Families\n"
                        "import Rust.Translation.Projection.Import\n"
                        + fixture(out, "recursive")
                        + (FIXTURES / "Recursive.lean.in").read_text())
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked mutual recursion and independent regions in open and linked MIR")

        lean = out / "Flags.lean"
        lean.write_text("import Checks.RustFlags\n" + fixture(out, "flags") + """
open Tests.Rust.Flags
example : RustMir.source = #[maybe] := rfl
example : Rust.Coverage.SourceChecked RustMir.source facts := source_checked
example (env) : Rust.Coverage.OpenCrateCoverage RustMir.source env facts := open_covered env
example : Rust.Coverage.LinkedCrateCoverage RustMir.source facts := covered
example : ¬ Rust.Coverage.LinkedCrateCoverage RustMir.source coarse := untracked
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked conditional ownership with and without tracking compiler drop flags")

        lean = out / "Fresh.lean"
        lean.write_text("import Checks.RustFresh\n" + fixture(out, "fresh") + """
open Tests.Rust.Fresh
example : RustMir.source = crate := rfl
example : Rust.Coverage.LinkedCrateCoverage RustMir.source facts := covered
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked fresh exclusive results from Box::leak against fresh MIR")

        lean = out / "Promoted.lean"
        lean.write_text("import Checks.RustUniversal\n" + fixture(out, "promoted") + """
open Tests.Rust.Universal
example : RustMir.source = promoted := rfl
example : (Rust.translate RustMir.source).isOk = true := promoted_translates
example : Rust.Coverage.LinkedCrateCoverage RustMir.source staticFacts := promoted_covered
example : ¬ Rust.Coverage.LinkedCrateCoverage RustMir.source drops := missing_summary
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        for n in (0, 255):
            rust = out / "byte.rs"
            rust.write_text(f"pub fn static_ref() -> &'static u8 {{ &{n} }}\n")
            lean.write_text("import Checks.RustUniversal\n" + fixture(out, "byte", path=rust)
                            + f"example : RustMir.source = Tests.Rust.Universal.byteCrate {n} := rfl\n")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked static-reference coverage, byte promotions and missing call evidence against fresh MIR")

        lean = out / "Pointers.lean"
        lean.write_text("import Checks.RustBounds\nimport Rust.Proofs.Coverage.LinkedCrate\n" + fixture(out, "memory") + """
open Rust.Translation
-- choice takes the address of a function, copies it and then moves the
-- callee before reading the argument and writing the successful result.
example : sourceEvents RustMir.source[9] {} 1 = some ([(3,⟨[],.write⟩)],[3]) := by decide +kernel
example : sourceEvents RustMir.source[9] {} 3 = some
    ([(3,⟨[],.copy⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩),(1,⟨[],.copy⟩),(2,⟨[],.write⟩)],[4]) :=
  by decide +kernel
example : routesAt RustMir.source[9] {} 3 = some [] := by decide +kernel
-- Taking the raw address observes the reference without copying its referent.
example : sourceEvents RustMir.source[0] {} 0 = some
    ([(0,⟨[],.inspect⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) := by decide +kernel
-- Each access through an owned pointer, including cleanup, is projected.
example : (List.range RustMir.source[5].body.basicBlocks.size).all (fun b =>
    (sourceEvents RustMir.source[5] {} b).isSome && (routesAt RustMir.source[5] {} b).isSome) :=
  by decide +kernel
-- Float casts and subslice borrows preserve ordered operand reads.
example : [RustMir.source[13],RustMir.source[14],RustMir.source[15],RustMir.source[16]].all
    (fun f => (List.range f.body.basicBlocks.size).all fun b =>
      (sourceEvents f {} b).isSome && (routesAt f {} b).isSome) := by decide +kernel
-- The UTF-8 literal is a shared static, independent of input lifetimes.
open Rust.Borrow.Flow in
example : ∃ f, linkedFunction #[RustMir.source[19]] 0 = some f ∧
    Analyzed (borrowSource #[RustMir.source[19]] 0 (fun _ _ => ⟨False,False⟩) (fun _ => False)) f := by
  let f := {(linkedFunction #[RustMir.source[19]] 0).get (by decide +kernel) with parameters := []}
  exact ⟨f,by decide +kernel,analyzed_iff.mpr
    (static_return _ _ rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl)⟩
-- Bulk operations need separate raw memory evidence. The safe
-- exchange has two mutable loans, each moved at the first call.
example : sourceEvents RustMir.source[22] {} 2 = none := by decide +kernel
example : routesAt RustMir.source[23] {moved := fun _ n => n == 7 || n == 8} 0 =
    some [(7, ⟨[⟨(5,[]),true⟩,⟨(6,[]),true⟩],(4,[]),[],[],[],[],none⟩)] := by decide +kernel
-- Try::branch transfers Some's shared reference into Continue. An early
-- return through FromResidual leaves the success payload inactive.
open Rust.Borrow.Places in
example : routesAt RustMir.source[24] {} 0 = some
    [(0,⟨[⟨(0,[]),false⟩],(2,[]),[((0,.right :: field 0),(2,field 0))],[],[],[],none⟩)] :=
  by decide +kernel
open Rust.Borrow.Places in
example : routesAt RustMir.source[24] {} 4 = some
    [(0,⟨[],(1,[]),[],[],[(1,.right :: field 0)],[],none⟩)] := by decide +kernel
example : (List.range RustMir.source[24].body.basicBlocks.size).all (fun b =>
    (sourceEvents RustMir.source[24] {} b).isSome && (routesAt RustMir.source[24] {} b).isSome) :=
  by decide +kernel
-- Project the raw read explicitly. This gives no permission to dereference it.
example : sourceEvents RustMir.source[1] {} 1 =
    some ([(2,⟨[.behind],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) := by decide +kernel
""" + (FIXTURES / "BoxBorrow.lean.in").read_text())
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked indirect-call events and scalar Box coverage against fresh MIR")

        for stem, proofs in [
            ("owned", ["BoxLifetime", "BoxChain"]),
            ("tree", ["TreeBorrow"]),
            ("async", ["PollBorrow"]),
            ("suspend", ["SuspendBorrow"]),
            ("dispatch", ["DispatchBorrow"]),
        ]:
            lean = out / f"{stem}_borrow.lean"
            lean.write_text("import Checks.RustBounds\nimport Rust.Proofs.BorrowSafety.Origins\n"
                            "import Rust.Proofs.BorrowSafety.Routes\n"
                            "import Rust.Proofs.Coverage.Values\n" + fixture(out, stem)
                            + "".join((FIXTURES / f"{name}.lean.in").read_text() for name in proofs))
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
            print(f"Checked {', '.join(proofs)} against fresh {stem}.rs MIR")

        data = fixture(out, "unwind")
        lean = out / "Cleanup.lean"
        lean.write_text("import Rust.Translation.Projection.Borrow\n" + data + """
open Rust.Translation
-- The original call block forks after the statements. Each arm reads
-- the argument, and only the normal arm initializes the result slot.
example : sourceEvents RustMir.source[2] {} 0 = some ([],[5,6]) := by decide +kernel
example : sourceEvents RustMir.source[2] {} 5 =
    some ([(1,⟨[],.copy⟩),(2,⟨[],.write⟩)],[1]) := by decide +kernel
example : sourceEvents RustMir.source[2] {} 6 =
    some ([(1,⟨[],.copy⟩)],[3]) := by decide +kernel
def lastUse : BorrowInfo := {moved := fun bb i => bb == 0 && i == 0}
example : sourceEvents RustMir.source[2] lastUse 6 =
    some ([(1,⟨[],.move⟩)],[3]) := by decide +kernel
example : sourceEvents RustMir.source[2] {} 4 = some ([],[]) := by decide +kernel
def flow := borrowSource RustMir.source 2 (fun _ _ => ⟨True,True⟩) (fun _ => True)
example : flow.returnsAt 2 = true := rfl
example : flow.returnsAt 4 = false := rfl
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked call arguments, result writes and abrupt exits on cleanup edges")

        data = fixture(out, "patterns")
        lean = out / "Patterns.lean"
        lean.write_text("import Checks.RustComponents\n" + data + """
open Tests.Rust.Components
example : RustMir.source[6] = again := rfl
example : RustMir.source[7] = first := rfl
example : Verified RustMir.source[6] := again_safe
example : Verified RustMir.source[7] := first_safe
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked reference repetition and constant selection against fresh MIR")

        for name, module, claims in [
            ("ref_store", "StoreLoop", """
example : Rust.Coverage.LinkedCrateCoverage RustMir.source (facts (some 0)) := covered
example : ¬ Rust.Coverage.LinkedCrateCoverage RustMir.source (facts none) := missing_region
example : ¬ Rust.Coverage.LinkedCrateCoverage RustMir.source (facts (some 1)) := too_short
"""),
            ("ref_index", "Index", """
example : Rust.Coverage.LinkedCrateCoverage RustMir.source facts := covered
example : Rust.Coverage.LinkedCrateCoverage RustMir.source (distinctFacts True) := different_origins
example : ¬ Rust.Coverage.LinkedCrateCoverage RustMir.source (distinctFacts False) := short_alternative
"""),
        ]:
            flags = [*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=metadata", FIXTURES / f"{name}.rs"]
            lean = out / f"{module}.lean"
            lean.write_text(f"import Checks.Rust{module}\n" + fixture(out, name)
                            + f"open Tests.Rust.{module}\nexample : RustMir.source = #[mir] := rfl\n"
                            + claims)
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
            if name == "ref_store":
                check_diagnostic(flags, "short", "E0621", out)
        print("Checked reference stores across a loop, dynamic indexing and rustc diagnostic E0621")


def check_diagnostic(flags, cfg, expected, out):
    result = subprocess.run([*flags, "--cfg", cfg, "--error-format=json", "-o", out / f"{cfg}.rmeta"],
                            cwd=ROOT, text=True, capture_output=True)
    codes = {(json.loads(line).get("code") or {}).get("code") for line in result.stderr.splitlines()}
    if result.returncode == 0 or expected not in codes:
        raise SystemExit(f"Expected {expected} for {cfg}\n{result.stderr}")


def check_borrows():
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        flags = [*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=metadata", FIXTURES / "borrow.rs"]
        data = fixture(out, "borrow")
        # Instantiate the Lean proofs on freshly emitted MIR.
        lean = out / "Borrow.lean"
        lean.write_text(
            "import Checks.RustBorrow\nimport Checks.RustEntry\nimport Checks.RustRoutes\nimport Checks.RustComponents\n"
            "import Checks.RustStorage\nimport Checks.Resources\n"
            "import Checks.RustControl\nimport Checks.RustEdges\nimport Checks.RustCoverage\n"
            + data + (FIXTURES / "Borrow.lean.in").read_text()
        )
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        # The optimized call to mem::replace has no receiver temporary.
        # Check the isolated function with and without final-use evidence.
        flags.extend(["--cfg", "reservation"])
        data = fixture(out, "reservation", "--cfg", "reservation", path=FIXTURES / "borrow.rs")
        lean.write_text("import Checks.RustRoutes\n" + data + """
open Tests.Rust.Routes.Replace
example : RustMir.source[4] = mir := rfl
example : Rust.Coverage.LinkedCrateCoverage #[RustMir.source[4]] (facts true) := covered
example : ¬ Rust.Coverage.LinkedCrateCoverage #[RustMir.source[4]] (facts false) := literal_copy
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked last use of a mutable receiver in optimized mem::replace")
        for cfg, expected in [
            ("outer_shared", "E0594"), ("double_move", "E0382"), ("overlap", "E0499"),
            ("same_field", "E0499"), ("same_referent", "E0499"), ("moved_field", "E0382"),
            ("join_conflict", "E0499"), ("missing_init", "E0381"), ("double_init", "E0384"),
            ("explicit", "E0503"), ("immutable", "E0596"), ("conditional", "E0506"),
            ("late_child", "E0506"), ("late_nested", "E0506"),
            ("late_branch", "E0506"), ("escape_stack", "E0515"),
        ]:
            check_diagnostic(flags, cfg, expected, out)
        print("Checked borrow fixtures and rustc diagnostics E0381, E0382, E0384, E0499, E0503, E0596, E0506, E0515, E0594")


def check(overflow, convert=dump):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        flags = [*RUSTC, "--edition=2021", "-C", f"overflow-checks={overflow}"]
        run(*flags, FIXTURES / "Compare.rs", "-o", out / "compare")
        expected = json.loads(run(out / "compare"))
        data = fixture(out, "core", f"-Coverflow-checks={overflow}")
        # Check the source correspondence as well as the executable output.
        identity = out / "Identity.lean"
        identity.write_text("import Checks.Resources\n" + data + """
-- Use all the raw bodies, including generic definitions, with arbitrary bindings.
private def bodies : Array Miri.MIR.Body := RustMir.source.map Rust.MIR.Function.body

open Rust.Structural in
example (env : Nat → Interface) :
    ∃ (m : Rust.TypedBody.Module) (fs : List Rattle.Language.Function),
      embedCrate bodies env = some m ∧ m.lower = fs.map some ∧ fs.length = bodies.size := by
  have valid : bodies.all runtime = true := by decide +kernel
  obtain ⟨m,fs,ok,_,_,size,lower,_⟩ :=
    crate_embedding bodies env (Array.all_eq_true_iff_forall_mem.mp valid)
  exact ⟨m,fs,ok,lower,size⟩

example : Tests.Resources.VerifiedIdentity RustMir.source[0] Tests.Rust.identity :=
  Tests.Resources.identity_safe

-- Specialize the same generic move to bool through the open embedding.
example : Tests.Resources.Structural.VerifiedTransfer RustMir.source[0] true :=
  Tests.Resources.Structural.safe_identity true

open Rust.Translation in
example : sourceEvents RustMir.source[7] {} 1 =
    some ([(1,⟨[],.copy⟩),(0,⟨[.left],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[]) :=
  by decide +kernel

open Rust.Translation in
example : sourceEvents RustMir.source[8] {} 1 =
    some ([(1,⟨[],.copy⟩),(0,⟨[.behind,.left],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[]) :=
  by decide +kernel

open Rust.Translation in
example : routesAt RustMir.source[8] {} 0 =
    some [(0,⟨[⟨(0,[]),false⟩],(3,[]),[],[],[],[],none⟩)] := by decide +kernel
""")
        subprocess.run(["lake", "env", "lean", identity], cwd=ROOT, check=True)
        lean = out / "Compare.lean"
        printed = convert(data)
        lean.write_text(printed.replace("module\n", "module\npublic import Checks.Rust\n", 1)
                        + (FIXTURES / "Compare.lean.in").read_text())
        result = subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout)
        actual = json.loads(result.stdout)
        if actual != expected:
            raise SystemExit(f"Rust {expected}\nLean {actual}")
        version = run(*RUSTC, "--version").strip()
        print(f"{len(actual)} observations agree with overflow-checks={overflow} ({version})")


def check_execution(convert=dump):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        run(*RUSTC, "--edition=2021", "-C", "overflow-checks=yes",
            FIXTURES / "CompareExtended.rs", "-o", out / "extended")
        native = json.loads(run(out / "extended"))
        extended = {"views", "strings", "collections", "vector", "memory", "client", "dispatch", "iterators", "tree", "owned", "suspend", "patterns", "records"}
        if set(native) != extended:
            raise ValueError("unexpected native observation groups")
        compared = 0
        for stem in ["discard", "promoted", "memory", "records", "async", "client", "vector",
                     "collections", "strings", "views", "dispatch", "iterators", "tree", "owned",
                     "suspend", "patterns", "unwind", "drop_shapes", "borrow"]:
            template = "Typed" + {"discard": "Drop", "drop_shapes": "Shapes"}.get(stem, stem.title())
            if stem == "client":
                probe = out / "DropValue.lean"
                probe.write_text(fixture(out, "library") + """
example : {RustMir.source.back?.get (by decide) with name := "core::mem::drop"} =
    Rust.MIR.dropValue := rfl
""")
                run("lake", "env", "lean", probe)
            data = convert(fixture(out, stem, proofs=False))
            if stem in ("discard", "patterns", "drop_shapes", "unwind"):
                data += (FIXTURES / "TypedGlue.lean.in").read_text()
            path = out / f"{template}.lean"
            data += (FIXTURES / f"{template}.lean.in").read_text()
            if stem in native:
                data += (FIXTURES / "CompareExtended.lean.in").read_text()
            path.write_text(data)
            result = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, text=True, stdout=subprocess.PIPE)
            if result.returncode:
                raise SystemExit(result.stdout)
            if stem in native:
                actual = json.loads(result.stdout)
                compared += len(actual)
                if actual != native[stem]:
                    raise SystemExit(f"{stem} Rust {native[stem]}\nLean {actual}")
                del native[stem]
            elif result.stdout:
                print(result.stdout)
            print(f"Typed lowering passed {stem}.rs", flush=True)
        if native:
            raise ValueError(f"uncompared native observations: {list(native)}")
        print(f"{compared} additional observations agree with overflow-checks=yes")
    for overflow in ("yes", "no"):
        check(overflow, convert)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--typed", action="store_true", help=argparse.SUPPRESS)
    parser.parse_args()
    check_coverage()
    check_borrows()
    check_execution()
