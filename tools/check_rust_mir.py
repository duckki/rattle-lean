# Local: Repository checks for the Rust MIR translation.
"""Compare Rust and Lean execution for a fresh rustc MIR capture."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from rust_mir import link_text, source, translate

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/rust"
TOOLCHAIN = (FIXTURES / "rust-toolchain").read_text().strip()
RUSTC = ("rustup", "run", TOOLCHAIN, "rustc")
PATTERN_GENERICS = ["fill", "select", "discard", "discard_pair"]
UNWIND_GENERICS = ["cleanup", "checked", "drop_two", "conditional"]


def run(*command):
    return subprocess.check_output(command, cwd=ROOT, text=True)


def check_coverage():
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        # Hand-authored runtime syntax exercises forms erased from
        # optimized text, independently of the native observation count.
        extra = source("""fn use_slot(_1: bool) -> bool {
    let mut _0: bool;
    let mut _2: bool;
    bb0: {
        StorageLive(_2);
        PlaceMention(_2);
        _2 = copy _1;
        _0 = copy _2;
        StorageDead(_2);
        return;
    }
}
fn relay(_1: bool) -> bool {
    let mut _0: bool;
    bb0: {
        tailcall use_slot(move _1);
    }
}
""", {})
        probe = out / "Scopes.lean"
        probe.write_text(extra + """
#guard (do
  let mir ← (Rust.translate RustMir.source).toOption
  (mir.interpret "relay" 2000 [.bool true]).toOption) == some (.returned (.bool true),[])
""")
        subprocess.run(["lake", "env", "lean", probe], cwd=ROOT, check=True)
        for name, expected, claim in [
            ("discard", "discard", """
example : (Tests.Rust.Translation.result RustMir.input_0).isSome = true := generic_drop
"""),
            ("discard_pair", "discardPair", """
example : (Tests.Rust.Translation.result RustMir.input_0).isSome = true := pair_drop
example : ∃ f, Tests.Rust.Translation.result RustMir.input_0 = some f ∧
    Rust.BorrowSafe (dropSource RustMir.input_0) f := discard_pair_safe
"""),
        ]:
            mir = out / f"{name}.mir"
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
                FIXTURES / f"{name}.rs", "-o", mir)
            data = source(mir.read_text(), {name: {"types": ["T"]}})
            lean = out / "Discard.lean"
            lean.write_text("import Checks.RustCoverage\n" + data
                            + f"open Tests.Rust.Coverage\nexample : RustMir.source = #[{expected}] := rfl\n"
                            + claim)
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        for panic, variant, claim in [
            ("abort", "false", """
example : Rust.Correctness.CrateCoverage RustMir.source drops := abort_covered
"""),
            ("unwind", "true", """
example : Rust.Correctness.CrateCoverage RustMir.source drops := unwind_covered
"""),
        ]:
            mir = out / f"drop_two_{panic}.mir"
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", "-C",
                f"panic={panic}", FIXTURES / "drop_two.rs", "-o", mir)
            data = source(mir.read_text(), {"drop_two": {"types": ["T"]}})
            lean = out / "Drops.lean"
            lean.write_text("import Checks.RustUniversal\n" + data
                            + "open Tests.Rust.Universal\n"
                            + f"example : RustMir.source = #[dropTwo {variant}] := rfl\n"
                            + claim)
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked generic drops, aggregate glue and both panic strategies against fresh MIR")

        mir = out / "promoted.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "promoted.rs", "-o", mir)
        lean = out / "Promoted.lean"
        lean.write_text("import Checks.RustUniversal\n" + source(mir.read_text(), {}) + """
open Tests.Rust.Universal
example : RustMir.source = promoted := rfl
example : (Rust.translate RustMir.source).isOk = true := promoted_translates
example : Rust.Correctness.CrateCoverage RustMir.source staticFacts := promoted_covered
example : ¬ Rust.Correctness.CrateCoverage RustMir.source drops := missing_summary
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        for n in (0, 255):
            rust = out / "byte.rs"
            rust.write_text(f"pub fn static_ref() -> &'static u8 {{ &{n} }}\n")
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", rust, "-o", mir)
            lean.write_text("import Checks.RustUniversal\n" + source(mir.read_text(), {})
                            + f"example : RustMir.source = Tests.Rust.Universal.byteCrate {n} := rfl\n")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked static-reference coverage, byte promotions and missing call evidence against fresh MIR")

        mir = out / "memory.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", FIXTURES / "memory.rs", "-o", mir)
        lean = out / "Pointers.lean"
        lean.write_text("import Rust.Proofs.Dataflow\n" + source(mir.read_text(), {}) + """
open Rust.Translation
-- choice takes the address of a function, copies it and then moves the
-- callee before reading the argument and writing the successful result.
example : sourceEvents RustMir.input_9 {} 1 = some ([(3,⟨[],.write⟩)],[3]) := by decide +kernel
example : sourceEvents RustMir.input_9 {} 3 = some
    ([(3,⟨[],.copy⟩),(4,⟨[],.write⟩),(4,⟨[],.move⟩),(1,⟨[],.copy⟩),(2,⟨[],.write⟩)],[4]) :=
  by decide +kernel
example : routesAt RustMir.input_9 {} 3 = some [] := by decide +kernel
-- Taking a raw address of a shared referent transports its pointer.
example : sourceEvents RustMir.input_0 {} 0 = some
    ([(0,⟨[],.copy⟩),(1,⟨[],.write⟩),(1,⟨[],.move⟩)],[]) := by decide +kernel
-- Each access through an owned pointer, including cleanup, is projected.
example : (List.range RustMir.input_5.body.basicBlocks.size).all (fun b =>
    (sourceEvents RustMir.input_5 {} b).isSome && (routesAt RustMir.input_5 {} b).isSome) :=
  by decide +kernel
-- Float casts and subslice borrows preserve ordered operand reads.
example : [RustMir.input_13,RustMir.input_14,RustMir.input_15,RustMir.input_16].all
    (fun f => (List.range f.body.basicBlocks.size).all fun b =>
      (sourceEvents f {} b).isSome && (routesAt f {} b).isSome) := by decide +kernel
-- The UTF-8 literal is a shared static, independent of input lifetimes.
open Rust.Borrow.Flow in
example : ∃ f, linkedFunction #[RustMir.input_19] 0 = some f ∧
    Analyzed (borrowSource #[RustMir.input_19] 0 (fun _ _ => ⟨False,False⟩) (fun _ => False)) f := by
  let f := {(linkedFunction #[RustMir.input_19] 0).get (by decide +kernel) with parameters := []}
  exact ⟨f,by decide +kernel,analyzed_iff.mpr
    (static_return _ _ rfl (by decide +kernel) rfl rfl (by decide +kernel) rfl)⟩
-- Bulk operations need separate raw memory evidence. The safe
-- exchange has two mutable loans, each moved at the first call.
example : sourceEvents RustMir.input_22 {} 2 = none := by decide +kernel
example : routesAt RustMir.input_23 {moved := fun _ n => n == 7 || n == 8} 0 =
    some [(7, ⟨[⟨(5,[]),true⟩,⟨(6,[]),true⟩],(4,[]),[],[],[],[]⟩)] := by decide +kernel
-- Try::branch transfers Some's shared reference into Continue. An early
-- return through FromResidual leaves the success payload inactive.
open Rust.Borrow.Places in
example : routesAt RustMir.input_24 {} 0 = some
    [(0,⟨[⟨(0,[]),false⟩],(2,[]),[((0,.right :: field 0),(2,field 0))],[],[],[]⟩)] :=
  by decide +kernel
open Rust.Borrow.Places in
example : routesAt RustMir.input_24 {} 4 = some
    [(0,⟨[],(1,[]),[],[],[(1,.right :: field 0)],[]⟩)] := by decide +kernel
example : (List.range RustMir.input_24.body.basicBlocks.size).all (fun b =>
    (sourceEvents RustMir.input_24 {} b).isSome && (routesAt RustMir.input_24 {} b).isSome) :=
  by decide +kernel
-- An unsafe raw dereference cannot use this value-only rule.
example : (sourceEvents RustMir.input_1 {} 1).isNone = true := by decide +kernel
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
            mir = out / f"{stem}.mir"
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
                FIXTURES / f"{stem}.rs", "-o", mir)
            sidecar = FIXTURES / f"{stem}.json"
            metadata = json.loads(sidecar.read_text()) if sidecar.exists() else {}
            lean = out / f"{stem}_borrow.lean"
            lean.write_text("import Rust.Proofs.Values\n" + source(mir.read_text(), metadata)
                            + "".join((FIXTURES / f"{name}.lean.in").read_text() for name in proofs))
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
            print(f"Checked {', '.join(proofs)} against fresh {stem}.rs MIR")

        mir = out / "unwind.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "unwind.rs", "-o", mir)
        data = source(mir.read_text(), {n: {"types": ["T"]} for n in UNWIND_GENERICS})
        lean = out / "Cleanup.lean"
        lean.write_text("import Rust.Translation.Borrow\n" + data + """
open Rust.Translation
-- The original call block forks after the statements. Each arm reads
-- the argument, and only the normal arm initializes the result slot.
example : sourceEvents RustMir.input_2 {} 0 = some ([],[5,6]) := by decide +kernel
example : sourceEvents RustMir.input_2 {} 5 =
    some ([(1,⟨[],.copy⟩),(2,⟨[],.write⟩)],[1]) := by decide +kernel
example : sourceEvents RustMir.input_2 {} 6 =
    some ([(1,⟨[],.copy⟩)],[3]) := by decide +kernel
def lastUse : BorrowInfo := {moved := fun bb i => bb == 0 && i == 0}
example : sourceEvents RustMir.input_2 lastUse 6 =
    some ([(1,⟨[],.move⟩)],[3]) := by decide +kernel
example : sourceEvents RustMir.input_2 {} 4 = some ([],[]) := by decide +kernel
def flow := borrowSource RustMir.source 2 (fun _ _ => ⟨True,True⟩) (fun _ => True)
example : flow.returnsAt 2 = true := rfl
example : flow.returnsAt 4 = false := rfl
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked call arguments, result writes and abrupt exits on cleanup edges")

        mir = out / "patterns.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "patterns.rs", "-o", mir)
        data = source(mir.read_text(), {n: {"types": ["T"]} for n in PATTERN_GENERICS})
        lean = out / "Patterns.lean"
        lean.write_text("import Checks.RustComponents\n" + data + """
open Tests.Rust.Components
example : RustMir.input_6 = again := rfl
example : RustMir.input_7 = first := rfl
example : Verified RustMir.input_6 := again_safe
example : Verified RustMir.input_7 := first_safe
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked reference repetition and constant selection against fresh MIR")

        for name, module, claims in [
            ("ref_store", "StoreLoop", """
example : Rust.Correctness.CrateCoverage RustMir.source (facts (some 0)) := covered
example : ¬ Rust.Correctness.CrateCoverage RustMir.source (facts none) := missing_region
example : ¬ Rust.Correctness.CrateCoverage RustMir.source (facts (some 1)) := too_short
"""),
            ("ref_index", "Index", """
example : Rust.Correctness.CrateCoverage RustMir.source facts := covered
example : Rust.Correctness.CrateCoverage RustMir.source (distinctFacts True) := different_origins
example : ¬ Rust.Correctness.CrateCoverage RustMir.source (distinctFacts False) := short_alternative
"""),
        ]:
            flags = [*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", FIXTURES / f"{name}.rs"]
            mir = out / f"{name}.mir"
            run(*flags, "-o", mir)
            lean = out / f"{module}.lean"
            lean.write_text(f"import Checks.Rust{module}\n" + source(mir.read_text(), {})
                            + f"open Tests.Rust.{module}\nexample : RustMir.source = #[mir] := rfl\n"
                            + claims)
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
            if name == "ref_store":
                check_diagnostic(flags, "short", "E0621", out)
        print("Checked reference stores across a loop, dynamic indexing and rustc diagnostic E0621")


def check_diagnostic(flags, cfg, expected, out):
    result = subprocess.run([*flags, "--cfg", cfg, "--error-format=json", "-o", out / f"{cfg}.mir"],
                            cwd=ROOT, text=True, capture_output=True)
    codes = {(json.loads(line).get("code") or {}).get("code") for line in result.stderr.splitlines()}
    if result.returncode == 0 or expected not in codes:
        raise SystemExit(f"Expected {expected} for {cfg}\n{result.stderr}")


def check_borrows():
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        flags = [*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", FIXTURES / "borrow.rs"]
        run(*flags, "-o", out / "borrow.mir")
        generics = {name: {"types": ["T"]} for name in ("pair", "swap_fields", "choose")}
        data = source((out / "borrow.mir").read_text(), generics)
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
        run(*flags, "-o", out / "reservation.mir")
        data = source((out / "reservation.mir").read_text(), generics)
        lean.write_text("import Checks.RustRoutes\n" + data + """
open Tests.Rust.Routes.Replace
example : RustMir.input_4 = mir := rfl
example : Rust.Correctness.CrateCoverage #[RustMir.input_4] (facts true) := covered
example : ¬ Rust.Correctness.CrateCoverage #[RustMir.input_4] (facts false) := literal_copy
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


def check(overflow, convert=translate):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        flags = [*RUSTC, "--edition=2021", "-C", f"overflow-checks={overflow}"]
        run(*flags, FIXTURES / "Compare.rs", "-o", out / "compare")
        expected = json.loads(run(out / "compare"))
        run(*flags, "--crate-type=lib", "--emit=mir", FIXTURES / "core.rs", "-o", out / "core.mir")
        mir = (out / "core.mir").read_text()
        metadata = json.loads((FIXTURES / "core.json").read_text())
        for bad, config in [
            (mir, {}),
            (mir.replace("return;", "invalid;", 1), metadata),
            (mir.replace("unwind continue", "unwind: bb0", 1), metadata),
            (mir.replace("::Some(", "::Unknown(", 1), metadata),
            (mir.replace("goto -> bb1", "goto -> bb9999", 1), metadata),
        ]:
            try:
                convert(bad, config)
            except ValueError:
                continue
            raise ValueError("unsupported MIR was accepted")
        # Check the source correspondence as well as the executable output.
        identity = out / "Identity.lean"
        identity.write_text("import Checks.Resources\n" + source(mir, metadata) + """
example : Tests.Resources.VerifiedIdentity RustMir.input_0 Tests.Rust.identity :=
  Tests.Resources.identity_safe

open Rust.Translation in
example : sourceEvents RustMir.input_7 {} 1 =
    some ([(1,⟨[],.copy⟩),(0,⟨[.left],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[]) :=
  by decide +kernel

open Rust.Translation in
example : sourceEvents RustMir.input_8 {} 1 =
    some ([(1,⟨[],.copy⟩),(0,⟨[.behind,.left],.copy⟩),(2,⟨[],.write⟩),(2,⟨[],.move⟩)],[]) :=
  by decide +kernel

open Rust.Translation in
example : routesAt RustMir.input_8 {} 0 =
    some [(0,⟨[⟨(0,[]),false⟩],(3,[]),[],[],[],[]⟩)] := by decide +kernel
""")
        subprocess.run(["lake", "env", "lean", identity], cwd=ROOT, check=True)
        lean = out / "Compare.lean"
        dump = convert(mir, metadata)
        lean.write_text(dump.replace("module\n", "module\npublic import Checks.Rust\n", 1)
                        + (FIXTURES / "Compare.lean.in").read_text())
        result = subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, text=True, stdout=subprocess.PIPE)
        if result.returncode:
            raise SystemExit(result.stdout)
        actual = json.loads(result.stdout)
        if actual != expected:
            raise SystemExit(f"Rust {expected}\nLean {actual}")
        version = run(*RUSTC, "--version").strip()
        print(f"{len(actual)} observations agree with overflow-checks={overflow} ({version})")


def check_rejections(stem, text, metadata):
    if stem == "records":
        reversed_fields = json.loads(json.dumps(metadata))
        reversed_fields["adts"]["Duo"]["fields"] = {"right": "T", "left": "T"}
        cases = [(text, {"pair": metadata["pair"]}), (text, reversed_fields),
                 (text.replace("// MIR FOR CTFE", "", 1), metadata)]
    elif stem == "owned":
        no_drop = json.loads(json.dumps(metadata))
        del no_drop["adts"]["Guard"]["drop"]
        cycle = json.loads(json.dumps(metadata))
        cycle["adts"]["Chain"]["variants"]["Link"][1] = "Chain"
        cases = [(text, no_drop), (text, cycle)]
    elif stem == "dispatch":
        missing = json.loads(json.dumps(metadata))
        missing["traits"]["Price"]["impls"].pop()
        no_forward = json.loads(json.dumps(metadata))
        del no_forward["forward"]["bounds"]
        no_drop = json.loads(json.dumps(metadata))
        del no_drop["Drop::Watch"]
        no_bound = json.loads(json.dumps(metadata))
        del no_bound["traits"]["Price"]["impls"][-1]["bounds"]
        no_method_args = json.loads(json.dumps(metadata))
        del no_method_args["Inherent::Wrapper::with_fee"]["types"]
        cases = [(text, missing), (text, no_forward), (text, no_drop), (text, no_bound),
                 (text, no_method_args),
                 (text.replace("change(_1: &mut Double", "change(_1: &Double"), metadata)]
    elif stem == "memory":
        cases = [(text.replace("const 259_u16", "const 259_u32"), metadata),
                 (text.replace("const 131_u8; 4", "const 131_u8; 3"), metadata),
                 (text.replace("(*_1)[1:-1]", "(*_1)[1..2]"), metadata)]
    elif stem == "suspend":
        cases = [(text.replace("Suspend0 (3): [_s0]", "Suspend0 (3): [_s0, _s0]"), metadata)]
    elif stem == "client":
        cases = [(text + text, metadata)]
        for binding in ["absent", "replace_value::<u8>"]:
            bad = json.loads(json.dumps(metadata))
            bad["imports"]["std::mem::swap::<u8>"] = binding
            cases.append((text, bad))
    elif stem == "async":
        cases = [(text.replace("Panicked (2): [],", "Suspend0 (3): [_0],"), metadata)]
    else:
        return
    for bad, config in cases:
        try:
            source(bad, config)
        except ValueError:
            continue
        raise ValueError(f"accepted invalid MIR or metadata in {stem}")


def check_execution(convert=translate):
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        run(*RUSTC, "--edition=2021", "-C", "overflow-checks=yes",
            FIXTURES / "CompareExtended.rs", "-o", out / "extended")
        native = json.loads(run(out / "extended"))
        extended = {"memory", "client", "dispatch", "tree", "owned", "suspend"}
        if set(native) != extended:
            raise ValueError("unexpected native observation groups")
        compared = 0
        for stem, generics, template in [
            ("discard", ["discard"], "TypedDrop"),
            ("promoted", [], "TypedPromoted"),
            ("memory", [], "TypedMemory"),
            ("records", [], "TypedRecords"),
            ("async", [], "TypedAsync"),
            ("client", [], "TypedClient"),
            ("dispatch", [], "TypedDispatch"),
            ("tree", [], "TypedTree"),
            ("owned", [], "TypedOwned"),
            ("suspend", [], "TypedSuspend"),
            ("patterns", PATTERN_GENERICS, "TypedPatterns"),
            ("unwind", UNWIND_GENERICS, "TypedUnwind"),
            ("drop_shapes", ["discard_pair", "discard_array", "discard_option", "discard_result",
                             "relay_pair", "relay_again"],
             "TypedShapes"),
            ("borrow", ["pair", "swap_fields", "choose"], "TypedBorrow"),
        ]:
            mir = out / f"{stem}.mir"
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
                FIXTURES / f"{stem}.rs", "-o", mir)
            sidecar = FIXTURES / f"{stem}.json"
            metadata = (json.loads(sidecar.read_text()) if sidecar.exists()
                        else {name: {"types": ["T"]} for name in generics})
            libraries = []
            if stem == "client":
                library = out / "library.mir"
                run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
                    FIXTURES / "library.rs", "-o", library)
                libraries.append(library)
            text = link_text(mir, libraries)
            check_rejections(stem, text, metadata)
            data = convert(text, metadata)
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
