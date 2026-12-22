# Local: Repository checks for the Rust MIR translation.
"""Compare Rust and Lean execution for a fresh rustc MIR capture."""
import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from rust_mir import declarations, link_text, source, translate

ROOT = Path(__file__).resolve().parents[1]
FIXTURES = ROOT / "tests/rust"
TOOLCHAIN = (FIXTURES / "rust-toolchain").read_text().strip()
RUSTC = ("rustup", "run", TOOLCHAIN, "rustc")
UNWIND_GENERICS = ["cleanup", "checked", "drop_two", "conditional", "indirect",
                   "via_closure", "consume", "via_generic"]


def run(*command):
    return subprocess.check_output(command, cwd=ROOT, text=True)


def scope_fixture():
    return (FIXTURES / "scopes.mir").read_text(), json.loads((FIXTURES / "scopes.json").read_text())


def check_coverage():
    with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as tmp:
        out = Path(tmp)
        # Runtime syntax cases are separate from the native observation count.
        extra, scope_types = scope_fixture()
        for bad in (extra.replace("const false", "const 0_u8"),
                    extra.replace("const 37_u32", "const 37_u16"),
                    extra.replace("const 513_u16; 3", "const 513_u16; 2"),
                    extra.replace("const 9_u8, const 17_u8", "const 9_u8, const 17_u16"),
                    extra.replace("Choice::Pair(const 37_u8", "Choice::Pair(const 37_u16"),
                    extra.replace("&/*tls*/ FLAG", "&/*tls*/ UNKNOWN"),
                    extra.replace("unwrap_binder!(_2; &u8)", "unwrap_binder!(_2; &u16)")):
            try:
                source(bad, scope_types)
            except ValueError:
                continue
            raise AssertionError("accepted mismatched initializer, thread-local or binder")
        for flags in (None, {}, {"UbChecks": True, "ContractChecks": 0, "OverflowChecks": False}):
            config = dict(scope_types)
            if flags is None:
                del config["runtime_checks"]
            else:
                config["runtime_checks"] = flags
            try:
                source(extra, config)
            except ValueError:
                continue
            raise AssertionError("accepted missing or malformed runtime check flags")
        for name, slot in (("take_last", 0), ("take_last", 1), ("relay", 1)):
            try:
                source(extra, scope_types | {name: {"spread_argument": slot}})
            except ValueError:
                continue
            raise AssertionError("accepted malformed spread argument")
        spec = scope_types["asm_add_one"]["assembly"]["bb0"]
        for text, model in [
            (extra, {}),
            (extra.replace("{1}, #1", "{1}, #2"), spec),
            (extra.replace("label: bb2", "label: bb1"), spec),
            (extra.replace("PURE | NOMEM", "NOMEM"), spec),
            (extra.replace("const 7_i32;", "const 8_i32;"), spec),
            (extra.replace("static ITEM: u8", "static REPLACED: u8"), spec),
            (extra, spec | {"body": "model_pair"}),
            (extra, spec | {"body": "missing"}),
        ]:
            binding = {"assembly": {"bb0": model}} if model else {}
            try:
                source(text, scope_types | {"asm_add_one": binding})
            except ValueError as error:
                if "assembly" not in str(error) and "asm_add_one" not in str(error) and "library body" not in str(error):
                    raise
                continue
            raise AssertionError("accepted a missing, stale or incompatible assembly model")
        extra = source(extra, scope_types)
        probe = out / "Scopes.lean"
        probe.write_text("import Checks.RustStorage\nimport Checks.RustRoutes\n"
                         + extra + (FIXTURES / "Scopes.lean.in").read_text())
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
example : Rust.Coverage.LinkedCrateCoverage RustMir.source drops := abort_covered
"""),
            ("unwind", "true", """
example : Rust.Coverage.LinkedCrateCoverage RustMir.source drops := unwind_covered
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

        tree = {"Tree": {"variants": {"Leaf": ["&mut u8"], "Node": ["Box<Tree>", "Box<Tree>"]}}}
        chain = {"Chain": {"variants": {"Nil": [], "Cons": ["Box<Chain>", "&mut u8"]}}}
        for stem, adts, flags, namespace in [
            ("exclusive_tree", tree, [], ".Original"),
            ("exclusive_tree", tree, ["--cfg", "with_pack"], ""),
            ("exclusive_chain", chain, [], ".Chain"),
        ]:
            mir = out / f"{stem}.mir"
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", *flags,
                FIXTURES / f"{stem}.rs", "-o", mir)
            lean = out / "Exclusive.lean"
            body = source(mir.read_text(), {"adts": adts})
            lean.write_text("import Checks.RustExclusiveTree\n" + body + f"""
open Tests.Rust.ExclusiveTree{namespace}
example : RustMir.source = crate := rfl
example : Rust.Coverage.SourceChecked RustMir.source facts := source_checked
example : Rust.Coverage.LinkedCrateCoverage RustMir.source facts := covered
example (env) : Rust.Coverage.OpenCrateCoverage RustMir.source env facts := open_covered env
""")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked recursive exclusive references in trees, new boxes and linked lists")

        mir = out / "recursive.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "recursive.rs", "-o", mir)
        adts = {
            "A": {"variants": {"End": ["&mut u8"], "Step": ["Box<B>"]}},
            "B": {"variants": {"End": ["&mut u8"], "Step": ["Box<A>"]}},
            "PairList": {"variants": {"Nil": [], "Cons": ["Box<PairList>", "&mut u8", "&mut u8"]}},
        }
        lean = out / "Recursive.lean"
        lean.write_text("import Rust.Proofs.Coverage.Owned\nimport Rust.Proofs.BorrowSafety.Families\n"
                        + source(mir.read_text(), {"adts": adts})
                        + (FIXTURES / "Recursive.lean.in").read_text())
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked mutual recursion and independent regions against fresh MIR")

        mir = out / "flags.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "flags.rs", "-o", mir)
        lean = out / "Flags.lean"
        lean.write_text("import Checks.RustFlags\n" + source(mir.read_text(), {}) + """
open Tests.Rust.Flags
example : RustMir.source = #[maybe] := rfl
example : Rust.Coverage.SourceChecked RustMir.source facts := source_checked
example (env) : Rust.Coverage.OpenCrateCoverage RustMir.source env facts := open_covered env
example : Rust.Coverage.LinkedCrateCoverage RustMir.source facts := covered
example : ¬ Rust.Coverage.LinkedCrateCoverage RustMir.source coarse := untracked
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked conditional ownership with and without tracking compiler drop flags")

        mir = out / "fresh.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "fresh.rs", "-o", mir)
        lean = out / "Fresh.lean"
        lean.write_text("import Checks.RustFresh\n" + source(mir.read_text(), {}) + """
open Tests.Rust.Fresh
example : RustMir.source = crate := rfl
example : Rust.Coverage.LinkedCrateCoverage RustMir.source facts := covered
""")
        subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked fresh exclusive results from Box::leak against fresh MIR")

        mir = out / "promoted.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "promoted.rs", "-o", mir)
        lean = out / "Promoted.lean"
        lean.write_text("import Checks.RustUniversal\n" + source(mir.read_text(), {}) + """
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
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", rust, "-o", mir)
            lean.write_text("import Checks.RustUniversal\n" + source(mir.read_text(), {})
                            + f"example : RustMir.source = Tests.Rust.Universal.byteCrate {n} := rfl\n")
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
        print("Checked static-reference coverage, byte promotions and missing call evidence against fresh MIR")

        mir = out / "memory.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir", FIXTURES / "memory.rs", "-o", mir)
        lean = out / "Pointers.lean"
        lean.write_text("import Rust.Proofs.Coverage.LinkedCrate\n" + source(mir.read_text(), {}) + """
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
            text = link_text(mir, [FIXTURES / "suspend.mir"] if stem == "suspend" else [])
            lean.write_text("import Rust.Proofs.BorrowSafety.Origins\n"
                            "import Rust.Proofs.BorrowSafety.Routes\n"
                            "import Rust.Proofs.Coverage.Values\n" + source(text, metadata)
                            + "".join((FIXTURES / f"{name}.lean.in").read_text() for name in proofs))
            subprocess.run(["lake", "env", "lean", lean], cwd=ROOT, check=True)
            print(f"Checked {', '.join(proofs)} against fresh {stem}.rs MIR")

        mir = out / "unwind.mir"
        run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
            FIXTURES / "unwind.rs", "-o", mir)
        data = source(mir.read_text(), {n: {"types": ["T"]} for n in UNWIND_GENERICS})
        lean = out / "Cleanup.lean"
        lean.write_text("import Rust.Translation.Projection.Borrow\n" + data + """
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
        data = source(mir.read_text(), json.loads((FIXTURES / "patterns.json").read_text()))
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
example : Rust.Coverage.LinkedCrateCoverage #[RustMir.input_4] (facts true) := covered
example : ¬ Rust.Coverage.LinkedCrateCoverage #[RustMir.input_4] (facts false) := literal_copy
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
                 (text.replace("const 42_i8", "const -5_i8"), metadata),
                 (text.replace("x: const 7_u8, y: const 12_u8", "x: const 7_u8, y: const 12_u16"), metadata),
                 (text.replace("alloc1: &Point", "alloc1: &u16"), metadata),
                 (text.replace("Some(move _3)", "Some(move _1)"), metadata),
                 (text.replace("const 42_i8", "const 128_i8"), metadata),
                 (text.replace("const 513_u16", "const 513_u32"), metadata),
                 (text.replace("// MIR FOR CTFE", "", 1), metadata)]
    elif stem == "owned":
        no_drop = json.loads(json.dumps(metadata))
        del no_drop["adts"]["Guard"]["drop"]
        cycle = json.loads(json.dumps(metadata))
        cycle["adts"]["Chain"]["variants"]["Link"][1] = "Chain"
        cases = [(text, no_drop), (text, cycle)]
    elif stem == "iterators":
        missing = json.loads(json.dumps(metadata))
        del missing["traits"]["Iterator"]["impls"][0]["associated"]["Item"]
        wrong = json.loads(json.dumps(metadata))
        wrong["traits"]["Split"]["impls"][0]["associated"]["Right"] = "B"
        unknown = json.loads(json.dumps(metadata))
        unknown["traits"]["Iterator"]["associated"].append("Item")
        bad_item = json.loads(json.dumps(metadata))
        bad_item["traits"]["IntoIterator"]["impls"][0]["associated"]["Item"] = "u16"
        missing_bound = json.loads(json.dumps(metadata))
        del missing_bound["traits"]["IntoIterator"]["associated_bounds"]
        wrong_dyn = json.loads(json.dumps(metadata))
        wrong_dyn["erase"]["bindings"]["I"]["Iterator"]["Item"] = "u16"
        bad_adapter = json.loads(json.dumps(metadata))
        bad_adapter["traits"]["IntoIterator"]["associated"].reverse()
        cases = [(text, missing), (text, wrong), (text, unknown), (text, bad_adapter),
                 (text, bad_item), (text, missing_bound), (text, wrong_dyn),
                 (text.replace("Iterator<Item = u8>", "Iterator<Item = u16>"), metadata),
                 (text.replace("filter_map::<u8,", "filter_map::<u16,"), metadata),
                 (text.replace("}, _2: &u8) -> Option<u8> {", "}, _2: u8) -> Option<u8> {"), metadata),
                 (text.replace("zip::<[u8; 3]>", "zip::<[u8; 2]>"), metadata),
                 (text.replace("flat_map::<[u8; 2],", "flat_map::<[u16; 2],"), metadata),
                 (text.replace("chain::<[u8; 2]>", "chain::<[u16; 2]>"), metadata),
                 (text.replace("::Value<'_>", "::Value<u8>"), metadata),
                 (text.replace("<P as Split>::Right", "<P as Split>::Other"), metadata)]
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
        no_dynamic_bound = json.loads(json.dumps(metadata))
        del no_dynamic_bound["dyn_forward"]["bounds"]
        no_owned_bound = json.loads(json.dumps(metadata))
        del no_owned_bound["own"]["bounds"]
        no_owned_impl = json.loads(json.dumps(metadata))
        no_owned_impl["traits"]["Price"]["impls"].remove("Track")
        no_generic = json.loads(json.dumps(metadata))
        del no_generic["traits"]["Quote"]["generics"]["keep"]
        no_generic_bound = json.loads(json.dumps(metadata))
        del no_generic_bound["traits"]["Quote"]["generics"]["quote"]["bounds"]
        ambiguous = json.loads(json.dumps(metadata))
        ambiguous["traits"]["Code"]["impls"][1] = "Wrapper<Sale>"
        unconstrained = json.loads(json.dumps(metadata))
        unconstrained["traits"]["Code"]["impls"][2]["types"].append("Unused")
        recursive = json.loads(json.dumps(metadata))
        recursive["traits"]["Summary"]["impls"][0]["bounds"]["A"].append("Summary")
        cases = [(text, ambiguous), (text, unconstrained), (text, recursive),
                 (text, no_generic), (text, no_generic_bound),
                 (text.replace("::quote::<U, N>", "::quote::<U>"), metadata),
                 (text.replace("::quote::<Double, 4>", "::quote::<Double, u8>"), metadata),
                 (text, no_dynamic_bound), (text, no_owned_bound), (text, no_owned_impl),
                 (text.replace("<dyn Price as Price>::change", "<dyn Price as Charge>::change"), metadata),
                 (text.replace("::redeem(copy _3)", "::redeem(copy _4)"), metadata),
                 (text, missing), (text, no_forward), (text, no_drop), (text, no_bound),
                 (text, no_method_args),
                 (text.replace("change(_1: &mut Double", "change(_1: &Double"), metadata)]
    elif stem == "patterns":
        missing = json.loads(json.dumps(metadata))
        missing["splat"]["types"] = ["T"]
        cases = [(text, missing),
                 (text.replace("splat::<u8, N>", "splat::<u8, M>"), metadata),
                 (text.replace("width::<N>", "width::<18446744073709551616>"), metadata)]
    elif stem == "memory":
        cases = [(text.replace("const 259_u16", "const 259_u32"), metadata),
                 (text.replace("[move _2, move _3, move _4];", "[move _2, move _3, move _2];"), metadata),
                 (text.replace("static: OFFSET", "static: MISSING"), metadata),
                 (text.replace("static mut CELL:", "static CELL:"), metadata),
                 (text.replace("const 19_u8", "const 19_u16"), metadata),
                 (text.replace("const 131_u8; 4", "const 131_u8; 3"), metadata),
                 (text.replace("(*_1)[1:-1]", "(*_1)[1..2]"), metadata)]
    elif stem == "suspend":
        cases = [
            (text.removesuffix((FIXTURES / "suspend.mir").read_text()), metadata),
            (text.replace("fn captured::{closure#0}(_1: &mut", "fn changed::{closure#0}(_1: &mut"), metadata),
            (text.replace("Suspend0 (3): [_s0]", "Suspend0 (3): [_s0, _s0]"), metadata),
            (text.replace("_s1, _s3]", "_s1, _s4]"), metadata),
            (text, metadata | {"carry": {"cancel_order": [[2, 1, 0], [2, 1, 0]]}}),
            (text, metadata | {"carry": {"cancel_order": [[2, 1, 1], [3, 1, 0]]}}),
        ]
    elif stem == "views":
        cases = [(text.replace("get_mut::<usize>", "get_mut::<u8>"), metadata),
                 (text.replace("Option::<u8>::take", "Option::<u16>::take"), metadata),
                 (text.replace("as IndexMut<std::ops::Range", "as Index<std::ops::Range"), metadata)]
    elif stem == "collections":
        collision = json.loads(json.dumps(metadata))
        collision["adts"]["RattleVecAllocation"] = {"fields": {}}
        cases = [(text, collision),
                 (text.replace("From<[u8; 0]>>::from(const [])", "From<[u8; 1]>>::from(const [])"), metadata),
                 (text.replace("Vec::<u8>::push", "Vec::<u16>::push", 1), metadata),
                 (text.replace("Vec::<u8>::push", "Vec::<u8>::unsupported", 1), metadata)]
    elif stem == "vector":
        incomplete = json.loads(json.dumps(metadata))
        del incomplete["adts"]["alloc::raw_vec::RawVecInner"]
        cases = [(text, incomplete), (text.replace("(inlined ", "(unsupported "), metadata)]
    elif stem == "client":
        cases = [(text + text, metadata)]
        for key, body in [
            ("Option::<$Other>::unwrap_or", "unwrap_value::<$Other>"),
            ("Option::<$T>::unwrap", "require_value::<$U>"),
            ("Result::<$T, $E>::ok", "result_ok::<$E, $T>"),
            ("service::choose::<$T>", "unwrap_value::<$T>"),
        ]:
            bad = json.loads(json.dumps(metadata))
            bad["imports"][key] = body
            cases.append((text, bad))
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
        extended = {"views", "strings", "collections", "vector", "memory", "client", "dispatch", "iterators", "tree", "owned", "suspend", "patterns", "records"}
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
            ("vector", [], "TypedVector"),
            ("collections", [], "TypedCollections"),
            ("strings", [], "TypedStrings"),
            ("views", [], "TypedViews"),
            ("dispatch", [], "TypedDispatch"),
            ("iterators", [], "TypedIterators"),
            ("tree", [], "TypedTree"),
            ("owned", [], "TypedOwned"),
            ("suspend", [], "TypedSuspend"),
            ("patterns", [], "TypedPatterns"),
            ("unwind", UNWIND_GENERICS, "TypedUnwind"),
            ("drop_shapes", ["discard_pair", "discard_array", "discard_option", "discard_result",
                             "relay_pair", "relay_again"],
             "TypedShapes"),
            ("borrow", ["pair", "swap_fields", "choose"], "TypedBorrow"),
        ]:
            mir = out / f"{stem}.mir"
            # Inline the standard library's Vec reads into this borrowed client.
            flags = ["-O", "-C", "overflow-checks=yes"] if stem == "vector" else []
            run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
                *flags, FIXTURES / f"{stem}.rs", "-o", mir)
            sidecar = FIXTURES / f"{stem}.json"
            metadata = (json.loads(sidecar.read_text()) if sidecar.exists()
                        else {name: {"types": ["T"]} for name in generics})
            libraries = [FIXTURES / f"{stem}.mir"] if stem in ("vector", "suspend") else []
            if stem == "client":
                library = out / "library.mir"
                run(*RUSTC, "--edition=2021", "--crate-type=lib", "--emit=mir",
                    FIXTURES / "library.rs", "-o", library)
                # The built-in drop body must stay identical to a fresh
                # empty generic function modulo its item name.
                probe = out / "DropValue.lean"
                module = library.read_text()
                symbols = declarations(module)
                library_types = {k: v for k, v in metadata.items() if k in symbols}
                probe.write_text(source(module, library_types) + """
example : {RustMir.source.back?.get (by decide) with name := "core::mem::drop"} =
    Rust.MIR.dropValue := rfl
""")
                run("lake", "env", "lean", probe)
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
