# Local: Deterministic selection and replay of the judgment sample.
"""Probe kernel proofs on a deterministic, risk-selected subset of rustc UI MIR."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import re
import subprocess
from pathlib import Path

from check_rust_mir import ROOT, FIXTURES

SCALARS = set("bool i8 i16 i32 i64 u8 u16 u32 u64 isize usize ()".split())


def candidates(corpus):
    accepted = {r["capture"] for line in (corpus / "cases.jsonl").read_text().splitlines()
                if (r := json.loads(line)).get("compilerAccepted") and r.get("capture")}
    calls = 0
    for capture in sorted(accepted):
        wire = corpus / capture
        for idx, item in enumerate(json.loads(wire.read_text())["bodies"]):
            body = item["body"]
            types = [item["types"][i]["display"].replace("&'{erased} ", "&")
                     for i in body["locals"]]
            if not all(t.lstrip("&").removeprefix("mut ") in SCALARS for t in types):
                continue
            blocks = body["basicBlocks"]
            ops = json.dumps(blocks)
            if '"Deref"' in ops:
                risk = "deref"
            elif '"SwitchInt"' in ops:
                risk = "switch"
            elif '"Move"' in ops and '"Call"' not in ops:
                risk = "move"
            elif types[0].startswith("&"):
                risk = "return-ref"
            elif '"Call"' in ops and calls < 6:
                calls += 1
                risk = "call"
            else:
                continue
            yield wire, idx, item["name"], risk, len(blocks), types[1:1 + body["argumentCount"]]


def concrete(t):
    if t.startswith("&"):
        return ".scalar .non_null"
    if t in ("bool", "()"):
        return ".scalar .bool" if t == "bool" else ".scalar .unit"
    return ".scalar (.int ." + t.replace("size", "64") + ")"


def registers(params):
    refs = [(i, t[1:]) for i, t in enumerate(params) if t.startswith("&")]
    if not refs:
        return ".empty"
    roots = [i for i, _ in refs]
    mutable = [i for i, t in refs if t.startswith("mut ")]
    fields = "".join(f"if i == {i} then [(0,{concrete(t.removeprefix('mut '))})] else "
                     for i, t in refs)
    return (f"{{roots := {roots}, cap := fun i => ({mutable} : List Nat).contains i, "
            f"fields := fun i => {fields}[]}}")


def probe(out, batch, number):
    lines = (FIXTURES / "Judgments.lean.in").read_text().splitlines()
    locations = {}
    docs = {}
    assumptions = {}
    for j, (wire, idx, name, risk, n, params) in enumerate(batch):
        if wire not in docs:
            docs[wire] = f"wire{j}"
            lines.append(f'def wire{j} := rust_open% {json.dumps(str(wire))}')
        item = json.loads(wire.read_text())["bodies"][idx]
        regs = registers(params)
        if n > 1:
            sig = "(linked.1.signature decls.target)"
            args = f"(.registers (withCalls {regs} {sig}))"
            tactic = (f"exact dispatchWithCalls_sound (count := {n}) "
                      f"(calls := signatures {regs} {sig}) (by decide +kernel)")
            if (wire.stem, idx) == ("1965", 3):
                aliases = "(fun id => if id == 1 then some 0 else none)"
                args = f"(.registers (withAliases (withCalls {regs} {sig}) {aliases}))"
                tactic = (f"exact routedCheck_sound (count := {n}) "
                          f"(calls := signatures {regs} {sig}) (by decide +kernel)")
        elif risk == "deref" and any(t.startswith("&&") for t in params) and n == 1:
            root = next(i for i, t in enumerate(params) if t.startswith("&&"))
            result_ty = item["types"][item["body"]["locals"][0]]["display"]
            if result_ty.startswith("&"):
                args, tactic = f"(.cell {root} 0)", "exact cell_sound (by decide +kernel)"
            else:
                args, tactic = f"(.indirect {root})", "exact indirect_sound (by decide +kernel)"
        elif regs == ".empty":
            args, tactic = ".values", "rust_typed []"
        else:
            args, tactic = f"(.registers {regs})", "first | rust_registers | rust_straight"
        lines.append(f"namespace Probe{j}")
        # Optimized MIR omits binding mutability. The source declares
        # "let mut v" in for-loop-while/label_break_value.rs (local 3).
        mutable = [3] if (wire.stem, idx, name) == ("1892", 0, "label_break") else []
        # while-flow-graph.rs uses two compiler temporaries for the
        # comparisons. Explicitly permit their reuse across iterations.
        if (wire.stem, idx, name) == ("1912", 0, "main"):
            mutable = [2, 3]
        cells = [i for i, t in enumerate(params) if t.startswith("&") and "&" not in t[1:]]
        exclusive = [i for i in cells if params[i].startswith("&mut ")]
        for i, ty in enumerate(item["body"]["locals"]):
            if i > len(params):
                t = item["types"][ty]["display"].replace("&'{erased} ", "&")
                if t.startswith("&") and t[1:].removeprefix("mut ") in SCALARS:
                    cells.append(i)
        # Signature evidence erased in optimized MIR. 0525 returns s, not self.
        # 3824 and the static_id cases use explicit bounds through 'static.
        escapes = {
            ("0525", 0): [1], ("1503", 1): [0], ("1668", 1): [0],
            ("1965", 0): [0], ("1965", 3): [0], ("2844", 0): [0], ("3762", 0): [0], ("3811", 0): [0],
            ("3824", 0): [0], ("3883", 0): [0], ("3904", 1): [0],
            ("3904", 2): [0], ("3904", 3): [0],
        }.get((wire.stem, idx), [])
        copies = [f"({i},[])" for i, t in enumerate(params)
                  if t.startswith("&") and not t.startswith("&mut ")]
        for i, t in enumerate(params):
            if t.startswith("&&") and not t.startswith("&&mut "):
                cells.append(i)
                copies.append(f"({i},[.behind])")
        copies = "[" + ", ".join(copies) + "]"
        transfer = f" | rust_transfer projection target mode {copies} {escapes}"
        lines.append(f"def writable : List Nat := {mutable}")
        lines.append(f"def cells : List Nat := {cells}")
        lines.append(f"def exclusive : List Nat := {exclusive}")
        # Allocation slots follow the pinned source literals and associated constants.
        env = "{}"
        if (wire.stem, idx) == ("1965", 3):
            # The receiver is (). Resolve X::m to the captured implementation.
            env = ('{external := fun _ slot fn => do '
                   'guard (slot == 1 && fn.path == "X::m"); '
                   f'let body ← {docs[wire]}.bodies[0]?; '
                   'guard (body.name == "<() as X>::m"); '
                   'return ⟨← (body.borrowFunction {}).toOption, {returns := [((0,[]),[])]}⟩}')
        elif wire.stem == "1173":
            env = "{symbolic := true, substitutions := fun _ t => if t == 5 then [2] else []}"
        elif wire.stem == "1560":
            env = ('{symbolic := true, substitutions := fun _ t => if t == 4 then [1] else [], '
                   'promotions := fun x => if x.name == "main" then '
                   '#[⟨1,.address "a"⟩,⟨1,.address "b"⟩,⟨1,.address "c"⟩,⟨1,.address "d"⟩,'
                   '⟨3,.named "a" false (.scalar 7)⟩,⟨3,.named "b" false (.scalar 7)⟩,'
                   '⟨3,.named "c" false (.scalar 7)⟩,⟨3,.named "d" false (.scalar 7)⟩] else #[], '
                   'evidence := fun _ => {staticRef := fun i t => i < 4 && t == 1}}')
        elif wire.stem == "3026":
            env = ('{symbolic := true, substitutions := fun _ t => if t == 2 then [3] else [], '
                   'promotions := fun x => if x.name == "define" then '
                   '#[⟨0,.address "unit"⟩,⟨1,.named "unit" false (.scalar 0)⟩] else #[], '
                   'evidence := fun _ => {staticRef := fun i t => i == 0 && t == 0}}')
        elif wire.stem in {"3163", "3173", "3175"}:
            env = ('{promotions := fun x => if x.name == "bar" then '
                   '#[⟨0,.address "unit"⟩,⟨1,.named "unit" false (.scalar 0)⟩] else #[], '
                   'evidence := fun x => {staticRef := fun i t => x.name == "bar" && i == 0 && t == 0, '
                   'call := fun bb _ => if x.name == "foo" && bb == 0 then '
                   'some {returns := [], statics := [[]]} else none}}')
        elif wire.stem == "2800":
            env = ('{promotions := fun _ => #[⟨1,.address "ten"⟩,⟨1,.address "eleven"⟩,'
                   '⟨3,.named "ten" false (.scalar 10)⟩,⟨3,.named "eleven" false (.scalar 11)⟩], '
                   'evidence := fun _ => {staticRef := fun i t => i < 2 && t == 1}}')
        elif wire.stem == "2988":
            env = "{promotions := fun _ => #[0,10,100,255,99,9].map fun n => ⟨1,.scalar n⟩}"
        elif (wire.stem, idx) == ("1668", 1):
            # The source consumes x in tail position. Optimized MIR emits Copy.
            env = "{evidence := fun _ => {moved := fun bb i => bb == 0 && i == 0}}"
        if n > 1:
            transfer += f" | rust_origin_rows (List.range {n}) {n} mode"
        if cells:
            transfer += f" | rust_origin_transfer src (List.range {n}) {n} mode"
        if n == 1 and not params:
            transfer += (" | exact Rust.Borrow.Flow.static_return src target " +
                         " ".join(["(by decide +kernel)"] * 6))
        imports = {
            "0032": ["test1", "test2"], "0072": ["a"],
            "0075": ["a", "b", "b_slice", "c", "d", "e"], "1085": ["foo"],
        }.get(wire.stem, [])
        link = f"linkRoot {idx} {env}"
        if imports:
            # The scalar boundary has no reference flow on return or unwind.
            contracts = ", ".join(f'("{name}", {{returns := [], unwind := none}})'
                                  for name in imports)
            link = f"contractRoot {idx} [{contracts}]"
        if (wire.stem, idx) == ("3883", 2):
            imports = ["apply"]
            # apply receives a shared usize reference and a zero-capture closure.
            # Its returned reference is derived from the first input.
            link = (f'contractRoot {idx} [("apply", {{returns := [((0,[]),[])]}})] '
                    '(fun _ => {argument := fun i => if i == 0 then some (.ref .Not 4) '
                    'else if i == 1 then some (.aggregate (.closure 8 0 []) []) else none, '
                    'extra := #[.int .usize]})')
        assumptions[j] = ",".join(imports) or "-"
        for stage, line in [
            ("import", f"def attempt := ({docs[wire]}.{link}).toOption.bind fun r => "
             "r.lower.toOption.bind fun f => r.crate[0]?.map fun m => (r,f,m)"),
            ("link", "def linked := attempt.get (by decide +kernel)"),
            ("source", "def mir := linked.2.2"),
            ("source", "def mode : Modes := fun i p => if p == [.behind] then "
             "(cells.contains i, exclusive.contains i) else "
             "(p.isEmpty && (referenceKind mir i != some true), p.isEmpty && writable.contains i)"),
            ("source", "def target := linked.2.1"),
            ("source", "def evidence : BorrowEvidence := {permissions := permissions mode, "
             f"outlives := fun i => i ∈ ({escapes} : List Nat), info := linked.1.info}}"),
            ("source", "def projection := evidence.project linked.1.crate 0"),
            ("source", "def src := projection.bind (some target)"),
            ("rows", f"example : ((List.range {n}).all fun i => (src.accesses target i).isSome) = true := by decide +kernel"),
            ("borrow", f"example : BorrowSafe src target := by first | rust_borrow (List.range {n}) {n} mode "
             f"| rust_invariant (List.range {n}) {n} mode" + transfer),
            ("result", "def result := (concrete_type decls.target [] target.result).get (by decide +kernel)"),
            ("typed", f"example : WellTyped (frame target result) src target {args} := by {tactic}"),
        ]:
            lines.append(line)
            locations[len(lines)] = (j, stage)
        lines.append(f"end Probe{j}")
    path = out / f"Probe{number}.lean"
    path.write_text("\n".join(lines + ["end Sample", ""]))
    proc = subprocess.run(["lake", "env", "lean", path], cwd=ROOT, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    path.with_suffix(".log").write_text(proc.stdout)
    errors = set()
    for line in proc.stdout.splitlines():
        if "error" not in line:
            continue
        match = re.search(r"\.lean:(\d+):\d+: error", line)
        if match:
            if "Tactic `decide` failed" not in line:
                raise RuntimeError(line)
            errors.add(locations[int(match[1])])
        elif ": error" in line:
            raise RuntimeError(line)
    if proc.returncode not in (0, 1) or (proc.returncode and not errors):
        raise RuntimeError(f"Unexpected Lean failure in {path}")
    # Replay only successful declarations in a clean Lean process. A failed
    # definition in the exploratory run may otherwise insert a placeholder.
    clean = []
    for num, line in enumerate(lines, 1):
        if num in locations:
            j, stage = locations[num]
            if (j, "import") in errors:
                continue
            if (j, "link") in errors:
                if stage == "import":
                    clean.append(line)
                if stage == "link":
                    clean.append("example : attempt.isNone = true := by decide +kernel")
                continue
            if (j, stage) in errors or any((j, k) in errors for k in ("source", "rows")):
                continue
            if stage == "typed" and (j, "result") in errors:
                continue
        clean.append(line)
    replay = out / f"Checked{number}.lean"
    replay.write_text("\n".join(clean + ["end Sample", ""]))
    subprocess.run(["lake", "env", "lean", replay], cwd=ROOT, check=True)
    for j, (wire, idx, name, risk, n, _) in enumerate(batch):
        failed = {stage for k, stage in errors if k == j}
        blocked = next((s for s in ("import", "link", "source", "rows") if s in failed), "")
        yield [wire.stem, idx, name, risk, n, blocked or "ok",
               "-" if blocked else "miss" if "borrow" in failed else "proved",
               "-" if blocked else "miss" if failed & {"result", "typed"} else "proved",
               assumptions[j]]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--check", action="store_true", help="Compare against the pinned report")
    args = parser.parse_args()
    out = ROOT / "build" / "judgment-sample"
    out.mkdir(parents=True, exist_ok=True)
    cases = list(candidates(args.corpus.resolve()))
    with (out / "report.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["capture", "index", "name", "risk", "blocks", "projection", "borrow", "typed", "imports"])
        def check(i):
            return list(probe(out, cases[i:i + 8], i))

        with ThreadPoolExecutor(max_workers=3) as pool:
            for rows in pool.map(check, range(0, len(cases), 8)):
                writer.writerows(rows)
                f.flush()
    report = out / "report.tsv"
    print(report)
    if args.check and report.read_text() != (FIXTURES / "judgments.tsv").read_text():
        raise SystemExit("Sample changed. Compare the generated report with tests/rust/judgments.tsv.")


if __name__ == "__main__":
    main()
