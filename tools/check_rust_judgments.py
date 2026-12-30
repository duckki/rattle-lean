# Local: Positive and negative Rust judgment fixtures.
"""Generate kernel checks for small Rust MIR imports and compare rejected patterns."""

import argparse
import json
import subprocess
import tempfile
from pathlib import Path

from check_rust_mir import EXPORTER, FIXTURES, ROOT, RUSTC, run


# Each entry identifies a function and its caller-supplied result and holder types.
# The branch lowers to a dispatch loop.
LOCAL = [
    ("id", "i32", "values"),
    ("constant", "u32", "values"),
    ("load", "i32", "shared"),
    ("generic", "u32", "values"),
    ("pick", "i32", "branch"),
    ("second", "bool", "pair"),
    ("get_mut", "i32", "exclusive"),
]
CORPUS = {
    "1855": ("int_id", "i64", "values"),
    "0212": ("f", "i32", "shared"),
    "3132": ("foo", "u32", "values"),
    "0606": ("a", "i64", "values"),
    "1572": ("identity", "u32", "values"),
}


def sample(doc, idx, item, spec):
    name, scalar, kind = spec
    if item["name"] != name:
        raise ValueError(f"Expected {name}, found {item['name']}")
    n = len(item["body"]["basicBlocks"])
    ty = ".scalar .bool" if scalar == "bool" else f".scalar (.int .{scalar})"
    code = f"""
namespace Case{doc}_{idx}
def mir := (selected doc{doc} {idx}).get (by decide +kernel)
def target := (linkedFunction #[mir] 0).get (by decide +kernel)
def src := borrowSource #[mir] 0 (permissions (modes mir)) (fun _ => False) {{}} (some target)
example : BorrowSafe src target := by rust_borrow (List.range {n}) {n} (modes mir)
"""
    if kind == "branch":
        code += f"""
example : concrete_type decls.target [] target.result = some ({ty}) := by decide +kernel
example : WellTyped (frame target ({ty})) src target (.registers .empty) := by rust_dispatch {n}
#guard !checkDispatch (frame target ({ty})) src target .empty 1
-- Insufficient fuel and an incomplete live set must both fail.
#guard !checkPaths (src.accesses target) (modes mir) target.parameters.length
  (local_types target).length 1 0 []
#guard !valueRows src target [0]
"""
    else:
        inputs = ".values"
        tactic = "rust_typed []"
        if kind == "expression":
            inputs = "(.registers .empty)"
            tactic = "rust_straight"
        if kind in ("shared", "exclusive", "pair"):
            tactic = "rust_registers"
            cap = "true" if kind == "exclusive" else "false"
            inputs = f"(.reference 0 {cap} [(0,{ty})])"
            if kind == "pair":
                inputs = "(.registers {roots := [0,1], cap := fun _ => false, fields := fun _ => [(0,.scalar .bool)]})"
        code += f"""
example : concrete_type decls.target [] target.result = some ({ty}) := by decide +kernel
example : WellTyped (frame target ({ty})) src target {inputs} := by {tactic}
"""
    return code + f"end Case{doc}_{idx}\n"


def rejected(out, path):
    for cfg, code in [("reuse", "E0382"), ("uninitialized", "E0381"), ("reassign", "E0384")]:
        proc = subprocess.run([*RUSTC, path, "--crate-type=lib", "--emit=metadata",
                               "--cfg", cfg, "--out-dir", out, "--error-format=json"],
                              capture_output=True, text=True)
        if not proc.returncode or not any((json.loads(line).get("code") or {}).get("code") == code
                                          for line in proc.stderr.splitlines()):
            raise ValueError(f"Expected {code} for {cfg}: {proc.stderr}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--corpus", type=Path, help="Pinned results-borrow-calculus directory")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(dir=ROOT / "build") as tmp:
        out = Path(tmp)
        path = FIXTURES / "judgments.rs"
        rejected(out, path)
        wire = out / "local.json"
        wire.write_text(run(EXPORTER, path, "--open"))
        wire_local = wire
        docs = [(wire, LOCAL)]
        if args.corpus:
            cases = [json.loads(line) for line in (args.corpus / "cases.jsonl").read_text().splitlines()]
            accepted = {row["capture"] for row in cases if row.get("compilerAccepted") and row.get("capture")}
            for key, spec in CORPUS.items():
                capture = f"captures/{key}.json"
                if capture not in accepted:
                    raise ValueError(f"Missing accepted rustc evidence for {capture}")
                docs.append(((args.corpus / capture).resolve(), [spec]))
        text = (FIXTURES / "Judgments.lean.in").read_text()
        count = 0
        for doc, (wire, specs) in enumerate(docs):
            data = json.loads(wire.read_text())
            text += f'\ndef doc{doc} := rust_open% {json.dumps(str(wire))}\n'
            for i, spec in enumerate(specs):
                text += sample(doc, i, data["bodies"][i], spec)
                count += 1
        text += (FIXTURES / "LinkOpen.lean.in").read_text()
        for idx, name, result in [(10, "less", "bool"), (11, "narrow", "u8")]:
            text += sample(0, idx, json.loads(wire_local.read_text())["bodies"][idx],
                           (name, result, "expression"))
            count += 1
        for idx in (3, 8, 9):
            text += f"""
namespace Universal{idx}
def root := (doc0.linkRoot {idx} {{symbolic := true}}).toOption.get (by decide +kernel)
def target := root.lower.toOption.get (by decide +kernel)
def src := borrowSource root.projected 0 (permissions Rejected.denied) (fun _ => False)
  root.info (some target)
example : target.generics.parameter_count = 1 := by decide +kernel
example : UniformTyping src target := by rust_uniform
end Universal{idx}
"""
        check = out / "Judgments.lean"
        check.write_text(text + "\nend Sample\n")
        subprocess.run(["lake", "env", "lean", check], cwd=ROOT, check=True)
        print(f"Kernel checks passed for {count} BorrowSafe, {count} WellTyped, 3 uniform proofs and 3 rejected traces")


if __name__ == "__main__":
    main()
