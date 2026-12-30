# Local: Additional compiler evidence for the pinned captures.
"""Recover additional compiler facts without replacing the pinned MIR captures."""

import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
EXPORTER = ROOT / "build/mir-export/debug/mir-export"
TOOLCHAIN = (ROOT / "tests/rust/rust-toolchain").read_text().strip()
OUT = ROOT / "build/judgment-evidence"
PINNED_SOURCE = ROOT / ".external/rustc-ui/source-borrow-calculus"
AUX = re.compile(r"^\s*//@?\s*(?:\[([^]]+)\]\s*)?(aux-build|aux-crate):\s*(\S.+)$", re.M)


def command(args, work):
    return subprocess.run(args, text=True, cwd=work, capture_output=True, check=True,
                          env={**os.environ, "RUSTC_BOOTSTRAP": "1"}).stdout


def options(case, rustc, path, work):
    """Reproduce the options used for the accepted UI cases."""
    source = path.read_text()
    edition = f"--edition={case['edition']}"
    rev = case["revision"]
    flags = [edition]
    if rev:
        flags += ["--cfg", rev.lower().replace("-", "_")]
    crate_type = re.search(r'#!\s*\[\s*crate_type\s*=\s*"([^"]+)"', source)
    kind = crate_type[1] if crate_type else "bin"
    it = iter(case["flags"])
    for flag in it:
        if flag in ("--crate-type", "-C"):
            flag += ("=" if flag.startswith("--") else "") + next(it)
        if flag in ("-Copt-level=3", "-O"):
            flags.append("-O")
        elif flag.startswith("--crate-type="):
            kind = flag.split("=", 1)[1]
        elif flag not in ("-Zverbose-internals", "-Copt-level=0"):
            raise ValueError(f"Unknown capture option {flag}")
    if kind == "bin":
        flags.append("--crate-type=bin")
    elif kind not in ("lib", "rlib"):
        raise ValueError(f"Unknown crate type {kind}")
    deps = []
    for selector, directive, value in AUX.findall(source):
        if selector and rev not in re.split(r"[\s,]+", selector):
            continue
        if directive == "aux-crate":
            name, filename = (x.strip() for x in value.split("=", 1))
        else:
            filename = value.strip()
            name = Path(filename).stem.replace("-", "_")
        if not deps:
            deps = ["-L", f"dependency={work}"]
        lib = work / f"lib{name}.rlib"
        command([rustc, "--error-format=json", edition, *deps, "--crate-type=rlib",
                 path.parent / "auxiliary" / filename, "-o", lib], work)
        deps += ["--extern", f"{name}={lib}"]
    return [*flags, *deps]


def enrich(original, current):
    """Only allow additive metadata. Check all body, slot and type identities."""
    for old, new in zip(original["bodies"], current["bodies"], strict=True):
        old.setdefault("mutableLocals", new["mutableLocals"])
        if "clauseConflict" in new:
            old.setdefault("clauseConflict", new["clauseConflict"])
        if "renewedLocals" in new:
            old.setdefault("renewedLocals", new["renewedLocals"])
        if "mutableFragments" in new:
            old.setdefault("mutableFragments", new["mutableFragments"])
        for x, y in zip(old["types"], new["types"], strict=True):
            if x.get("function") and "returnLender" in (y.get("function") or {}):
                x["function"].setdefault("returnLender", y["function"]["returnLender"])
            for key in ("objectInterface", "copyable", "manuallyDrop", "nonNullRaw",
                        "sizedFamily", "unionLayout"):
                if key in y and key not in x:
                    x[key] = y[key]
        if old != new:
            changed = [k for k in old.keys() | new.keys() if old.get(k) != new.get(k)]
            raise ValueError(f"Capture mismatch in {old['name']} {changed}")
    if original != current:
        raise ValueError("Capture metadata mismatch")
    return original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--jobs", type=int, default=4)
    args = parser.parse_args()
    corpus = args.corpus.resolve()
    adjacent_source = corpus.parent / PINNED_SOURCE.name
    source = args.source or (adjacent_source if adjacent_source.is_dir() else PINNED_SOURCE)
    source = source.resolve()
    summary = json.loads((corpus / "summary.json").read_text())
    if (source / "revision").read_text().strip() != summary["sourceRevision"]:
        raise SystemExit("Wrong UI source revision")
    rustc = command(["rustup", "which", "--toolchain", TOOLCHAIN, "rustc"], ROOT).strip()
    if command([rustc, "-vV"], ROOT).splitlines() != summary["rustc"]:
        raise SystemExit("Wrong rustc version for the pinned captures")
    with (corpus / "cases.jsonl").open() as f:
        cases = [c for line in f if (c := json.loads(line)).get("capture")]
    (OUT / "captures").mkdir(parents=True, exist_ok=True)

    def export(case):
        capture = case["capture"]
        try:
            if not case["compilerAccepted"]:
                raise ValueError("Unaccepted input")
            path = source / "tests/ui" / case["case"]
            with tempfile.TemporaryDirectory(dir=OUT) as tmp:
                work = Path(tmp)
                flags = options(case, rustc, path, work)
                result = command([EXPORTER, path, "--open", "--binding-storage", *flags], work)
                full = enrich(json.loads((corpus / capture).read_text()), json.loads(result))
                dest = work / "capture.json"
                dest.write_text(json.dumps(full, ensure_ascii=False, separators=(",", ":")))
                dest.replace(OUT / capture)
            return len(full["bodies"])
        except (ValueError, KeyError, subprocess.CalledProcessError) as exc:
            detail = exc.stderr[-1200:] if isinstance(exc, subprocess.CalledProcessError) else str(exc)
            print(f"{capture} {detail}", flush=True)
            return None

    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        counts = list(workers.map(export, cases))
    if None in counts or sum(counts) != 7027:
        matched = sum(n for n in counts if n is not None)
        raise SystemExit(f"Evidence failures {counts.count(None)}. Matched {matched} bodies")
    print(f"Matched {sum(counts)} bodies in {len(counts)} compiler captures")


if __name__ == "__main__":
    main()
