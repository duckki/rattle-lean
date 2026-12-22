# Local: Audit source headers against the pinned Rattle checkout.
"""Every first-party implementation and test identifies its origin."""
from pathlib import Path
import re

from common import ROOT, OUT, UPSTREAM, REVISION, output, require

# Existing port headers also use paths relative to rattle/logic and
# comma-separated alternatives in braces. Keep those easy to read.
SOURCE = re.compile(r"(?<![\w/])((?:rattle/|antt/|compiler/|\w+/src/)[\w./{},-]+?\.(?:antt|rt|sh))\b")
LOCAL = re.compile(r"^(?:--|//|#|<!--) Local: (.+?)(?: -->)?$", re.M)
MIRI = "c8daa2150f9c759efad29741c92e5c53f18e31fd"

# These formats have no comment syntax or must be preserved byte for byte.
# Keep their provenance beside the audit instead of changing their contents.
EXTERNAL = {
    "lake-manifest.json": "Lake dependency resolution for lakefile.toml",
    "lean-toolchain": "Lean version pin for this project",
    "tests/rust/rust-toolchain": "rustc pin for tools/check_rust_mir.py",
    "tests/rust/patterns.json": "Type and usize parameter order for tests/rust/patterns.rs",
    "tests/rust/core.json": "Generic signature metadata for tests/rust/core.rs",
    "tests/rust/scopes.json": "Runtime settings, assembly bindings and type declarations for tests/rust/scopes.mir",
    "tests/rust/collections.json": "Generic drop and charge counter declarations for tests/rust/collections.rs",
    "tests/rust/vector.json": "Borrowed Vec<u8> fields used by optimized tests/rust/vector.rs",
    "tests/rust/tree.json": "Recursive enum declaration for tests/rust/tree.rs",
    "tests/rust/iterators.json": "Associated types, methods and bounds for tests/rust/iterators.rs",
    "tests/rust/dispatch.json": "Method order, bounds and nominal types for tests/rust/dispatch.rs",
    "tests/rust/client.json": "Generic signatures and library bindings for tests/rust/client.rs",
    "tests/rust/owned.json": "Recursive types and destructor metadata for tests/rust/owned.rs",
    "tests/rust/suspend.json": "Future and destructor metadata for tests/rust/suspend.rs",
    "tests/rust/records.json": "Fields, variants and tag types for tests/rust/records.rs",
    "tools/verify/reviewed.tsv": "Lean review digests for tools/verify/audit.py",
    "tools/verify/translations.tsv": "Reviewed equation pairs for tools/verify/bodies.py",
    **{f"tests/fixtures/{name}": "Synthetic MIR fixture described in docs/rattle.md"
       for name in ("declarations.rtm", "demo.rtm", "lib.rtm", "malformed.rtm", "missing.rtm", "whole.mir")},
}


def expand(path):
    if "{" not in path:
        yield path
        return
    before, rest = path.split("{", 1)
    alternatives, after = rest.split("}", 1)
    for item in alternatives.split(","):
        yield from expand(before + item + after)


def headers(path):
    lines = []
    for line in path.read_text().splitlines():
        if line and not line.startswith(("--", "//", "# ", "<!-- ")):
            break
        lines.append(line)
    header = "\n".join(lines)
    origins = []
    for name in SOURCE.findall(header):
        if name.startswith("compiler/"):
            name = "rattle/" + name
        elif not name.startswith(("rattle/", "antt/")):
            name = "rattle/logic/" + name
        for expanded in expand(name):
            source = Path(expanded)
            require(".." not in source.parts and (UPSTREAM / source).is_file(),
                    f"{path}: unknown upstream source {source} at {REVISION}")
            origins.append(expanded)
    return sorted(set(origins)), LOCAL.search(header)


def audit():
    paths = [*ROOT.glob("*.lean"), ROOT / "Makefile", ROOT / "lakefile.toml",
             ROOT / ".gitignore", ROOT / "README.md", ROOT / "vendor/lean-miri/README.md"]
    paths.extend((ROOT / "tests/rust").glob("*.mir"))
    for directory in ("Rattle", "Rust", "tests", "tools", "docs"):
        paths.extend(p for p in (ROOT / directory).rglob("*")
                     if p.name.endswith((".lean", ".lean.in", ".rs", ".rt", ".py", ".antt", ".md")))
    rows = ["file\torigin\trevision\tsource or local role"]
    ports = 0
    for path in sorted(paths):
        local = path.relative_to(ROOT)
        sources, role = headers(path)
        require(sources or role, f"{local}: missing provenance comment")
        if local.parts[:2] == ("Rattle", "Logic"):
            require(sources, f"{local}: cite an upstream definition or proof")
        if sources:
            ports += 1
            rows.extend(f"{local}\tupstream\t{REVISION}\t{s}" for s in sources)
        if role:
            rows.append(f"{local}\tlocal\t\t{role[1]}")

    for name in ("LICENSE", "NOTICE"):
        require((ROOT / (name + "-Rattle")).read_bytes() == (UPSTREAM / name).read_bytes(),
                f"Changed upstream {name}")
        rows.append(f"{name}-Rattle\tupstream\t{REVISION}\t{name}")
    vendor = ROOT / "vendor/lean-miri"
    for file in sorted(vendor.rglob("*.lean")):
        ref = file.relative_to(vendor)
        require(file.read_text().startswith(f"-- Vendored: proofs-rs/lean-miri@{MIRI} {ref}\n"),
                f"{file}: missing lean-miri revision or source path")
        rows.append(f"{file.relative_to(ROOT)}\tlean-miri\t{MIRI}\t{ref}")
    rows.append(f"vendor/lean-miri/LICENSE-MIT\tlean-miri\t{MIRI}\tLICENSE-MIT")
    for file, role in EXTERNAL.items():
        require((ROOT / file).is_file(), f"Stale provenance entry for {file}")
        rows.append(f"{file}\tlocal\t\t{role}")

    indexed = {row.split("\t")[0] for row in rows[1:]}
    if (ROOT / ".git").exists():
        tracked = set(output("git", "-C", ROOT, "ls-files", "-z").split("\0")) - {""}
        require(tracked <= indexed, f"Missing provenance for {sorted(tracked - indexed)}")
    (OUT / "provenance.tsv").write_text("\n".join(rows) + "\n")
    return f"{len(indexed)} files indexed, {ports} with upstream source headers"
