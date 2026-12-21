# Local: Verification tooling for the Lean port of Rattle.
"""Build and compare crate and whole-program files with a self-hosted Rattle."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shlex
import shutil
import tempfile

from common import OUT, RATTLE, REVISION, ROOT, UPSTREAM, check_source, output, require
from observations import tokens


def call_table(work):
    """Reproduce logic/linux/table/call_table.bzl without writing into the checkout."""
    src = work / "call-table/src"
    children = {}
    lock = RATTLE / "logic/linux/table/model.lock"
    for line in lock.read_text().splitlines():
        digest, path = line.split()
        text = (UPSTREAM / "x86-model" / path).read_text()
        body = re.sub(r"\A-- Copyright .*\n(?:--(?! SPDX| Modified).*\n)*-- (?:SPDX|Modified).*\n", "", text)
        require(hashlib.sha256(body.encode()).hexdigest() == digest, f"Model mismatch: {path}")
        module = Path(*Path(path).parts[3:])
        dest = src / module
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(re.sub(r"\bX86(?:User)?\.(?=[A-Z])", "RattleCallTable.", body))
        parent = src
        for name in module.with_suffix("").parts:
            children.setdefault(parent, {})[name] = None
            parent /= name
    for folder, names in children.items():
        if not folder.with_suffix(".antt").exists():
            (folder / "Lib.antt").write_text("".join(f"pub mod {name}\n" for name in names))
    return src


def logic_args(work):
    """Use the pinned linux_logic libraries in dependency order and Rattle's hash script."""
    bazel = (RATTLE / "bazel/BUILD.bazel").read_text()
    logic = bazel.split('name = "compiler_logic"', 1)[1].split('name = "checked_logic"', 1)[0]
    libraries = re.findall(r'"//([^"]+)": "(\w+)"', logic)
    require(len(libraries) == 42 and libraries[-1][1] == "RattleLinuxHost", "Unexpected linux_logic")
    antt = (RATTLE / "antt/BUILD.bazel").read_text()
    folders = dict(re.findall(r'name = "(\w+)",\s+folder = "([\w/-]+)"', antt))
    hashes = work / "logic.hashes"
    args = ["--logic-hashes", hashes]
    with hashes.open("w") as stream:
        for label, name in libraries:
            folder = RATTLE / ("antt/" + folders[name] if label.startswith("antt:") else label)
            src = call_table(work) if name == "RattleCallTable" else folder / "src"
            files = sorted(p.relative_to(src).as_posix() for p in src.rglob("*.antt"))
            require(files, f"No AnTT modules in {src}")
            stream.write(output("bash", RATTLE / "bazel/hash_library.sh", name, src, *files))
            args.extend(["--logic", f"{name}={src}"])
    return args


def steps(work, logic):
    # Follow tests/prover/files/damaged.sh's passing two-crate example, plus
    # tests/prover/slices.sh's --mir verdict. No generated executable runs.
    lib, app = work / "lib.rt", work / "app.rt"
    interface = ["--interface", work / "lib.rti"]
    yield "interface", "lib", "lib.rti", [lib]
    yield "mir", "lib", "lib.rtm", [lib]
    yield "mir", "app", "app.rtm", [*interface, app]
    yield "interpret", "app", "outcome", [work / "lib.rtm", work / "app.rtm"]
    yield "logic", "lib", "lib.logic", logic
    prove = [*logic, "--checked-logic", work / "lib.logic", "--untracked"]
    theorem = [*prove, "--contracts", work / "lib.contracts", "--antt", f"Lib.antt={work}/Lib.antt"]
    yield "contracts", "lib", "lib.contracts", [*prove, lib]
    yield "theorem", "lib", "lib.theorem", [*theorem, "--sliced", lib]
    yield "theorem", "app", "app.theorem", [*theorem, *interface, app]
    yield "verdict", "app", "whole.mir", [*prove, "--mir", work / "lib.theorem", work / "app.theorem"]


def round_trip(entry, *files):
    result = output("lake", "exe", "rattleTests", entry, "2000", *files)
    require(list(tokens(result)) == list(tokens("(returned (int u8 (pos 7)), [])")),
            f"{entry}: expected u8 7 and an empty trace, got {result}")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prepare", action="store_true", help="prepare inputs and commands only")
    args = parser.parse_args()
    check_source("antt/port")
    exe = Path(os.environ.get("RATTLE_COMPILER", RATTLE / "build/rattle")).resolve()
    if not args.prepare:
        require(exe.is_file() and os.access(exe, os.X_OK),
                f"Missing compiler {exe}. Set RATTLE_COMPILER to a self-hosted Rattle executable.")
    work = Path(tempfile.mkdtemp(prefix="compiler-", dir=OUT))
    print(f"Compiler inputs and results: {work}", flush=True)
    for name in ("app.rt", "lib.rt", "Lib.antt"):
        shutil.copyfile(ROOT / "tests/reference/compiler" / name, work / name)
    commands = [[exe, step, "--crate-name", crate, "--library-crates", "lib", "--threads", "8",
                 "--output", work / filename, *options]
                for step, crate, filename, options in steps(work, logic_args(work))]
    (work / "revision").write_text(REVISION + "\n")
    (work / "commands.txt").write_text("".join(shlex.join(map(str, c)) + "\n" for c in commands))
    if args.prepare:
        print("Prepared inputs only. No compiler or Lean checks ran.")
        return
    for command in commands:
        step = command[1]
        print(f"Rattle {step} {command[3]}", flush=True)
        stdout = output(*command)
        if step == "interpret":
            with (work / "app.rtm").open("rb") as stream:
                header = stream.readline(128)
            match = re.fullmatch(rb"rattle ([0-9a-f]{16}) mir\n", header)
            require(match, f"Unexpected compiler header: {header!r}")
            (work / "compiler-id").write_bytes(match[1] + b"\n")
            outcome = (work / "outcome").read_text()
            require(not stdout and outcome.strip() == "returned 7", f"Unexpected run: {stdout!r} {outcome!r}")
            result = round_trip("app::main", work / "app.rtm", work / "lib.rtm")
            (work / "crate.txt").write_text(result)
    result = round_trip("@main", work / "whole.mir")
    (work / "whole.txt").write_text(result)
    print("Rattle returned 7. Both Lean round trips returned u8 7 with an empty trace.")


if __name__ == "__main__":
    main()
