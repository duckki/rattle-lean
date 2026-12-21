# Local: Verification tooling for the Lean port of Rattle.
"""Shared paths and upstream pin for the optional reference checks."""
import os
from pathlib import Path
import subprocess

REVISION = "3237c1496bb7566637d2bacf51c67d8c984d4e56"
ROOT = Path(__file__).resolve().parents[2]
UPSTREAM = Path(os.environ.get("RATTLE_ROOT", ROOT.parent / "rattle")).resolve()
RATTLE = UPSTREAM / "rattle"
SEMANTICS = RATTLE / "logic/semantics"
OUT = ROOT / "build/verify"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def output(*args):
    result = subprocess.run(args, stdout=subprocess.PIPE, text=True)
    require(result.returncode == 0, f"{result.stdout[-4000:]}\nFailed: {' '.join(map(str, args))}")
    return result.stdout


def check_source(*additional_paths):
    require(SEMANTICS.is_dir(), "Set RATTLE_ROOT to the upstream Git checkout containing antt/ and rattle/.")
    head = output("git", "-C", UPSTREAM, "rev-parse", "HEAD").strip()
    require(head == REVISION, f"Expected Rattle {REVISION}, found {head}")
    changed = output("git", "-C", UPSTREAM, "status", "--porcelain", "--",
                     "rattle", "antt/lib", *additional_paths)
    require(not changed, f"Reference sources differ from {REVISION}\n{changed}")
    OUT.mkdir(parents=True, exist_ok=True)


def module(path):
    """Path relative to a semantics root, e.g. machine/src/World.antt."""
    lib, *parts = path.relative_to(SEMANTICS).parts
    return Path(lib.capitalize(), *parts[parts.index("src") + 1:]).with_suffix("")
