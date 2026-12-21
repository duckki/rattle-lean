# Local: Verification tooling for the Lean port of Rattle.
"""Build isolated AnTT drivers using only sources under the selected checkout."""
import json
import os
from pathlib import Path
import shutil
import subprocess

from common import OUT, ROOT, RATTLE, SEMANTICS, check_source, output, require

DRIVERS = ROOT / "tests/reference"


def mounts(project):
    config = json.loads((project / "antt-project.json").read_text())
    return {name: (project / path).resolve() for name, path in config["mounts"].items()}


def project(name, libraries, directory=OUT):
    root = directory / name
    src = root / "src"
    src.mkdir(parents=True, exist_ok=True)
    config = {"name": name, "mounts": {key: str(value) for key, value in libraries.items()},
              "native-extensions": ["nat", "char", "string"]}
    (root / "antt-project.json").write_text(json.dumps(config, indent=2))
    return src


def antt(command, path, *args):
    exe = shutil.which(os.getenv("ANTT", "antt"))
    require(exe, "Set ANTT to the AnTT executable or put antt on PATH")
    return [exe, command, "--no-cache", "--step-limit", "400000000000", path, *args]


def evaluate(src, name="observed"):
    path = src / "Probe.antt"
    print("Evaluating", path, flush=True)
    try:
        result = output(*antt("nf", path, name))
    except SystemExit:
        # nf gives a short failure message. check reports the failing declarations.
        subprocess.run(antt("check", path), check=False)
        raise
    (src.parent / "output.txt").write_text(result)
    return result.strip()


def frontend():
    reference = RATTLE / "reference"
    core = Path(os.environ.get("RATTLE_CORE", ""))
    require(core.is_file(), "Set RATTLE_CORE to a stage 0 Named_core.antt file")
    libraries = mounts(reference)
    libraries["RattleReference"] = reference
    # The final program_of step imports the native bootstrap backend. Retain
    # the upstream frontend through translate_batch, without the backend.
    stage = project("RattleStage0", libraries)
    entry = (reference / "stage0/src/Lib.antt").read_text()
    source, marker, _ = entry.partition("abbrev pub program_of :")
    require(marker, "Unexpected stage 0 entry point")
    (stage / "Lib.antt").write_text(source.replace("from RattleMini.Source use Source\n", ""))
    src = project("CheckFrontend", dict(libraries, RattleStage0=stage.parent,
                                         RattleMachineTests=SEMANTICS / "machine/tests"))
    (src / "Lib.antt").write_text("pub mod Named_core\npub mod Probe\n")
    # A stage0.sh Crate_core module can also include imports of earlier Build
    # modules. Its normalized value is closed, so only frontend imports are needed.
    text = core.read_text()
    _, marker, value = text.partition("abbrev pub value : Named")
    require(marker, "RATTLE_CORE must export the stage 0 Named value")
    header = (reference / "stage0/imports").read_text()
    header = header.replace("from RattleMini.Source use Source\n", "").replace("program_of, ", "")
    header += "from Prim.Native.Nat use ◌+◌\nfrom RattleReference.Names.Items use item, listed\n"
    (src / "Named_core.antt").write_text(header + "\n" + marker + value)
    shutil.copyfile(DRIVERS / "Frontend.antt", src / "Probe.antt")
    return evaluate(src)


def examples_project(name, examples):
    libraries = mounts(SEMANTICS / "machine/tests")
    libraries["RattleMachineTests"] = SEMANTICS / "machine/tests"
    src = project(name, libraries)
    # Keep upstream helper bodies intact. Make them visible only in the temporary project.
    modules = [path.split("/")[1] for path in examples]
    for path, helpers in examples.items():
        layer, module = path.split("/")
        text = (SEMANTICS / layer / "tests/src" / (module + ".antt")).read_text()
        # Private imports must resolve to their copies in the same test library.
        for private in modules:
            text = text.replace(f"from RattleMachineTests.{private} use", f"from {name}.{private} use")
        for helper in helpers:
            signature = f"abbrev {helper} :"
            require(text.count(signature) == 1, f"Missing {path}.{helper}")
            text = text.replace(signature, f"abbrev pub {helper} :")
        (src / (module + ".antt")).write_text(text)
    (src / "Lib.antt").write_text("".join(f"pub mod {m}\n" for m in modules + ["Probe"]))
    return src


def observations():
    examples = {
        "language/Layouts": ["measure"],
        "memory/Blocks": ["read", "x", "two_locals", "page", "with_a_hole"],
        "trees/Asking": ["Ask", "add_one"],
        "denotation/Labels": ["here"],
        "denotation/Trees": ["tree_of", "add_one", "number"],
        "machine/Threads": ["atomic_message", "contended", "early_free"],
        "machine/Programs": ["factorial", "gcd", "call_moved"],
        "machine/Vectors": ["on_three", "beside_a_writer", "scattering"],
        "machine/SystemCalls": [],
        "machine/Parts": ["signal", "is_stuck", "waits_alone"],
        "machine/Litmus": ["put", "loses_a_wake"],
        "machine/Generics": ["linked", "grow_and_consume"],
        "machine/Pointers": ["copied_as"],
    }
    src = examples_project("CheckSemantics", examples)
    shutil.copyfile(DRIVERS / "Observations.antt", src / "Probe.antt")
    return evaluate(src)


def typing(name):
    src = project("Check" + name, mounts(RATTLE / "logic/typing/tests"))
    (src / "Lib.antt").write_text("pub mod Probe\n")
    shutil.copyfile(DRIVERS / (name + ".antt"), src / "Probe.antt")
    return evaluate(src)


if __name__ == "__main__":
    check_source()
    for src in sorted(SEMANTICS.glob("*/tests/src")):
        layer = src.parents[1].name
        print(f"Checking {layer} tests with AnTT", flush=True)
        log = OUT / f"reference-{layer}.log"
        with log.open("w") as stream:
            result = subprocess.run(antt("check", src), stdout=stream, stderr=subprocess.STDOUT)
        require(result.returncode == 0, f"AnTT failed for {layer}. See {log}")
