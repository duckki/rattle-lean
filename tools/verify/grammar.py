"""Compare packed MIR acceptance using AnTT's shapes and Lean's actual readers."""
import re
import shutil

from common import OUT, RATTLE, SEMANTICS, check_source, output, require
from reference import evaluate, mounts, project

INTERNAL = RATTLE / "compiler/mir/specs/Internal"


def shapes():
    # Mount the executable portion of Sound without the downstream proof libraries.
    libraries = mounts(SEMANTICS / "machine/tests")
    lemmas = project("RattleLemmas", libraries)
    names = ["Digits", "Integers", "Widths"]
    for name in names:
        shutil.copyfile(RATTLE / f"compiler/lemmas/src/{name}.antt", lemmas / f"{name}.antt")
    (lemmas / "Lib.antt").write_text("".join(f"pub mod {name}\n" for name in names))
    libraries["RattleLemmas"] = lemmas.parent
    libraries["Rattle.mir.specs"] = OUT / "MirSpecs"
    mir = project("MirSpecs", libraries)
    (mir / "Lib.antt").write_text("pub mod Internal\n")
    (mir / "Internal.antt").write_text("pub mod Parser\npub mod Shape\npub mod Shapes\npub mod Sound\n")
    inner = mir / "Internal"
    inner.mkdir(exist_ok=True)
    for file in ["Parser.antt", "Shape.antt", "Shapes.antt"]:
        shutil.copyfile(INTERNAL / file, inner / file)
    source, marker, _ = (INTERNAL / "Sound.antt").read_text().partition("abbrev pub Accepts :")
    require(marker, "Unexpected Sound module")
    unused = ("from Rattle.encoding", "from RattleLanguage", "from RattleLemmas")
    (inner / "Sound.antt").write_text("".join(line for line in source.splitlines(True)
                                               if not line.startswith(unused)))
    return project("CheckShapes", libraries)


def rules():
    # The pinned grammar uses do for records and one_of for tagged alternatives.
    parts = re.split(r"unfoldable pub (\w+) : Parser \w+\n", (INTERNAL / "Grammar.antt").read_text())
    records, enums = {}, {}
    for name, definition in zip(parts[1::2], parts[2::2]):
        body = " ".join(definition.split("=", 1)[1].split())
        if body.startswith("do"):
            fields = re.findall(r"\w+' ← (.*?)(?=(?:;| \w+' ←| return ))", body)
            require(fields and len(fields) == body.count("←"), f"Cannot read {name}")
            records[name] = [(name, fields)]
        else:
            alternatives = re.findall(r"(?:return|map\d) [\w-]+\.([\w«»]+)(.*?)(?=,| \]|\) \[)", body)
            require(body.startswith("one_of") and len(alternatives) == body.count(",") + 2,
                    f"Cannot read {name}")
            enums[name] = [(ctor, re.findall(r"\([^()]+\)|\w+", fields)) for ctor, fields in alternatives]
    require(len(records) + len(enums) == 35 and sum(map(len, enums.values())) + len(records) == 235,
            "Incomplete MIR grammar inventory")
    return records | enums, enums


def cases():
    specs, enums = rules()

    def encode(name, tag=0):
        name = name.strip("()")
        if name in ("raw", "u32", "bool") or name.startswith(("list ", "option ")):
            return [0]
        if name == "counted_bytes":
            return [1, 0, 0, 0, 65]
        if name == "u64":
            return list(range(1, 9))
        if name == "u128":
            return [0, 15]
        data = [tag] if name in enums else []
        for field in specs[name][tag][1]:
            if name == "constant" and tag == 5 and field == "raw":
                item = encode("constant")
                data.extend([2, len(item), 0, 0, 0] + item)
            else:
                data.extend(encode(field))
        return data

    for name, alternatives in specs.items():
        for tag, (ctor, _) in enumerate(alternatives):
            data = encode(name, tag)
            yield name, ctor, data, True
            yield name, ctor + " truncated", data[:-1], False
        if name in enums:
            yield name, "unknown tag", [255], False

    yield "int_ty", "item padding", [0, 99], True
    yield "generics", "long zero", [255, 0, 0, 0, 0, 0], True
    yield "generics", "list padding", [0, 1, 1, 0, 0, 0, 99], True
    yield "generics", "bad list count", [0, 2, 1, 0, 0, 0, 0], False
    yield "repr", "invalid option", [0, 0, 2] + [0] * 9, False
    yield "static", "nonzero boolean", encode("static")[:-1] + [2], True
    raw = [1, 1, 0, 0, 0, 65]
    yield "constant", "byte aggregate", [1, 9, 2, 0] + raw, True
    yield "constant", "byte repeat", [5, 0] + [0] * 8 + raw, False


def reader(name):
    if name == "arm":
        return "(pair (packed wide) (getBody 512))"
    if name == "repr":
        return "getRepresentation"
    function = "get" + "".join(part.capitalize() for part in name.split("_"))
    if name in ("statement", "constant", "function", "static", "declaration"):
        return f"({function} 512)"
    return function


def compare():
    samples = list(cases())
    src = shapes()
    (src / "Lib.antt").write_text("pub mod Probe\n")
    antt = """from Rattle.mir.specs.Internal.Sound use accepts
use Rattle.mir.specs.Internal.Shapes as S
from std.Bool use Bool
from std.List use List, [], ◌∷◌

abbrev pub observed : List Bool
observed = [
"""
    lean = """import Rattle
open Rattle.Codec

def accepts {α : Type} (action : Parser α) (data : Array UInt8) : Bool :=
  (parse ⟨data⟩ (bounded data.size action)).isOk
"""
    for i, (name, _, data, _) in enumerate(samples):
        literal = "[ " + ", ".join(map(str, data)) + " ]" if data else "[]"
        antt += f"  accepts S.{name} {literal},\n"
        if i % 10 == 0:
            lean += "\n#eval show IO Unit from do\n"
        lean += f"  IO.println (accepts {reader(name)} #{data})\n"
    (src / "Probe.antt").write_text(antt + "]\n")
    path = src.parent / "Probe.lean"
    path.write_text(lean)
    observed = evaluate(src)
    actual = output("lake", "env", "lean", path)
    (src.parent / "lean.txt").write_text(actual)
    reference = observed.replace("std.Bool.", "").split(" ∷ ")
    lean_results = actual.splitlines()
    require(reference.pop() == "[]" and len(reference) == len(lean_results) == len(samples),
            f"Unexpected shape output. See {src.parent}")
    for (name, label, data, expected), a, b in zip(samples, reference, lean_results):
        require(a == b == str(expected).lower(),
                f"{name} {label} {data}: AnTT {a}, Lean {b}, expected {expected}")
    print(f"MIR grammar: {len(samples)} matched, including 235 record and tag examples.", flush=True)


if __name__ == "__main__":
    check_source()
    compare()
