"""Compare acceptance and semantic values for every packed MIR rule."""
import re
import shutil

import mir_types
from common import OUT, RATTLE, SEMANTICS, check_source, output, require
from observations import tokens
from reference import DRIVERS, evaluate, mounts, project

INTERNAL = RATTLE / "compiler/mir/specs/Internal"


def drivers(specs, enums):
    # Mount the executable portion of Sound without the downstream proof libraries.
    libraries = mounts(SEMANTICS / "machine/tests")
    lemmas = project("RattleLemmas", libraries)
    names = ["Digits", "Integers", "Widths"]
    for name in names:
        shutil.copyfile(RATTLE / f"compiler/lemmas/src/{name}.antt", lemmas / f"{name}.antt")
    (lemmas / "Lib.antt").write_text("".join(f"pub mod {name}\n" for name in names))
    libraries["RattleLemmas"] = lemmas.parent
    types = project("MirTypes", libraries)
    libraries["Rattle.mir.types"] = types.parent
    libraries["Rattle.mir.specs"] = OUT / "MirSpecs"
    mir = project("MirSpecs", libraries)
    results = mir_types.install(INTERNAL.parent, mir, types, specs, enums)
    modules = ["Meaning", "Bodies", "Constants", "Items"]
    for name in modules:
        shutil.copyfile(INTERNAL.parent / f"{name}.antt", mir / f"{name}.antt")
    # The final definition also needs the rest of the lowering crate.
    declared = (RATTLE / "compiler/lower/specs/Declared.antt").read_text()
    source, marker, _ = declared.partition("abbrev pub declared :")
    require(marker, "Unexpected Declared module")
    (mir / "Declared.antt").write_text(source.replace("from Rattle.lower.types use context-Lowered as Lowered\n", ""))
    (mir / "Lib.antt").write_text("".join(f"pub mod {name}\n" for name in
                                          ["Internal", "Types", "Declared", *modules]))
    modules = ["Parser", "Grammar", "Nesting", "Shape", "Shapes"]
    (mir / "Internal.antt").write_text("".join(f"pub mod {name}\n" for name in modules + ["Sound"]))
    inner = mir / "Internal"
    inner.mkdir(exist_ok=True)
    for name in modules:
        shutil.copyfile(INTERNAL / f"{name}.antt", inner / f"{name}.antt")
    source, marker, _ = (INTERNAL / "Sound.antt").read_text().partition("abbrev pub Accepts :")
    require(marker, "Unexpected Sound module")
    unused = ("from Rattle.encoding", "from RattleLanguage", "from RattleLemmas")
    (inner / "Sound.antt").write_text("".join(line for line in source.splitlines(True)
                                               if not line.startswith(unused)))
    return project("CheckShapes", libraries), project("CheckValues", libraries), results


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
    require(len(records) == 10 and len(enums) == 25 and sum(map(len, enums.values())) == 225,
            "Incomplete MIR grammar inventory")
    return records | enums, enums


def example(specs, enums, rule, tag=0, populated=False):
    """Choose minimal fields or distinguishable arguments, lists, options and bodies."""
    def packed(count, data):
        return [count + 1, *len(data).to_bytes(4, "little"), *data]

    def encode(name, seed, variant=None):
        if name.startswith("("):
            name = name[1:-1]
        outer, _, inner = name.partition(" ")
        if outer == "list":
            return packed(2, encode(inner, seed) + encode(inner, seed + 1)) if populated else [0]
        if outer == "option":
            return [1, *encode(inner, seed)] if populated else [0]
        if outer == "pair":
            return encode("u64", seed) + encode("u64", seed + 1)
        if name == "raw":
            if rule == "constant":
                # Repeat always requires exactly one constant, even in the minimal case.
                if not populated and specs[rule][tag][0] != "Repeat":
                    return [0]
                return packed(1, encode("constant", seed))
            return packed(2, [14, seed, 12, seed + 1]) if populated else [0]  # label, exit
        if name == "counted_bytes":
            return [2, 0, 0, 0, 97, 98] if populated else [1, 0, 0, 0, 65]
        if name in ("bool", "u32"):
            return [seed if populated else 0]
        if name == "u64":
            return list(range(seed, seed + 8)) if populated else list(range(1, 9))
        if name == "i64":
            return [seed % 2, *encode("u64", seed)]
        if name == "u128":
            return [2, *range(seed, seed + 16)] if populated else [0, 15]
        if variant is None:
            vary = populated and name in ("ty", "int_ty", "mode", "ordering", "rounding", "format")
            variant = seed % len(enums[name]) if vary else 0
        data = [variant] if name in enums else []
        for i, field in enumerate(specs[name][variant][1]):
            data.extend(encode(field, seed + i))
        return data

    return encode(rule, 1, tag)


def cases(specs, enums):
    for name, alternatives in specs.items():
        for tag, (ctor, _) in enumerate(alternatives):
            data = example(specs, enums, name, tag)
            yield name, ctor, data, True
            yield name, ctor + " truncated", data[:-1], False
            varied = example(specs, enums, name, tag, populated=True)
            if varied != data:
                yield name, ctor + " populated", varied, True
        if name in enums:
            yield name, "unknown tag", [255], False

    yield "int_ty", "item padding", [0, 99], True
    yield "generics", "long zero", [255, 0, 0, 0, 0, 0], True
    yield "generics", "list padding", [0, 1, 1, 0, 0, 0, 99], True
    yield "generics", "bad list count", [0, 2, 1, 0, 0, 0, 0], False
    yield "repr", "invalid option", [0, 0, 2] + [0] * 9, False
    yield "static", "nonzero boolean", example(specs, enums, "static")[:-1] + [2], True
    yield "operand", "wide via u64", [2, 2, 1] + [255] * 8, True
    yield "operand", "invalid width", [2, 2, 3], False
    yield "operand", "largest u32", [0] + [255] * 5, True
    yield "repr", "signed overflow", [0, 2, 9, 0, 0, 0, 1] + [255] * 8 + [0] * 10, False
    raw = [1, 1, 0, 0, 0, 65]
    yield "constant", "byte aggregate", [1, 9, 2, 0] + raw, True
    yield "constant", "byte repeat", [5, 0] + [0] * 8 + raw, False


def reader(name):
    if name in ("projection", "entry"):
        return name
    if name == "arm":
        return "(pair (packed wide) (getBody 512))"
    if name == "repr":
        return "getRepresentation"
    function = "get" + "".join(part.capitalize() for part in name.split("_"))
    if name in ("statement", "constant", "function", "static", "declaration"):
        return f"({function} 512)"
    return function


def meaning(name, ty):
    special = {
        "format": ("Float.Format", "M.format_of"),
        "rounding": ("Arithmetic.Rounding", "M.rounding_of"),
        "projection": ("S.Place", "projection_of"),
        "entry": ("S.Function", "entry_of"),
        "arm": ("List ℕ × S.Body", "arm_of"),
        "method": ("ℕ × List ℕ", "Items.method_of"),
        "statement": ("S.Statement", "Bodies.statement_of"),
        "constant": ("S.Constant", "Constants.constant_of"),
        "declaration": ("Declared.Declared", "Declared.declared_as"),
    }
    items = {"generics", "function", "repr", "type_definition", "impl", "thread_local", "static"}
    module = "Items" if name in items else "M"
    return special.get(name, (f"S.{ty}", f"{module}.{name}_of"))


def literal(data):
    return "[ " + ", ".join(map(str, data)) + " ]" if data else "[]"


def check_values(src, results, samples, actual):
    # Parser.parse is total, even on invalid bytes. Only observe values
    # after AnTT and Lean both accept the corresponding byte sequence.
    fields, values = [], []
    for i, (name, _, data, _) in enumerate(samples):
        ty, convert = meaning(name, results[name])
        fields.append(f"  pub sample_{i} : {ty}\n")
        values.append(f"  sample_{i} = {convert} (parse G.{name} {literal(data)});\n")
    header = (DRIVERS / "Grammar.antt").read_text()
    (src / "Lib.antt").write_text("pub mod Probe\n")
    (src / "Probe.antt").write_text(header + "\npub record Results : Type 0 where\n" + "".join(fields)
                                    + "\nabbrev pub observed : Results\nobserved = record {\n"
                                    + "".join(values) + "}\n")
    observed = evaluate(src)
    (src.parent / "lean.txt").write_text("\n".join(actual) + "\n")
    require(observed.startswith("record {") and observed.endswith("}"), "Unexpected MIR values")
    body = observed.removeprefix("record {").removesuffix("}")
    reference = re.split(r"(?:^|; )sample_(\d+) = ", body)
    require(len(reference) == 2 * len(samples) + 1 and len(samples) == len(actual),
            f"Unexpected MIR value count. See {src.parent}")
    for i, ((name, label, data, _), lean) in enumerate(zip(samples, actual)):
        index, antt = reference[2 * i + 1:2 * i + 3]
        require(index == str(i), f"Missing MIR sample {i}")
        check_value(name, label, data, antt, lean)


def check_value(name, label, data, antt, lean):
    a, b = list(tokens(antt)), list(tokens(lean))
    if name == "declaration" and a:
        # lower/specs/Declared.antt names the four declaration wrappers.
        wrappers = {"a_type": "type_definition", "an_impl": "impl",
                    "a_thread_local": "thread_local", "a_static": "static"}
        require(a[0] in wrappers, f"Unexpected AnTT declaration: {antt}")
        a[0] = wrappers[a[0]]
    require(a and a == b, f"{name} {label} {data}\nAnTT: {antt}\nLean: {lean}")


def compare():
    specs, enums = rules()
    samples = list(cases(specs, enums))
    src, values, results = drivers(specs, enums)
    (src / "Lib.antt").write_text("pub mod Probe\n")
    antt = """from Rattle.mir.specs.Internal.Sound use accepts
use Rattle.mir.specs.Internal.Shapes as S
from std.Bool use Bool
from std.List use List, [], ◌∷◌

abbrev pub observed : List Bool
observed = [
"""
    lean = (DRIVERS / "Grammar.lean").read_text()
    for i, (name, _, data, _) in enumerate(samples):
        antt += f"  accepts S.{name} {literal(data)},\n"
        if i % 10 == 0:
            lean += "\n#eval show IO Unit from do\n"
        lean += f"  observe {reader(name)} #{data}\n"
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
    accepted, decoded = [], []
    for sample, a, b in zip(samples, reference, lean_results):
        name, label, data, expected = sample
        require(a == str(expected).lower() and (b != "rejected") == expected,
                f"{name} {label} {data}: AnTT {a}, Lean {b}, expected {expected}")
        if expected:
            accepted.append(sample)
            decoded.append(b)
    check_values(values, results, accepted, decoded)
    print(f"MIR grammar: {len(samples)} acceptance checks and {len(accepted)} values matched "
          f"across {sum(map(len, enums.values()))} tags and {len(specs) - len(enums)} records.", flush=True)


if __name__ == "__main__":
    check_source()
    compare()
