# Local: Verification tooling for the Lean port of Rattle.
"""Supply the type declarations that the self-hosted compiler normally generates.

Only the carrier types are missing from the checkout. Recover their parameters
from the upstream Types aliases and their fields from Grammar's parser types.
The parser and the functions interpreting these types run unchanged in AnTT.
"""
import re
import shutil

from common import require


def members(specs, qualified, kind):
    # Independently check the compiler's tag order and record labels.
    module, ty = qualified.split("-")
    source = (specs.parent / f"src/{module}.rt").read_text()
    body = re.findall(rf"^pub {kind} {ty}(?:<'a>)? {{\n(.*?)^}}", source, re.M | re.S)
    require(len(body) == 1, f"Missing MIR {kind} {ty}")
    pattern = r"^    (\w+)" if kind == "enum" else r"^    pub (\w+):"
    return re.findall(pattern, body[0], re.M)


def install(specs, mir, types, rules, enums):
    grammar = (specs / "Internal/Grammar.antt").read_text()
    results = dict(re.findall(r"unfoldable pub (\w+) : Parser (\w+)", grammar))
    # Direct imports for simple types, aliases applying Held parameters for the rest.
    names = {ty: source for source, ty in re.findall(r"(\w+-\w+) as (\w+)", grammar)}
    params = {}
    modules = ["Body", "List", "OperatorSystemCall", "ConstantConstants", "ConstantRepeated"]
    for path, ty in re.findall(r"from Rattle\.mir\.specs\.Types\.([\w.]+) use (\w+)", grammar):
        modules.append(path)
        alias = (specs / "Types" / (path.replace(".", "/") + ".antt")).read_text()
        names[ty] = re.search(r"= types\.(\w+-\w+)", alias)[1]
        params[ty] = re.findall(r"use (\w+) as Held\d+", alias)
    for module in modules:
        relative = "Types/" + module.replace(".", "/") + ".antt"
        (mir / relative).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(specs / relative, mir / relative)
    children = sorted({name.split(".")[0] for name in modules})
    (mir / "Types.antt").write_text("".join(f"pub mod {name}\n" for name in children))
    for name in ("Items", "Rvalues"):
        shutil.copyfile(specs / f"Types/{name}.antt", mir / f"Types/{name}.antt")

    fields = {"bool": "Boolean", "counted_bytes": "SystemCall", "i64": "ℤ",
              "u32": "ℕ", "u64": "ℕ", "u128": "ℕ", "pair u64 u64": "(ℕ × ℕ)"}
    source = """from Prim.Native.Nat use ℕ
from RattleIntegers.Integer use ℤ
from std.Bool use Bool as Boolean
from std.Option use Option
"""

    def field_type(parser):
        if parser.startswith("("):
            parser = parser[1:-1]
        outer, _, inner = parser.partition(" ")
        if outer in ("list", "option"):
            return f"{outer.title()} ({field_type(inner)})"
        return fields[parser]

    for name, ty in results.items():
        args = params.get(ty, [])
        binders = "".join(f" ({arg} : Type 0{' → Type 0' if arg == 'List' else ''})" for arg in args)
        result = " ".join([names[ty], *args])
        fields[name] = result
        kind = "data" if name in enums else "record"
        source += f"\npub {kind} {names[ty]}{binders} : Type 0 where\n"
        if name in enums:
            tags = [ctor.strip("«»") for ctor, _ in enums[name]]
            require(tags == members(specs, names[ty], "enum"), f"Tag order mismatch for {name}")
        for ctor, parsers in rules[name]:
            fields["raw"] = {"Aggregate": "Constants", "Repeat": "Repeated"}.get(ctor, "Body")
            arguments = [field_type(p) for p in parsers]
            if name in enums:
                source += f"  {ctor} : " + " → ".join([*arguments, result]) + "\n"
            else:
                body = grammar.split(f"\n{name} = do", 1)[1].split("return", 1)[0]
                labels = re.findall(r"(\w+)' ←", body)
                require(len(labels) == len(arguments) and labels == members(specs, names[ty], "struct"),
                        f"Field order mismatch for {name}")
                for label, arg in zip(labels, arguments):
                    source += f"  pub {label} : {arg}\n"
    (types / "Lib.antt").write_text(source)
    return results
