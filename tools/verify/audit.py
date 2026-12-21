# Local: Verification tooling for the Lean port of Rattle.
"""Inventory the pinned AnTT subset and check the corresponding Lean API and review record."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re

import logic
import provenance
from common import OUT, ROOT, SEMANTICS, UPSTREAM, check_source, module, output, require

PORT = ROOT / "Rattle/Logic/Semantics"
REVIEW = Path(__file__).with_name("reviewed.tsv")
OPERATORS = {
    "◌+ℤ◌": "add", "◌-ℤ◌": "sub", "◌*ℤ◌": "mul", "◌/ℤ◌": "div",
    "◌%ℤ◌": "rem", "◌≤ℤ◌": "LE", "◌<ℤ◌": "LT", "◌⊕◌": "sum", "◌>>=◌": "bind",
}
# Five declarations have no standalone Lean constant. Check their elaboration.
NOTATION = {
    ("Integers/Integer", "◌≥ℤ◌"): "fun a b : ℤ => a ≥ℤ b",
    ("Integers/Integer", "◌>ℤ◌"): "fun a b : ℤ => a >ℤ b",
    ("Language/Syntax", "◌⨾◌"): "fun a : Statement => a ⨾ Body.skip",
    ("Language/Options", "◌>>=◌"): "fun (x : Option Nat) (f : Nat → Option Nat) => x >>= f",
    ("Memory/Result", "◌>>◌"): "fun (x : Memory.Result Unit) (y : Memory.Result Nat) => x >> y",
}
# Restricted to the declaration syntax used by the pinned non-proof libraries.
SOURCE = re.compile(r"^( *)(?:(?:pattern|abbrev|unfoldable) )*pub (?:(data|record) )?(\S+)(?= |$)", re.M)
LEAN = re.compile(r"^ *(structure|inductive|def|abbrev) (\S+)", re.M)
KINDS = {"structure": "record", "inductive": "data", "abbrev": "def", "def": "def"}


def declarations(text):
    text = re.sub(r"--[^\n]*", "", text)
    matches = []
    record_indent = None
    for line in re.finditer(r"(?m)^ *(?=\S)", text):
        if record_indent is not None and len(line[0]) > record_indent:
            continue
        record_indent = None
        match = SOURCE.match(text, line.start())
        if match:
            matches.append(match)
            if match[2] == "record":
                record_indent = len(match[1])
    for i, match in enumerate(matches):
        indent, kind, name = match.groups()
        if name in ("from", "mod", "use"):
            continue
        end = matches[i+1].start() if i+1 < len(matches) else len(text)
        body = text[match.end():end]
        members = []
        equations = 0
        if kind:
            field = r"^" + indent + r"  (?:pub )?([\w«» ≺]+) :"
            for names in re.findall(field, body, re.M):
                members.extend(n.strip("«»") for n in names.split())
        else:
            lhs = re.escape(name) + r" " if not name.startswith("◌") else r"\S.*? ="
            equations = len(re.findall("^" + indent + lhs, body, re.M))
            require(equations, f"Unrecognized equation form for {name}")
        yield name, kind or "def", members, equations


def lean_equations(lean):
    """Count outer equation clauses at the declaration's own indentation level."""
    lines = lean.splitlines()
    result = {}
    for i, line in enumerate(lines):
        match = LEAN.match(line)
        if not match or KINDS[match[1]] != "def":
            continue
        indent = len(line) - len(line.lstrip())
        count = 0
        for body in lines[i + 1:]:
            if body.strip() and len(body) - len(body.lstrip()) <= indent:
                break
            if body.startswith(" " * (indent + 2) + "| "):
                count += 1
        result[match[2].strip("«»")] = count or 1
    return result


def check_members(commands, dest, kind, members):
    field = kind == "record"
    commands.extend(f"#check {dest}.{m}" for m in members)
    ids = ", ".join(f'`{m}' if field else f'`{dest}.{m}' for m in members)
    commands.append(f"run_cmd checkMembers `{dest} {str(field).lower()} #[{ids}]")


def inventory(path, commands, counts):
    rel = module(path)
    file = PORT / rel.with_suffix(".lean")
    source, lean = path.read_text(), file.read_text()
    require(str(path.relative_to(UPSTREAM)) in lean, f"{file}: missing source attribution")
    if rel.name == "Lib":
        exported = [n for n in re.findall(r"^pub mod (\w+)", source, re.M) if n != "Proofs"]
        imports = re.findall(r"^public import (\S+)", lean, re.M)
        expected = [f"Rattle.Logic.Semantics.{rel.parent}.{n}" for n in exported]
        require(imports == expected, f"{rel}: expected public imports {expected}, found {imports}")
    namespace = "Rattle." + ("Trees.Encoding" if str(rel) == "Trees/Tree/Encoding" else rel.parts[0])
    actual = [(n.strip("«»"), KINDS[k]) for k, n in LEAN.findall(lean)]
    clauses = lean_equations(lean)
    expected = []
    for raw, kind, members, equations in declarations(source):
        counts[kind] += 1
        counts["equations"] += equations
        probe = NOTATION.get((str(rel), raw))
        lean_count = ""
        if probe:
            commands.append(f"#check {probe}")
            dest = probe
        else:
            name = OPERATORS.get(raw, raw)
            expected.append((name, kind))
            dest = namespace + "." + name
            commands.append(f"#check {dest}")
            if kind == "def":
                lean_count = clauses.get(name)
                # Lean splits the non-store wildcard into its five constructors.
                split = (str(rel), name) == ("Machine/World", "atomic_answer")
                require(lean_count == equations + (4 if split else 0),
                        f"{rel}.{name}: {equations} AnTT equations, {lean_count} Lean clauses")
            else:
                field = kind == "record"
                counts["fields" if field else "constructors"] += len(members)
                check_members(commands, dest, kind, members)
        yield f"{rel}\t{kind}\t{raw}\t{dest}\t{equations}\t{lean_count}\t{' '.join(members)}"
    if Counter(expected) != Counter(actual):
        raise SystemExit(f"{rel}: missing {Counter(expected)-Counter(actual)}, extra {Counter(actual)-Counter(expected)}")


def main():
    check_source("LICENSE", "NOTICE")
    print(f"Provenance: {provenance.audit()}. See {OUT / 'provenance.tsv'}.")
    sources = sorted(p for p in SEMANTICS.glob("*/src/**/*.antt")
                     if "Proofs" not in p.parts and p.stem != "Proofs")
    expected = {PORT / module(p).with_suffix(".lean") for p in sources}
    actual = set(PORT.rglob("*.lean"))
    require(expected == actual, f"Missing modules {expected-actual}, extra modules {actual-expected}")
    commands = ['''import Lean
import Rattle
open Lean Rattle Rattle.Integers Rattle.Language

-- Check the five notation equations against the reductions in the source.
example (a b : ℤ) : (a ≥ℤ b) = (b ≤ℤ a) := rfl
example (a b : ℤ) : (a >ℤ b) = (b <ℤ a) := rfl
example (s : Statement) (rest : Body) : (s ⨾ rest) = Body.seq s rest := rfl
example {A B : Type} (x : Option A) (f : A → Option B) :
    (x >>= f) = Rattle.Language.bind x f := by cases x <;> rfl
example {B : Type} (x : Memory.Result Unit) (y : Memory.Result B) :
    (x >> y) = (x >>= fun _ => y) := rfl

def checkMembers (n : Name) (recordType : Bool) (expected : Array Name) :
    Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let some (.inductInfo info) := env.find? n | throwError "expected inductive {n}"
  let actual := if recordType then getStructureFields env n else info.ctors.toArray
  unless actual == expected do throwError "{n}: expected {expected}, got {actual}"
''']
    counts = Counter()
    rows = ["module\tkind\tAnTT\tLean\tequations\tLean clauses\tmembers"]
    reviewed = []
    for path in sources:
        rel = module(path)
        rows.extend(inventory(path, commands, counts))
        # The source commit fixes one side of the review. Keep the entire Lean text,
        # including indentation, imports, notation and instances, under review.
        text = (PORT / rel.with_suffix(".lean")).read_bytes()
        reviewed.append(f"{rel}\t{sha256(text).hexdigest()}")
    for file in [ROOT / "Rattle.lean", *sorted((ROOT / "Rattle/AnTT").rglob("*.lean"))]:
        reviewed.append(f"{file.relative_to(ROOT)}\t{sha256(file.read_bytes()).hexdigest()}")
    (OUT / "definitions.tsv").write_text("\n".join(rows) + "\n")
    candidate = OUT / REVIEW.name
    candidate.write_text("\n".join(reviewed) + "\n")
    scope = logic.inventory(commands)
    interfaces = logic.interfaces(commands, declarations, check_members)
    rules = logic.rules(commands, declarations, check_members)
    probe = OUT / "CheckPort.lean"
    probe.write_text("\n".join(commands) + "\n")
    (OUT / "api.log").write_text(output("lake", "env", "lean", probe))
    require(REVIEW.exists(), f"Missing review record {REVIEW}")
    changed = set(reviewed) ^ set(REVIEW.read_text().splitlines())
    modules = sorted({row.split("\t")[0] for row in changed})
    require(not modules, f"Review changed modules {modules} against the pinned source. Compare {REVIEW} with {candidate}.")
    print(f"{len(sources)} modules, {len(rows)-1} declarations, {counts['equations']} equations, "
          f"{counts['constructors']} constructors, {counts['fields']} fields. See {OUT / 'definitions.tsv'}.")
    print(f"Logic inventory: {scope}. See {OUT / 'logic.tsv'}.")
    print(f"Logic API: {interfaces}. See {OUT / 'logic-api.tsv'}.")
    print(f"Typing rules: {rules}. See {OUT / 'logic-rules.tsv'}.")


if __name__ == "__main__":
    main()
