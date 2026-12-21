# Local: Verification tooling for the Lean port of Rattle.
"""Compare the equations in the pinned AnTT subset with their Lean counterparts.

This is a source comparison. Keep application grouping and clause order visible.
The grammar here is deliberately limited to the forms in the pinned modules.
"""
from collections import Counter
from dataclasses import dataclass
from pathlib import Path
import re

from audit import LEAN, NOTATION, OPERATORS, PORT, SOURCE, declarations
from common import OUT, SEMANTICS, check_source, module, require


@dataclass
class Equation:
    patterns: list[str]
    body: str


def spaced(text):
    return " ".join(text.split())


def split_outer(text, sep):
    """Split patterns at top-level whitespace (AnTT) or commas (Lean)."""
    depth = start = 0
    pieces = []
    for i, ch in enumerate(text + sep):
        if ch in "([{⟨":
            depth += 1
        if ch in ")]}⟩":
            depth -= 1
        if depth == 0 and ch == sep:
            part = text[start:i].strip()
            if part:
                pieces.append(part)
            start = i + 1
    require(depth == 0, f"Unbalanced patterns: {text}")
    return pieces


def binders(header):
    """Leading explicit parameters are also patterns of each equation."""
    names = []
    for part in split_outer(spaced(header), " "):
        if part.startswith("{"):
            continue
        if not part.startswith("("):
            break
        names.extend(part[1:].split(":")[0].split())
    return names


def lines_of(text):
    return [line for raw in text.splitlines() if (line := raw.split("--", 1)[0].rstrip())]


def antt_equations(text, names):
    lines = lines_of(text)
    result, scopes = {}, {}
    sections = []
    record = None
    for i, line in enumerate(lines):
        indent = len(line) - len(line.lstrip())
        if record is not None and indent > record:
            continue
        record = None
        while sections and sections[-1][0] >= indent:
            sections.pop()
        section = re.fullmatch(r"mod _ (.+) where", line.lstrip())
        if section:
            sections.append((indent, i, binders(section[1])))
        match = SOURCE.match(line)
        if match and match[2] == "record":
            record = indent
        if not match or match[2] or match[3] not in names:
            continue
        name = match[3]
        equations = []
        params = [p for _, _, group in sections for p in group]
        op = name.strip("◌") if name.startswith("◌") else None
        for body in lines[i + 1:]:
            if body.startswith(" " * (indent + 1)) or body.lstrip().startswith(("]", "}", ")")):
                if equations:
                    equations[-1] += " " + body.strip()
                continue
            if not body.startswith(" " * indent):
                break
            if op and f" {op} " in body and " =" in body:
                equations.append(body.strip())
            elif body.startswith(" " * indent + name + " "):
                equations.append(body[indent + len(name):].strip())
            else:
                break
        clauses = []
        for eq in equations:
            eq = re.sub(r"ptr record \{ address = (\w+); provenance = ([\w ]+) \}", r"ptr ⟨\1, \2⟩", eq)
            sides = re.split(r"(?:^| )= ", spaced(eq), maxsplit=1)
            require(len(sides) == 2, f"Expected equation for {name}: {eq}")
            lhs, rhs = sides
            args = lhs.split(f" {op} ") if op else split_outer(lhs, " ")
            clauses.append(Equation(params + args, rhs))
        require(len(clauses) == names[name], f"{name}: extracted {len(clauses)} of {names[name]} equations")
        require(name not in result, f"Duplicate {name}")
        result[name] = clauses
        if params:
            scopes[name] = sections.copy()
    require(set(result) == set(names), f"Missing equations for {set(names) - set(result)}")
    return result, scopes


def lean_equations(text):
    lines = lines_of(text)
    result = {}
    for i, line in enumerate(lines):
        match = LEAN.match(line)
        if not match or match[1] not in ("def", "abbrev"):
            continue
        name = match[2].strip("«»")
        indent = len(line) - len(line.lstrip())
        head = line[match.end():]
        clauses = []
        for body in lines[i + 1:]:
            if not body.startswith(" " * (indent + 1)):
                break
            if body.startswith(" " * (indent + 2) + "| ") and ":=" not in head:
                clauses.append(body.strip()[2:])
            elif clauses:
                clauses[-1] += " " + body.strip()
            else:
                head += " " + body.strip()
        header, assign, value = head.partition(":=")
        params = binders(header)
        eqs = []
        if assign:
            eqs.append(Equation(params, spaced(value)))
        for clause in clauses:
            lhs, arrow, rhs = spaced(clause).partition(" => ")
            require(arrow, f"Expected Lean equation for {name}: {clause}")
            eqs.append(Equation(params + split_outer(lhs, ","), rhs))
        require(eqs and name not in result, f"Missing or duplicate Lean equations for {name}")
        result[name] = eqs
    return result


def eliminators(text):
    """Rewrite the innermost AnTT eliminator first, balancing nested lists."""
    while found := list(re.finditer(r"\belim ", text)):
        start = found[-1].start()
        pos = text.index("[", start)
        expr = text[start + 4:pos].strip()
        depth = 1
        end = pos + 1
        while end < len(text) and depth:
            depth += (text[end] == "[") - (text[end] == "]")
            end += 1
        require(depth == 0, f"Unclosed elim in {text}")
        arms = text[pos + 1:end - 1].strip()
        if not arms.startswith("|"):
            arms = "| " + arms
        head = f"match {expr} with" if expr else "fun"
        text = f"{text[:start]}({head} {arms}){text[end:]}"
    return text


def spelling(text, lean):
    # Constructor and namespace qualification differs. Keep projections on
    # local type parameters (e.g. E.Operation and F.Operation) distinct.
    text = text.replace("«", "").replace("»", "")
    if lean:
        text = text.replace("⊕ₛ", "SIGNATURE_SUM").replace("⊕", "⊎")
        text = re.sub(r"\.(1|2)\b", lambda m: "." + str(int(m[1]) - 1), text)
        for a, b in [("Nat.succ", "suc"), ("Empty.elim", "absurd"), ("Empty", "⊥"),
                     ("Nat.land", "bit_and"), ("Nat.lor", "bit_or"), ("Nat.xor", "bit_xor"),
                     ("Sum.elim", "⊎_elim"), ("List.getD", "get_or"), ("()", "tt")]:
            text = text.replace(a, b)
        text = re.sub(r"(?<![\w.])\.(?=[a-zω])", "", text)
        text = re.sub(r"\b([a-z]\w*(?:\.\w+)*)\[([^\[\]]+)\]\?", r"get_elem? \1 \2", text)
    else:
        text = text.replace("⊕", "SIGNATURE_SUM").replace("ℕ", "Nat").replace("∷", "::")
        text = text.replace("Type 0", "Type").replace("Unit {0}", "Unit")
    text = re.sub(r"\b(?:(?:[A-Z]\w+|ℤ|M)\.)+(?=\w)", "", text)
    text = re.sub(r"\bzero\b", "0", text)
    return text.replace("(Unit)", "Unit")


def tokens(text):
    return " ".join(re.findall(r"\w+[?']*|>>=|>>|=>|:=|&&|\|\||::|\+\+|\S", text))


def normalize_body(body, lean, scopes, rel):
    text = spelling(body, lean)
    if lean:
        text = text.replace("(E := Op SIGNATURE_SUM Call)", "").replace("β :=", "B :=")
        text = text.replace("_root_.eq", "eq")
    else:
        text = re.sub(r"λ ([^.]+)\. ", r"fun \1 => ", text)
        text = re.sub(r"\brecord (\([^()]+\)|[\w.]+) \{", r"{ \1 with", text)
        text = text.replace("record {", "{").replace("↦", "=>")
        text = text.replace("; }", " }").replace(";", ",").replace(" in ", "; ")
        text = re.sub(r"\b(\w+) ←", r"let \1 ←", text)
        text = re.sub(r"\{([ABC]) = ([^}]+)\}", r"(\1 := \2)", text)
        text = text.replace(" = ", " := ").replace("≡", "=")
        text = re.sub(r" as \(fun _ => (Result History|Option Value|Option \(List Value\))\)", "", text)
        text = eliminators(text)
        text = text.replace("record (int_layout target (bits_type format)) {",
                            "{ int_layout target (bits_type format) with")
        text = text.replace("read_pointee target, any_pointer", "read_pointee target; any_pointer")
        text = text.replace("are_powers := (3, 4, refl, refl)", "are_powers := ⟨3, 4, rfl, rfl⟩")
    text = tokens(text)
    if lean:
        for name, args in scopes.items():
            call = name + " " + " ".join(args)
            text = text.replace("( " + call + " )", name)
            text = re.sub(r"(?<![.\w])" + re.escape(call) + r"(?= |$)", name, text)
        text = re.sub(r"(\([^()]+\)) \[ (\w+) \] \?", r"get_elem? \1 \2", text)
        text = re.sub(r"fun i => (get_elem\? \w+(?: \. \w+)*) i\b", r"\1", text)
        text = text.replace("( ( done fun _ => uninit ) : Result Bytes )", "( done fun _ => uninit )")
        if rel in ("Integers/Integer", "Trees/Node"):
            text = re.sub(r"\b([mn]) \+ 1\b", r"suc \1", text)
            text = re.sub(r"\( (suc [mn]) \) (?=[*/%])", r"\1 ", text)
            text = re.sub(r"([*/%]) \( (suc [mn]) \)", r"\1 \2", text)
    else:
        # Only remove grouping around this complete record argument.
        if rel == "Memory/Memory":
            update = "{ block with contents := overwrite ( range pointer . address size ) bytes block . contents }"
            text = text.replace(f"( {update} )", update)
        if rel == "Denotation/Vectors" and "ty" not in text.split()[3:]:
            text = text.replace("build fun ty count lane =>", "build fun _ count lane =>")
        if rel == "Trees/Tree":
            text = text.replace("{ raw := raw }", "⟨ raw ⟩").replace("( fun u => u )", "id")
            text = text.replace("( fun ( t : Tree E A ) => t . raw )", "raw")
            text = text.replace("( out _ _ t . raw )", "t . raw . out")
            text = text.replace("hold _ _", "hold").replace("corec _ _", "corec")
        if rel == "Trees/Node":
            text = text.replace(" , Answer :=", " Answer :=")
    text = text.replace("native . get_or", "get_or")
    return re.sub(r"\( (get_elem\? (?:\w+(?: \. \w+)*|\( [^()]+\)) \w+) \)", r"\1", text)


def normalize(eq, lean, scopes, rel):
    args = []
    for pat in eq.patterns:
        text = spelling(pat, lean)
        if text.startswith("(") and text.endswith(")"):
            text = text[1:-1]
        text = re.sub(r"^(\w+) ⨾ (\w+)$", r"seq \1 \2", text)
        if text.startswith("⟨") and text.endswith("⟩"):
            text = text[1:-1]
        args.append(re.sub(r"^(\w+) \+ 1$", r"suc \1", tokens(text)))
    body = normalize_body(eq.body, lean, scopes, rel)
    if lean and rel == "Trees/Tree/Encoding" and body.startswith("⟨") and body.endswith("⟩"):
        body = "(" + body[1:-1] + ")"
    return args, body


def shared_parameters(name, scopes):
    """Only a common enclosing section can supply arguments implicitly."""
    shared = {}
    for callee, sections in scopes.items():
        args = []
        for left, right in zip(scopes.get(name, []), sections):
            if left[1] != right[1]:
                break
            args.extend(left[2])
        if args:
            shared[callee] = args
    return shared


def align_unused(source, lean, reserved):
    """An ignored binder can be anonymous in Lean. Never erase a constructor."""
    patterns, rhs = source
    actual, _ = lean
    if len(patterns) != len(actual):
        return lean
    aligned = []
    for old, new in zip(patterns, actual):
        before, after = old.split(), new.split()
        if len(before) == len(after):
            for i, (a, b) in enumerate(zip(before, after)):
                if (b in ("_", "_" + a) and a.isidentifier() and a not in reserved
                        and a not in rhs.split()):
                    after[i] = a
        aligned.append(" ".join(after))
    return aligned, lean[1]


# These source equations have no named Lean definition. The corresponding
# reduction checks live in the audit's generated Lean probe.
NOTATION_BODIES = {
    ("Integers/Integer", "◌≥ℤ◌"): (["a", "b"], "b ≤ ℤ a"),
    ("Integers/Integer", "◌>ℤ◌"): (["a", "b"], "b < ℤ a"),
    ("Language/Syntax", "◌⨾◌"): (["first", "rest"], "seq first rest"),
    ("Language/Options", "◌>>=◌"): (["option", "f"], "bind option f"),
    ("Memory/Result", "◌>>◌"): (["first", "second"], "first >>= fun _ => second"),
}


def atomic_clauses(clauses):
    """The dependent return type requires all five non-store cases in Lean."""
    expected = ["atomic_load", "swap _", "compare_exchange _ _", "update _", "update_if _ _"]
    require(len(clauses) == 6, "Expected six atomic_answer clauses")
    for (args, body), pattern in zip(clauses[1:], expected):
        require(args == [pattern, "old"] and body == "old",
                f"atomic_answer: expected {pattern}, old => old, found {args} => {body}")
    return [clauses[0], (["_", "old"], "old")]


def compare_module(rel, source, lean, reserved):
    names = {n: count for n, k, _, count in declarations(source) if k == "def"}
    antt, scopes = antt_equations(source, names)
    port = lean_equations(lean)
    for name, equations in antt.items():
        if (rel, name) in NOTATION:
            clauses = [NOTATION_BODIES[rel, name]]
        else:
            dest = OPERATORS.get(name, name)
            require(dest in port, f"{rel}.{name}: missing Lean definition {dest}")
            active = shared_parameters(name, scopes)
            clauses = [normalize(eq, True, active, rel) for eq in port.pop(dest)]
            if (rel, name) == ("Machine/World", "atomic_answer"):
                clauses = atomic_clauses(clauses)
        require(len(clauses) == len(equations), f"{rel}.{name}: mismatched clause counts")
        for i, (equation, actual) in enumerate(zip(equations, clauses), 1):
            source_eq = normalize(equation, False, {}, rel)
            yield f"{rel}.{name}.{i}", source_eq, align_unused(source_eq, actual, reserved)
    require(not port, f"{rel}: extra Lean definitions {list(port)}")


def comparisons():
    sources = {module(path): path.read_text() for path in sorted(SEMANTICS.glob("*/src/**/*.antt"))
               if "Proofs" not in path.parts and path.stem != "Proofs"}
    reserved = {"some", "none", "inl", "inr", "suc", "true", "false", "tt", "yes", "no"}
    for text in sources.values():
        for _, kind, members, _ in declarations(text):
            if kind == "data":
                reserved.update(members)
    for rel, text in sources.items():
        lean = (PORT / rel.with_suffix(".lean")).read_text()
        yield from compare_module(str(rel), text, lean, reserved)


def display(equation):
    args, rhs = equation
    return f"({', '.join(args)}) => {rhs}"


def reviewed_pairs(path):
    pairs = {}
    for line in path.read_text().splitlines()[1:]:
        key, reason, source, lean = line.split("\t")
        require(key not in pairs and reason and source != lean, f"Invalid review: {line}")
        pairs[key] = (source, lean)
    return pairs


def check_equations(rows, reviewed, report):
    results = ["equation\tstatus\tAnTT\tLean"]
    counts = Counter()
    failures = []
    seen = set()
    for key, a, b in rows:
        require(key not in seen, f"Duplicate equation {key}")
        seen.add(key)
        module_name, name, _ = key.rsplit(".", 2)
        left, right = display(a), display(b)
        if a == b and key not in reviewed:
            status = "notation" if (module_name, name) in NOTATION else "matched"
        elif (left, right) == reviewed.get(key):
            status = "reviewed"
        else:
            status = "mismatch"
            failures.append(f"{key}\nAnTT: {left}\nLean: {right}")
        counts[status] += 1
        results.append(f"{key}\t{status}\t{left}\t{right}")
    report.write_text("\n".join(results) + "\n")
    require(not failures, f"Body differences in {report}\n" + "\n".join(failures[:5]))
    require(not reviewed.keys() - seen, f"Stale equation reviews: {reviewed.keys() - seen}")
    return counts


def main():
    check_source()
    report = OUT / "bodies.tsv"
    reviewed = reviewed_pairs(Path(__file__).with_name("translations.tsv"))
    counts = check_equations(comparisons(), reviewed, report)
    require(sum(counts.values()) == 1289 and counts["notation"] == len(NOTATION),
            f"Incomplete equation comparison: {counts}")
    print(f"Normalized equations: {counts['matched']} matched, {counts['notation']} notation, "
          f"{counts['reviewed']} reviewed pairs. See {report}.")


if __name__ == "__main__":
    main()
