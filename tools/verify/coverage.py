"""Account for named examples and private lemmas in the pinned test libraries."""
from collections import Counter
import re
from common import OUT, ROOT, SEMANTICS, check_source, module, require

TESTS = ROOT / "tests"
# Proofs about the driver, fairness or alignment. Keep these visible separately.
PROOF = {
    "Machine/Deadlock": {"root_is_top", "of_every_thread", "deadlocked", "from_memory"},
    "Machine/Run": {"possible_from", "possible"},
    "Machine/Fairness": {"pausing_forever_is_unfair"},
    "Language/Layouts": {"x86_64_aligns_by_powers"},
}

# All private examples in these modules have Lean counterparts. Reject lost
# markers, including removal of an entire file and its import.
COVERED = {
    "Denotation/Labels", "Ieee/Hardware", "Language/Enums", "Language/Floats",
    "Language/Layouts", "Language/Operators", "Language/Recorded",
    "Machine/Coroutines", "Machine/Fairness", "Machine/Programs", "Machine/SystemCalls",
    "Machine/Threads", "Memory/Blocks",
    "Trees/Asking",
}


def statements(source):
    # Match unmodified signatures with their own equation. This includes
    # statements inside parameterized sections and excludes fields/constructors.
    for match in re.finditer(r"^( *)(\w+) :(?= |$)", source, re.M):
        indent, name = match.groups()
        rest = source[source.index("\n", match.end()) + 1:]
        following = re.search(rf"^ {{0,{len(indent)}}}\S.*", rest, re.M)
        if following and following[0].startswith(indent + name + " "):
            yield name


def main():
    check_source()
    imports = set(re.findall(r"^import (Logic\.Semantics\..+)$", (TESTS / "Tests.lean").read_text(), re.M))
    cases = {}
    modules = {}
    for src in sorted(SEMANTICS.glob("*/tests/src/**/*.antt")):
        if src.name == "Lib.antt":
            continue
        name = str(module(src))
        names = list(statements(src.read_text()))
        require(len(names) == len(set(names)), f"Repeated example in {name}")
        modules[name] = names
        for case in names:
            cases[name, case] = "proof" if case in PROOF.get(name, set()) else "pending"

    require((len(modules), len(cases)) == (44, 450), "Unexpected test inventory for the pinned commit")
    for file in sorted((TESTS / "Logic/Semantics").rglob("*.lean")):
        name = str(file.relative_to(TESTS / "Logic/Semantics").with_suffix(""))
        require(name in modules, f"Unknown test module {name}")
        require("Logic.Semantics." + name.replace("/", ".") in imports, f"Import {file} from tests/Tests.lean")
        source = file.read_text()
        markers = re.findall(r"^-- (case|sample) (\S+)\n#guard\b", source, re.M)
        markers += re.findall(r"^-- (kernel) (\S+)\nexample\b", source, re.M)
        require(len(markers) == len(re.findall(r"^-- (?:case|sample|kernel) ", source, re.M)),
                f"{file}: missing #guard or kernel example after a marker")
        for kind, case in markers:
            require(cases.get((name, case)) == "pending", f"Unknown or duplicate case {name}.{case}")
            cases[name, case] = kind

    rows = ["module\tstatement\tstatus"]
    for name, names in modules.items():
        if not names:
            rows.append(f"{name}\t-\tsupport")
        rows.extend(f"{name}\t{case}\t{cases[name, case]}" for case in names)
    report = OUT / "coverage.tsv"
    report.write_text("\n".join(rows) + "\n")
    lost = [key for key, status in cases.items() if key[0] in COVERED and status == "pending"]
    require(not lost, f"Cases missing from previously covered modules: {lost}")
    counts = Counter(cases.values())
    print(f"{len(modules)} upstream modules, {len(cases)} named statements: "
          f"{counts['case']} executable cases, {counts['kernel']} kernel checks, {counts['sample']} sampled, "
          f"{counts['proof']} proof-only, {counts['pending']} pending. See {report}.")


if __name__ == "__main__":
    main()
