# Local: Combined Rattle judgment coverage and external obligations.
"""Join the caller-only replay with the original closed dependency scan."""

import argparse
import csv
import json
import subprocess
from collections import Counter
from pathlib import Path

# A single dispatcher can have hundreds of call sites with several origin paths each.
csv.field_size_limit(16 * 1024 * 1024)

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / "build"


def report(path):
    with path.open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    index = {(row["capture"], row["index"]): row for row in rows}
    if len(index) != len(rows):
        raise SystemExit(f"Duplicate identity in {path}")
    return index


def paired(row):
    return row["typed"] == "true" and (
        row["borrow"] == "true" or "outlivesResult=" in row["detail"]
    )


def check_input_guards(key, detail):
    """Every reported dependency must name a selector on the same input component."""
    if "inputGuards=" not in detail:
        if "inputExclusions=" in detail or "inputCaptures=" in detail:
            raise SystemExit(f"Missing field guard for {key}")
        return
    if "inputDomains=" not in detail:
        raise SystemExit(f"Missing selector domain for {key}")
    decoder = json.JSONDecoder()
    domains, _ = decoder.raw_decode(detail.split("inputDomains=", 1)[1])
    guards, _ = decoder.raw_decode(detail.split("inputGuards=", 1)[1])
    if not guards:
        raise SystemExit(f"Empty field guard for {key}")
    for guard in guards:
        matches = [d for d in domains if d["arg"] == guard["arg"] and d["path"] == guard["path"]
                   and d["offset"] == guard["selectorOffset"]]
        if (len(matches) != 1 or not guard["states"] or not guard["ty"] or guard["tag"] < 0
                or not set(guard["states"]).issubset(matches[0]["values"])):
            raise SystemExit(f"Inconsistent selector and payload for {key}")
    if "inputCaptures=" in detail:
        from replay_rust_corpus import input_captures, input_table
        input_captures(detail)
        for field in input_table(detail, "inputCaptures="):
            if not any(all(g[k] == field[k] for k in ("arg", "path", "offset")) and
                       g["tag"] == field["trail"][0][0] for g in guards):
                raise SystemExit(f"Unmatched guarded capture for {key}")
    if "inputExclusions=" in detail:
        from replay_rust_corpus import input_exclusions, input_table
        input_exclusions(detail)  # Validate the same representations as the proof generator.
        for field in input_table(detail, "inputExclusions="):
            if "flags=" not in detail or not any(
                    all(g[k] == field[k] for k in ("arg", "path", "offset")) and
                    g["tag"] == field["trail"][0][0] for g in guards):
                raise SystemExit(f"Unmatched guarded field exclusion for {key}")


def sample_rows(callers):
    """Require a checked caller for every identity in the pinned risk sample."""
    with (ROOT / "tests/rust/judgments.tsv").open() as source:
        keys = [(row["capture"] + ".json", row["index"])
                for row in csv.DictReader(source, delimiter="\t")]
    if len(keys) != 61 or len(set(keys)) != len(keys):
        raise SystemExit("The pinned risk sample must contain 61 distinct bodies")
    missing = [key for key in keys if key not in callers or not paired(callers[key])
               or "pending=" in callers[key]["detail"]]
    if missing:
        raise SystemExit(f"Missing caller judgments in the risk sample {missing}")
    return [callers[key] for key in keys]


# The pinned compiler accepts these main functions despite their use of
# a reference after its owner is dropped. Helpers in the same captures
# have separate judgments and can still succeed under their contracts.
EXPIRED = {
    ("2261.json", "6"): "implied-bounds/dyn-erasure-no-tait.rs",
    ("2262.json", "4"): "implied-bounds/dyn-erasure-tait.rs",
    ("2278.json", "4"): "implied-bounds/implied-bounds-on-trait-hierarchy-2.rs",
}


def check_expectations(corpus, closed, callers):
    with (corpus / "cases.jsonl").open() as source:
        cases = {Path(case["capture"]).name: case for line in source
                 if (case := json.loads(line)).get("compilerAccepted") and case.get("capture")}
    groups = Counter()
    successes = Counter()
    for key, row in callers.items():
        case = cases[key[0]]
        label = case["expected"]
        groups[label] += 1
        successes[label] += paired(closed[key]) or paired(row)
    for label in sorted(groups):
        print(f"Manifest {label}\t{successes[label]}/{groups[label]} pairs")
    if groups != Counter({"pass": 6990, "known-bug": 34, "fail": 3}):
        raise SystemExit("Corpus expectation groups changed")

    for key, expected in EXPIRED.items():
        capture, index = key
        case = cases[capture]
        if (case["expected"] != "known-bug" or case["case"] != expected
                or case["scan"]["bodies"][int(index)]["name"] != "main"):
            raise SystemExit(f"Lifetime regression identity changed at {key}")
        for scan in (closed, callers):
            if paired(scan[key]) or scan[key]["borrow"] == "true":
                raise SystemExit(f"Expired reference accepted at {key}")
        row = callers[key]
        if (row["typed"] != "true" or row["borrow"] != "false" or "pending=" in row["detail"]):
            raise SystemExit(f"Lifetime regression did not reach both judgments at {key}")
        print(f"Expired reference\t{capture}\t{index}\t{expected}")


def compare(closed, callers):
    if len(closed) != 7027 or closed.keys() != callers.keys():
        raise SystemExit("Caller scan and checked corpus identities differ")
    sample = sample_rows(callers)
    bounds = sum("outlivesResult=" in row["detail"] for row in sample)
    print(f"Risk sample with caller contracts\t{len(sample)} pairs, {bounds} with lifetime bounds")
    additional = []
    counts = Counter()
    for key, row in callers.items():
        imports = json.loads(row["imports"])
        counts["lowered"] += row["stage"] in ("ok", "generic")
        counts["pending"] += "pending=" in row["detail"]
        if paired(closed[key]):
            counts["closed"] += 1
        elif paired(row):
            if "pending=" in row["detail"]:
                raise SystemExit(f"Unresolved effect in paired caller {key}")
            counts["additional"] += 1
            counts["with imports"] += bool(imports)
            counts["representations"] += bool(json.loads(row["representations"]))
            counts["calls"] += any("name" in decl for decl in imports)
            counts["callback arguments"] += sum("callbackArgument" in decl for decl in imports)
            counts["callback inputs"] += sum("callbackInput" in decl for decl in imports)
            counts["callback fields"] += sum("callbackField" in decl for decl in imports)
            counts["callback results"] += sum("callbackResult" in decl for decl in imports)
            counts["callback cells"] += sum("callbackCells" in decl for decl in imports)
            counts["constants"] += any("storageSlot" in decl for decl in imports)
            counts["result tag families"] += any("resultTags" in decl for decl in imports)
            counts["constant tag sites"] += sum("constantTags" in decl for decl in imports)
            counts["protected bytes"] += sum("protectedByte" in decl for decl in imports)
            counts["result providers"] += any(decl.get("throughResult") is True for decl in imports)
            counts["allocator drops"] += sum("allocatorDrop" in decl for decl in imports)
            counts["fixed inputs"] += "fixedInputs=" in row["detail"]
            counts["input limits"] += "inputLimits=" in row["detail"]
            counts["address bindings"] += any("addressBinding" in decl for decl in imports)
            counts["exact bytes"] += sum("exactByte" in decl for decl in imports)
            counts["exact words"] += sum("exactUsize" in decl for decl in imports)
            counts["input regions"] += sum("regionInput" in decl for decl in imports)
            counts["header regions"] += sum("regionHeader" in decl for decl in imports)
            counts["exposure"] += sum(decl.get("primitive") == "exposeProvenance" for decl in imports)
            counts["indirect regions"] += sum("regionCell" in decl for decl in imports)
            counts["reference slots"] += sum("referenceSlot" in decl for decl in imports)
            counts["normal guards"] += sum("normalGuard" in decl for decl in imports)
            counts["parent reads"] += sum("parentLocal" in decl for decl in imports)
            counts["named targets"] += sum("ownerPayload" in decl for decl in imports)
            counts["writable targets"] += sum(decl.get("targetExclusive") is True for decl in imports)
            counts["result regions"] += sum("regionResult" in decl for decl in imports)
            counts["nonzero cells"] += "nonzeroCells=" in row["detail"]
            counts["argument words"] += "inputWords=" in row["detail"]
            counts["element cases"] += "elementCases=" in row["detail"]
            counts["element reads"] += sum(decl.get("elementAccess") == "read" for decl in imports)
            counts["element writes"] += sum(decl.get("elementAccess") == "exclusive" for decl in imports)
            counts["nullary results"] += any("nullaryResult" in decl for decl in imports)
            counts["writable cells"] += any("writableCell" in decl for decl in imports)
            counts["exclusive cells"] += any("exclusiveCell" in decl for decl in imports)
            counts["exclusive results"] += any("exclusiveResult" in decl for decl in imports)
            counts["empty referents"] += "emptyReferents=" in row["detail"]
            counts["input domains"] += "inputDomains=" in row["detail"]
            check_input_guards(key, row["detail"])
            counts["input guards"] += "inputGuards=" in row["detail"]
            counts["input exclusions"] += "inputExclusions=" in row["detail"]
            counts["input variants"] += "inputVariants=" in row["detail"]
            counts["input slots"] += "inputSlots=" in row["detail"]
            counts["input links"] += "inputLinks=" in row["detail"]
            counts["owner fields"] += "ownerFields=" in row["detail"]
            counts["shared cells"] += any("sharedCell" in decl for decl in imports)
            counts["shared fields"] += any("sharedFields" in decl for decl in imports)
            counts["exclusive fields"] += any("exclusiveFields" in decl for decl in imports)
            counts["thread locals"] += any("threadLocal" in decl for decl in imports)
            counts["owner releases"] += any("releaseOwner" in decl for decl in imports)
            if "headerReleases=" in row["detail"]:
                sites = json.loads(row["detail"].split("headerReleases=")[1].split()[0])
                counts["header releases"] += len(sites)
            counts["drop witnesses"] += any("dropTrait" in decl for decl in imports)
            counts["tables"] += any("trait" in decl for decl in imports)
            counts["store bounds"] += any("storeBound" in decl for decl in imports)
            counts["lasting loans"] += sum("lastingLoan" in decl for decl in imports)
            counts["with bounds"] += "outlivesResult=" in row["detail"]
            effects = json.loads(row["effects"])
            counts["with effects"] += bool(effects)
            counts["effect sites"] += len(effects)
            counts["static results"] += sum(bool(e["statics"]) for e in effects)
            counts["fresh results"] += sum(bool(e["fresh"]) for e in effects)
            counts["inactive components"] += sum(bool(e["inactive"]) for e in effects)
            counts["independent families"] += sum(bool(e["families"]) for e in effects)
            counts["borrowed views"] += sum(bool(e["views"]) for e in effects)
            counts["lender contracts"] += "lenders" in row["detail"].split()
            counts["extractions"] += sum(e.get("extract") is not None for e in effects)
            counts["forwarding"] += sum(bool(e["returns"]) for e in effects)
            additional.append(row)
        else:
            counts["remaining"] += 1
    for name, count in counts.items():
        print(f"{name}\t{count}")
    if counts != Counter({"closed": 1966, "lowered": 7027, "pending": 1,
                          "additional": 5007, "with imports": 3798, "with bounds": 735,
                          "store bounds": 21, "lasting loans": 13,
                          "result tag families": 5, "address bindings": 8,
                          "constant tag sites": 6, "protected bytes": 1, "result providers": 3,
                          "allocator drops": 3, "fixed inputs": 2, "input limits": 1,
                          "with effects": 1200, "effect sites": 2058, "forwarding": 728,
                          "inactive components": 151, "independent families": 310, "borrowed views": 48,
                          "static results": 45, "fresh results": 5,
                          "representations": 46, "drop witnesses": 390, "thread locals": 21,
                          "owner releases": 338, "header releases": 48, "shared fields": 108, "exclusive fields": 18,
                          "exclusive cells": 91, "exclusive results": 17, "extractions": 1, "lender contracts": 11,
                          "empty referents": 1,
                          "input domains": 112, "input guards": 32, "input exclusions": 3,
                          "input variants": 10, "input slots": 35, "input links": 20,
                          "owner fields": 48,
                          "nullary results": 1, "writable cells": 97, "shared cells": 556, "exact bytes": 8,
                          "exact words": 12, "argument words": 1, "nonzero cells": 1, "input regions": 21, "result regions": 32,
                          "header regions": 4, "indirect regions": 3, "reference slots": 16,
                          "named targets": 8, "writable targets": 2, "parent reads": 3, "normal guards": 1,
                          "exposure": 4, "callback inputs": 5,
                          "callback fields": 2, "callback results": 2, "callback cells": 8,
                          "callback arguments": 1,
                          "element cases": 2, "element reads": 24, "element writes": 6,
                          "calls": 3345, "constants": 1679, "tables": 177, "remaining": 54}):
        raise SystemExit("Caller judgment totals changed")
    with (BUILD / "judgments-additional.tsv").open("w") as out:
        writer = csv.DictWriter(out, next(iter(callers.values())).keys(), delimiter="\t")
        writer.writeheader()
        writer.writerows(additional)


def replay_expired(evidence):
    template = (ROOT / "tests/rust/ExpiredLoans.lean.in").read_text()
    checks = []
    for capture, idx in EXPIRED:
        path = json.dumps(str(evidence / "captures" / capture))
        name = f"expired{Path(capture).stem}_{idx}"
        checks.append(f"""
def {name} := rattle_candidate% {path} {idx} 0 0 0 []
theorem {name}_rejected : Rejected {name} {idx} := rejected (by decide +kernel)
#print axioms {name}_rejected
""")
    output = BUILD / "expired-loans.lean"
    output.write_text(template + "".join(checks))
    subprocess.run(["lake", "env", "lean", "-s262144", "-j1", "-DElab.async=false", output],
                   cwd=ROOT, check=True)
    print(f"Kernel checked expired inputs on {len(checks)} proposed schedules")


def main(evidence, corpus=None):
    closed = report(BUILD / "judgments-all.tsv")
    output = BUILD / "judgments-callers.tsv"
    with output.open("w") as out:
        subprocess.run(["lake", "exe", "scanCallers", evidence / "captures"],
                       cwd=ROOT, stdout=out, check=True)
    callers = report(output)
    if corpus is not None:
        check_expectations(corpus, closed, callers)
    compare(closed, callers)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("evidence", type=Path)
    parser.add_argument("--corpus", type=Path, help="Check compiler expectations in the original cases.jsonl")
    parser.add_argument("--expired", action="store_true", help="Replay only the loan schedule regressions")
    args = parser.parse_args()
    if args.expired:
        replay_expired(args.evidence.resolve())
    else:
        main(args.evidence.resolve(), args.corpus)
