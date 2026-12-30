# Local: Driver for the Lean projection scanner.
"""Run the Lean projection scanner on pinned captures and rank outstanding contracts."""

import argparse
import csv
import json
import re
import subprocess
from collections import Counter
from pathlib import Path


def identity(path, body, site):
    scope = site["scope"]
    if scope in ("assembly", "indirect"):
        return f"{path.name}:{body['definition']}:{site['block']}"
    ty = body["types"][site["typeSlot"]]
    ref = ty["function"]
    if (ref["definition"], ref["path"]) != (site["definition"], site["callee"]):
        raise ValueError(f"Unexpected function identity in {path}")
    if scope != "external":
        return f"{path.name}:{ref['definition']}"
    match = re.match(r"FnDef\(DefId\(\d+:\d+ ~ (.*?)\), ", ty["display"])
    if not match:
        raise ValueError(ty["display"])
    return match[1]


def report(paths, scans, output):
    counts = Counter()
    pending = Counter()
    labels = {}
    for path, line in zip(paths, scans, strict=True):
        scan = json.loads(line)
        if Path(scan["capture"]) != path or scan["importError"]:
            raise ValueError((path, scan["importError"]))
        counts["captures"] += 1
        original = json.loads(path.read_text())["bodies"]
        for index, (body, result) in enumerate(zip(original, scan["bodies"], strict=True)):
            if body["name"] != result["name"]:
                raise ValueError((path, index))
            row = result["abstractProjection"] or result
            if result["shapeError"] and not result["abstractProjection"]:
                raise ValueError((path, index, result["shapeError"]))
            counts["bodies"] += 1
            counts["rows"] += row["rows"]
            failures = set(row["refusedTransfers"]) | set(row["refusedAccess"])
            counts["complete"] += not failures
            counts["localGaps"] += len(row["localGaps"])
            sites = row["contracts"]
            graph = row["parametric"]
            if graph is not None:
                blocks = sorted(s["block"] for s in sites)
                if sorted(graph["blocks"]) != blocks or graph["normal"] + graph["terminal"] != len(sites):
                    raise ValueError(f"Parameter mismatch in {path} body {index}")
                counts["parametricBodies"] += 1
                counts["parametricRows"] += graph["rows"]
                for field in ("normal", "unwind", "terminal", "families", "cells"):
                    counts[field] += graph[field]
            if failures != ({s["row"] for s in sites} | set(row["localGaps"])):
                raise ValueError(f"Unclassified failure in {path} body {index}")
            for site in sites:
                counts["needsFamilyOrigin"] += site["needsFamilyOrigin"]
                key = site["scope"], identity(path, body, site)
                labels.setdefault(key, site["callee"])
                pending[key] += 1
    counts["pendingSites"] = pending.total()
    counts["pendingBodies"] = counts["bodies"] - counts["complete"]
    print(json.dumps(counts, indent=2))
    with (output / "pending.tsv").open("w", newline="") as stream:
        writer = csv.writer(stream, delimiter="\t")
        writer.writerow(["sites", "callee", "scope", "identity"])
        for key, count in pending.most_common():
            writer.writerow([count, labels[key], *key])
    if counts["parametricBodies"] != counts["bodies"]:
        raise SystemExit("Open projection failed. Check null parametric entries in scan.jsonl")
    if counts["localGaps"]:
        raise SystemExit("Local projection gaps detected")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("profile", choices=["baseline", "assertions", "library", "scoped"])
    parser.add_argument("captures", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    paths = sorted(args.captures.glob("*.json"))
    if not paths:
        parser.error("No captures found")
    args.output.mkdir(parents=True, exist_ok=True)
    with (args.output / "scan.jsonl").open("w+") as stream:
        subprocess.run(["lake", "exe", "scanProjection", args.profile, *paths], stdout=stream, check=True)
        stream.seek(0)
        report(paths, stream, args.output)


if __name__ == "__main__":
    main()
