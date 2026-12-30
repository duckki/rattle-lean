# Local: Comparison of scan results with kernel proofs.
"""Join the corpus scan and source-informed kernel replay by capture and body."""

import csv
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def compare(scan, sample, report):
    with scan.open() as source:
        indexed = {}
        for row in csv.DictReader(source, delimiter="\t"):
            key = row["capture"], row["index"]
            if key in indexed:
                raise ValueError(f"Duplicate scan body {key}")
            indexed[key] = row
    seen = set()
    counts = Counter()
    with sample.open() as source, report.open("w") as output:
        writer = csv.writer(output, delimiter="\t", lineterminator="\n")
        writer.writerow(["capture", "index", "name", "scan_stage", "scan_typed",
                         "scan_borrow", "projection", "typed", "borrow", "imports", "detail"])
        for row in csv.DictReader(source, delimiter="\t"):
            key = row["capture"] + ".json", row["index"]
            if key in seen or key not in indexed:
                raise ValueError(f"Expected one matching body for {key}")
            seen.add(key)
            scan_row = indexed[key]
            writer.writerow([*key, row["name"], scan_row["stage"], scan_row["typed"],
                             scan_row["borrow"], row["projection"], row["typed"],
                             row["borrow"], row["imports"], scan_row["detail"]])
            stage = scan_row["stage"]
            if stage in ("ok", "generic"):
                stage = "both" if scan_row["typed"] == scan_row["borrow"] == "true" else "open"
            counts[stage, row["typed"], row["borrow"]] += 1
    print("scan\ttyped\tborrow\tbodies")
    for key, count in sorted(counts.items()):
        print(*key, count, sep="\t")
    print(f"Matched {len(seen)} sample bodies in {report}")


if __name__ == "__main__":
    build = ROOT / "build"
    compare(build / "judgments-all.tsv", build / "judgment-sample/report.tsv",
            build / "judgment-comparison.tsv")
