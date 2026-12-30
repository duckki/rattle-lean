# Local: Expected identities and results for the Rust UI scan.
"""Check body identities and executable judgment counts on the pinned UI corpus."""

import csv
import json
import subprocess
import sys
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EXPECTED = Counter({
    ("generic", "false", "false"): 406,
    ("generic", "false", "true"): 78,
    ("generic", "true", "false"): 24,
    ("generic", "true", "true"): 109,
    ("lower", "-", "-"): 761,
    ("ok", "false", "false"): 397,
    ("ok", "false", "true"): 268,
    ("ok", "true", "false"): 225,
    ("ok", "true", "true"): 1684,
    ("resolve", "-", "-"): 3075,
})


def main(corpus):
    with (corpus / "bodies.tsv").open() as source:
        wanted = Counter((Path(row["capture"]).name, row["bodyIndex"])
                         for row in csv.DictReader(source, delimiter="\t"))
    report = ROOT / "build/judgments-all.tsv"
    report.parent.mkdir(exist_ok=True)
    with report.open("w") as out:
        subprocess.run(["lake", "exe", "scanJudgments", corpus / "captures"],
                       cwd=ROOT, stdout=out, check=True)
    with report.open() as source:
        rows = list(csv.DictReader(source, delimiter="\t"))
    found = Counter((row["capture"], row["index"]) for row in rows)
    if found != wanted:
        raise SystemExit(f"Body identities differ from bodies.tsv. Inspect {report}")
    with (corpus / "cases.jsonl").open() as cases:
        accepted = {Path(case["capture"]).name for line in cases
                    if (case := json.loads(line)).get("compilerAccepted") and case.get("capture")}
    if any(r["capture"] not in accepted for r in rows):
        raise SystemExit("Scan includes a capture without compiler acceptance evidence")
    bounds = Counter((r["stage"], r["detail"].split("outlivesResult=")[1])
                     for r in rows if "outlivesResult=" in r["detail"])
    if bounds != {
        ("generic", "[0]"): 17,
        ("generic", "[1]"): 7,
        ("ok", "[0, 1]"): 9,
        ("ok", "[0]"): 107,
        ("ok", "[1]"): 31,
        ("ok", "[2, 3]"): 2,
    }:
        raise SystemExit(f"Conditional lifetime checks changed: {bounds}")
    print(f"Additional conditional lifetime checks: {sum(bounds.values())}")
    counts = Counter((r["stage"], r["typed"], r["borrow"]) for r in rows)
    for key, count in sorted(counts.items()):
        print(*key, count, sep="\t")
    if counts != EXPECTED:
        raise SystemExit(f"Judgment counts changed. Inspect {report}")
    print(f"Matched {len(rows)} bodies in {report}")


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
