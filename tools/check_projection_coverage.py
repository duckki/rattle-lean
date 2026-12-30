# Local: Regression checks for projection profiles.
"""Check the pinned MIR corpus across the four projection profiles."""

import argparse
import json
from collections import Counter
from pathlib import Path


def inventory(path):
    pending = {}
    complete = set()
    captures = set()
    bodies = set()
    rows = 0
    open_rows = 0
    with (path / "scan.jsonl").open() as stream:
        for line in stream:
            scan = json.loads(line)
            capture = Path(scan["capture"]).name
            if scan["importError"] or capture in captures:
                raise ValueError(capture)
            captures.add(capture)
            for i, body in enumerate(scan["bodies"]):
                key = capture, i, body["name"]
                bodies.add(key)
                data = body["abstractProjection"] or body
                rows += data["rows"]
                sites = data["contracts"]
                if (data["localGaps"] or data["refusedAccess"]
                        or data["refusedTransfers"] != [s["row"] for s in sites]
                        or (body["shapeError"] and not body["abstractProjection"])):
                    raise ValueError(f"Invalid projection for {key}")
                graph = data["parametric"]
                blocks = sorted(s["block"] for s in sites)
                if (not graph or sorted(graph["blocks"]) != blocks
                        or graph["normal"] + graph["terminal"] != len(sites)
                        or graph["unwind"] > graph["normal"]
                        or graph["rows"] < data["rows"]
                        or (graph["rows"] - data["rows"]) % 2
                        or graph["families"] < sum(s["needsFamilyOrigin"] for s in sites)):
                    raise ValueError(f"Invalid open graph for {key}")
                open_rows += graph["rows"]
                if not sites:
                    complete.add(key)
                for site in sites:
                    site_key = key, site["block"]
                    if site_key in pending:
                        raise ValueError(f"Duplicate site {site_key}")
                    pending[site_key] = site
    if len(captures) != 1734 or len(bodies) != 7027 or rows < 48766:
        raise ValueError(f"Incomplete corpus in {path}")
    print(path.name, len(bodies), "open projections,", open_rows, "rows")
    return bodies, complete, pending


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("baseline", "assertions", "library", "scoped"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    bodies, complete, pending = inventory(args.baseline)
    if (len(complete), len(pending)) != (4630, 8519):
        raise ValueError("Unexpected baseline")
    for profile in ("assertions", "library", "scoped"):
        current, resolved, remaining = inventory(getattr(args, profile))
        if current != bodies or not complete <= resolved or not remaining.keys() <= pending.keys():
            raise ValueError(f"Coverage regression in {profile}")
        for key, site in pending.items():
            if key in remaining:
                if site != remaining[key]:
                    raise ValueError(f"Changed pending site {key}")
            elif site["scope"] in ("indirect", "assembly", "local dispatch", "omitted"):
                raise ValueError(f"Lost an unresolved contract at {key}")
        removed = Counter(pending[k]["callee"] for k in pending.keys() - remaining.keys())
        if profile == "assertions" and (len(resolved) != 4833 or removed != {
            "core::panicking::assert_failed": 1708
        }):
            raise ValueError("Assertion regression")
        if profile == "library" and removed["std::cmp::PartialEq::eq"] != 887:
            raise ValueError("Comparison regression")
        if profile == "scoped" and removed["Allocator::alloc"] != 170:
            raise ValueError("Captured origin regression")
        if profile == "scoped" and (len(resolved) < 5810 or len(remaining) > 2226):
            raise ValueError("Scoped coverage regression")
        print(profile, len(resolved), "complete,", len(remaining), "sites pending")
        complete, pending = resolved, remaining


if __name__ == "__main__":
    main()
