# Local: Verification tooling for the Lean port of Rattle.
"""Compare the same deterministic input expressions in AnTT and Lean."""
import argparse
from collections import Counter
from itertools import combinations, product

from common import check_source, output, require
from observations import record_source, record_values, tokens
from reference import DRIVERS, evaluate, examples_project

WIDTHS = (8, 16, 32, 64, 128)
TARGETS = ("x86_64", "narrow", "reversed")


def integer(n):
    return f"(pos {n})" if n >= 0 else f"(negsuc {-1 - n})"


def integers():
    for width in WIDTHS:
        for signed in (False, True):
            ty = ("i" if signed else "u") + str(width)
            limit = 1 << (width - 1 if signed else width)
            lo, hi = (-limit if signed else 0), limit - 1
            pairs = [(lo, 1), (lo + 1, 1), (hi - 1, 1), (hi, 1), (hi, 2), (hi, hi),
                     (0, 0), (hi - 1, 0), (hi, lo), (lo, hi), (lo, 2), (hi, 3)]
            if signed:
                pairs += [(lo, -1), (lo + 1, -1), (lo, -3), (-7, 3), (7, -3), (-7, -3)]
            for a, b in pairs:
                yield "List (Option Value)", f"integer_ops {ty} {integer(a)} {integer(b)}"
            for a, b in product((lo if signed else 1, hi), (-1, 0, 1, width - 1, width, width + 1)):
                yield "List (Option Value)", f"shifts {ty} {integer(a)} {integer(b)}"


def floats():
    # Build IEEE inputs from their fields, without rounding via host floats.
    for fmt, fraction, exponent in (("binary32", 23, 8), ("binary64", 52, 11)):
        unit = 1 << fraction
        sign = unit << exponent
        inf = sign - unit
        one = ((1 << (exponent - 1)) - 1) * unit
        half, two = one - unit, one + unit
        # 0.5, 1.5 and 2.5 and the adjacent representable values.
        ties = [half, one + unit // 2, two + unit // 4]
        edges = [0, 1, unit - 1, unit, one, two, inf - 1, inf, inf + 1, inf + unit // 2 + 1]
        for bits in edges + [n + delta for n in ties for delta in (-1, 0, 1)]:
            for polarity in (0, sign):
                yield "List ℕ", f"rounding {fmt} {bits | polarity}"
        # Include cancellation, overflow, underflow, NaNs and a fused result
        # that would round differently if the product were rounded first.
        triples = [(0, 0, 0), (sign, 0, sign), (one, 0, 1), (one, sign, one),
                   (one, sign | one, one), (one + 1, one - 1, sign | one),
                   (1, half, 1), (unit, half, 0), (unit, unit - 1, 1),
                   (inf - 1, two, sign | (inf - 1)), (inf, 0, one), (inf, sign | inf, 0),
                   (inf + 1, one, half), (one, inf + unit // 2, 1), (two, one, inf + 1)]
        for a, b, c in triples:
            yield "List ℕ", f"floating {fmt} {a} {b} {c}"

    # Binary64 encodings halfway between consecutive binary32 values at
    # zero, the normal boundary, even and odd significands near 1, and overflow.
    midpoints = [(1023 - 150) << 52, ((1023 - 126) << 52) - (1 << 29),
                 (1023 << 52) + (1 << 28), (1023 << 52) + (3 << 28),
                 ((1023 + 128) << 52) - (1 << 28)]
    for midpoint, delta, sign in product(midpoints, (-1, 0, 1), (0, 1 << 63)):
        yield "ℕ", f"converted {(midpoint + delta) | sign}"


def memory():
    # Adjacent eight-byte blocks [64,72), [72,80). Block 2 reuses block 0's address.
    for block, address, size in product(range(3), (63, 64, 66, 68, 71, 72, 76, 80), (1, 4, 8)):
        yield "List (Result (Option ℕ))", f"stack {block} {address} {size}"
    for address, align in product((0, 56, 60, 64, 72, 76, 80, 84, 88, 2**64 - 8), (4, 8)):
        yield "Result (Option ℕ)", f"allocate_at {address} {align}"
    for block, address, size in product((0, 1), (64, 66, 68, 71, 72), (1, 2, 4)):
        yield "Result (Option ℕ)", f"write_at {block} {address} {size}"
    for address in (63, 64, 65, 71, 72, 79, 80):
        yield "List (Result Provenance)", f"exposed {address}"
    for split, block in product(range(9), (0, 1)):
        yield "Provenance", f"splice {split} {block}"
    for block, address in product((0, 1), (4088, 4096, 8184, 8192, 12280, 12288, 16376, 16384)):
        yield "List (Result (Option ℕ))", f"mapping {block} {address}"


def types():
    for target in TARGETS:
        for width, prefix in product(WIDTHS, ("u", "i")):
            ty = prefix + str(width)
            for bits in (1 << (width - 1), int.from_bytes(bytes(range(1, width // 8 + 1)), "big")):
                yield "Option (List ℕ)", f"encoded {target} {ty} {bits}"
        for name in ("usize", "isize", "raw_pointer", "(maybe_uninit (int u64))"):
            yield "LayoutView", f"layout_view {target} {name}"
        for i in range(12):  # includes recursive type 8 and absent type 11
            yield "LayoutView", f"layout_view {target} (named {i})"
        for kind, elem, count in product(("array", "simd"), ("(int u32)", "(named 0)"), (0, 1, 2, 3, 8)):
            yield "LayoutView", f"layout_view {target} ({kind} {elem} {count})"
        for ty, n in product(("u8", "i32", "u64", "i128"), (0, 1, 3, 8)):
            yield "LayoutView", f"ring_view {target} {ty} {n}"
        # Inspect whole environments, including unresolved terms. Huge counts
        # are never passed to the eager layout evaluator.
        for n in (0, 1, 3, 2**32 - 1, 2**32, 2**64 - 1, 2**64):
            terms = f"[ const_term {n}, array_term 0 1, simd_term 0 1, type_term (generic 2) ]"
            yield "Option Environment", f"environment {target} 1 [ scalar raw_pointer ] {terms}"
        for count in (0, 1, 2):
            terms = "[ type_term usize, named_term 1 [ 0 ], type_term (generic 9), array_term 0 1 ]"
            yield "Option Environment", f"environment {target} {count} [ scalar bool ] {terms}"
        for index in (0, 1):
            terms = (f"[ impl_term 0 [], part_term 0 {index}, impl_term 1 [ 1 ], "
                     f"apply_term 2 [ 0 ], part_term 3 0, apply_term 1 [] ]")
            yield "Option Environment", f"environment {target} 0 [] {terms}"


def concurrency():
    ending = "Option (Outcome × List Event)"
    # After spawning, interleave the two reads with the child's two writes.
    # Vary how many recent messages each of the parent's reads passes over.
    for reads in combinations(range(4), 2):
        for ages in product((0, 1), repeat=2):
            steps = [(1, 0)] * 4
            for position, age in zip(reads, ages):
                steps[position] = (0, age)
            turns = [(0, 0)] + steps
            yield ending, f"run_case atomic_message [ {', '.join(map(str, turns))} ]"
    for program, thread, age in product(("contended", "counting", "mixed_sizes", "early_free"),
                                        (0, 1), (0, 1)):
        yield ending, f"run_case {program} [ (0, 0), ({thread}, 0), ({1 - thread}, {age}) ]"

    # Unlike run_case, each turn here pairs a thread with a step budget.
    for n in (0, 3, 4, 6, 7, 8, 10):
        yield "Option Snapshot", f"snapshot message [ (0, {n}) ]"
    # Pause message after spawn and each acquire. Pause signal on either
    # side of the wait. The child stores at step 3 and may wake at step 4.
    pauses = [("message", (6, 7, 8)), ("(signal true)", (5, 6)), ("(signal false)", (5, 6))]
    for program, parents in pauses:
        for parent in parents:
            for n in range(6):
                yield "Option Snapshot", f"snapshot {program} [ (0, {parent}), (1, {n}) ]"
            for n in range(1, 5):
                yield "Option Snapshot", f"snapshot {program} [ (0, {parent}), (1, 5), (0, {n}) ]"

    # Enumerate complete lists of read values and final bytes over every
    # schedule and age explored by the upstream two-thread litmus helper.
    operations = [("(put 2)", "atomic_load"),
                  ("(swap (a_byte 1))", "(compare_exchange 9 (a_byte 9))"),
                  ("(put 1)", "(compare_exchange 0 (a_byte 2))")]
    for left, right in product(("weak", "strong"), repeat=2):
        for write, read in operations:
            a = f"[ {left} {write} 0, {left} {read} 1 ]"
            b = f"[ {right} {write} 1, {right} {read} 0 ]"
            yield "List (List ℕ)", f"outcomes [ {a}, {b} ]"


def cases():
    for group in (integers, floats, memory, types, concurrency):
        for ty, expr in group():
            yield group.__name__, ty, expr


def select(pattern):
    samples = [sample for sample in cases() if pattern in sample[2]]
    require(samples, f"No generated case matches {pattern!r}")
    require(len({expr for _, _, expr in samples}) == len(samples), "Duplicate generated input")
    return samples


def check_results(samples, reference, actual, report):
    lines = actual.splitlines()
    require(len(samples) == len(reference) == len(lines), "Unexpected number of generated results")
    report.write("group\tinput\tAnTT\tLean\n")
    mismatch = None
    for i, ((group, _, expr), antt, line) in enumerate(zip(samples, reference, lines)):
        index, _, lean = line.partition("\t")
        require(index == str(i) and lean, f"Expected Lean sample {i} for {expr}, got {line}")
        report.write(f"{group}\t{expr}\t{antt}\t{lean}\n")
        a, b = list(tokens(antt)), list(tokens(lean))
        if mismatch is None and (not a or a != b):
            mismatch = f"Generated mismatch: {expr}\nAnTT: {antt}\nLean: {lean}"
    if mismatch:
        raise SystemExit(mismatch)


def compare(pattern=""):
    samples = select(pattern)
    src = examples_project("CheckGenerated", {
        "language/Layouts": [],
        "memory/Blocks": ["after", "cast", "read", "x", "two_locals", "with_a_hole"],
        "machine/Generics": ["impls"],
        "machine/Threads": ["atomic_message", "contended", "counting", "early_free", "mixed_sizes"],
        "machine/Litmus": ["put"],
        "machine/SystemCalls": [],
        "machine/Parts": ["ring", "signal"],
    })
    directory = src.parent
    header = (DRIVERS / "Generated.antt").read_text()
    (src / "Probe.antt").write_text(record_source(header, [(t, e) for _, t, e in samples]))
    lean = (DRIVERS / "Generated.lean").read_text()
    for i, (_, _, expr) in enumerate(samples):
        if i % 10 == 0:
            lean += "\n#eval show IO Unit from do\n"
        lean += f"  report {i} ({expr})\n"
    path = directory / "Probe.lean"
    path.write_text(lean)
    reference = record_values(evaluate(src), len(samples))
    actual = output("lake", "env", "lean", path)
    (directory / "lean.txt").write_text(actual)
    with (directory / "cases.tsv").open("w") as report:
        check_results(samples, reference, actual, report)
    counts = Counter(group for group, _, _ in samples)
    print(f"Generated comparisons: {len(samples)} matched {dict(counts)}. See {directory}", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pattern", nargs="?", default="", help="only inputs containing this text")
    args = parser.parse_args()
    check_source()
    compare(args.pattern)
