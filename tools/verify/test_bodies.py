# Local: Verification tooling for the Lean port of Rattle.
"""Regression tests for the checks themselves. No temporary edits to the port."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from bodies import atomic_clauses, check_equations, compare_module, reviewed_pairs

SOURCE = """mod _ (scale : ℕ) where
  abbrev pub value : Option (ℕ × ℕ) → ℕ
  value (some pair) = pair.0 * scale
  value none = 0
"""
LEAN = """def value (scale : Nat) : Option (Nat × Nat) → Nat
  | some pair => pair.1 * scale
  | none => 0
"""


class ComparisonTests(unittest.TestCase):
    def check(self, lean, source=SOURCE):
        rows = compare_module("Example", source, lean, {"none", "some"})
        with TemporaryDirectory() as tmp:
            return check_equations(rows, {}, Path(tmp) / "report.tsv")

    def test_spelling_and_projections(self):
        self.assertEqual(self.check(LEAN)["matched"], 2)
        for old, new in [("pair.1", "pair.2"), (" * ", " + "), ("none", "_"),
                         ("some pair", "some _"), ("none => 0", "none => 1")]:
            with self.subTest(new=new), self.assertRaisesRegex(SystemExit, "Body differences"):
                self.check(LEAN.replace(old, new))

    def test_order_and_omissions(self):
        head, first, second = LEAN.splitlines()
        with self.assertRaisesRegex(SystemExit, "Body differences"):
            self.check("\n".join([head, second, first]))
        with self.assertRaisesRegex(SystemExit, "clause counts"):
            self.check("\n".join([head, first]))

    def test_recursion_and_grouping(self):
        source = """mod _ (x : ℕ) (y : ℕ) where
  abbrev pub loop : ℕ → ℕ
  loop zero = x
  loop (suc n) = loop n * (x + y)
"""
        lean = """def loop (x y : Nat) : Nat → Nat
  | 0 => x
  | n + 1 => loop x y n * (x + y)
"""
        self.assertEqual(self.check(lean, source)["matched"], 2)
        for changed in [lean.replace("loop x y", "loop y x"),
                        lean.replace("(x + y)", "x + y")]:
            with self.assertRaisesRegex(SystemExit, "Body differences"):
                self.check(changed, source)

    def test_atomic_wildcard(self):
        cases = [(["atomic_store _", "_"], "tt")]
        cases.extend(([op, "old"], "old") for op in
                     ["atomic_load", "swap _", "compare_exchange _ _", "update _", "update_if _ _"])
        self.assertEqual(len(atomic_clauses(cases)), 2)
        cases[-1] = (cases[-1][0], "tt")
        with self.assertRaisesRegex(SystemExit, "update_if"):
            atomic_clauses(cases)

    def test_review_pins_both_sides(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "review.tsv"
            path.write_text("equation\treason\tAnTT\tLean\nx.cond.1\tlogic\t() => ⊥\t() => False\n")
            reviews = reviewed_pairs(path)
            report = Path(tmp) / "result.tsv"
            def compare(left, right):
                return check_equations([("x.cond.1", ([], left), ([], right))], reviews, report)
            self.assertEqual(compare("⊥", "False")["reviewed"], 1)
            for a, b in [("⊥", "True"), ("Unit", "False"), ("False", "False")]:
                with self.assertRaisesRegex(SystemExit, "Body differences"):
                    compare(a, b)
            with self.assertRaisesRegex(SystemExit, "Stale"):
                check_equations([], reviews, report)


if __name__ == "__main__":
    unittest.main()
