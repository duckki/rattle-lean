# Local: Verification tooling for the Lean port of Rattle.
"""Regression tests for the comparison of AnTT and Lean observations."""
from collections import Counter
from io import StringIO
import unittest

import generated
from grammar import check_value
from observations import record_values, tokens


class ObservationTests(unittest.TestCase):
    def test_call_arguments(self):
        lean = "call { id := 7, generic_args := [] } [int u8 (pos 3)] (scalar (int u8))"
        antt = "call record {id = 7; generic_args = []} (int u8 (pos 3) ∷ []) (scalar (int u8))"
        self.assertEqual(list(tokens(lean)), list(tokens(antt)))
        self.assertNotEqual(list(tokens("f [a]")), list(tokens("[f a]")))

    def test_list_contexts(self):
        for lean, antt in [
            ("([a, b], [c])", "(a ∷ b ∷ [], c ∷ [])"),
            ("{ xs := [a, b] }", "record {xs = a ∷ b ∷ []}"),
            ("[[a], [b]]", "(a ∷ []) ∷ (b ∷ []) ∷ []"),
            ("f [a] [b]", "f (a ∷ []) (b ∷ [])"),
        ]:
            with self.subTest(lean=lean):
                self.assertEqual(list(tokens(lean)), list(tokens(antt)))

    def test_wrong_values_despite_valid_shapes(self):
        # Different constructors with identical layouts, a field reversal,
        # and a system call name change all leave byte acceptance unchanged.
        for rule, data, antt, lean in [
            ("binary_op", [0, 1], "S.add S.wrapping", "BinaryOp.sub Mode.wrapping"),
            ("term", [6, 1, 2], "S.array_term 1 2", "Term.array_term 2 1"),
            ("intrinsic", [26, 2, 0, 0, 0, 97, 98], 'S.system_call "ab"', 'Intrinsic.system_call "ba"'),
            ("generics", [1, 0], "record {parameter_count = 1; terms = []}",
             "{ parameter_count := 0, terms := [] }"),
        ]:
            with self.subTest(rule=rule):
                with self.assertRaisesRegex(SystemExit, rule):
                    check_value(rule, "modified", data, antt, lean)

    def test_declaration_wrapper(self):
        check_value("declaration", "Impl", [1], "Declared.an_impl record {parts = 1 ∷ 2 ∷ []}",
                    "Declaration.impl { parts := [1, 2] }")
        with self.assertRaisesRegex(SystemExit, "declaration"):
            check_value("declaration", "Impl", [1], "Declared.an_impl x", "Declaration.static x")

    def test_ordered_record(self):
        value = "record {left = 1; right = 2}"
        self.assertEqual(record_values(f"record {{sample_0 = {value}; sample_1 = none}}", 2),
                         [value, "none"])
        for body in ("sample_0 = a", "sample_1 = b; sample_0 = a", "sample_0 = a; sample_0 = b"):
            with self.subTest(body=body), self.assertRaises(SystemExit):
                record_values("record {" + body + "}", 2)


class GeneratedTests(unittest.TestCase):
    def test_reproducible_inputs(self):
        samples = generated.select("")
        self.assertEqual(samples, list(generated.cases()))
        self.assertEqual(Counter(group for group, _, _ in samples),
                         dict(integers=270, floats=136, memory=163, types=252, concurrency=129))
        with self.assertRaisesRegex(SystemExit, "No generated case"):
            generated.select("missing input")

    def test_width_boundaries(self):
        inputs = {expr for _, _, expr in generated.cases()}
        for width in (8, 16, 32, 64, 128):
            minimum = f"(negsuc {2**(width - 1) - 1})"
            self.assertIn(f"integer_ops i{width} {minimum} (negsuc 0)", inputs)
            self.assertIn(f"integer_ops u{width} (pos {2**width - 1}) (pos 1)", inputs)
            self.assertIn(f"shifts i{width} {minimum} (pos {width})", inputs)

    def test_schedules(self):
        # Six possible interleavings, each with four pairs of read hints.
        self.assertEqual(len(generated.select("run_case atomic_message")), 24)
        for wakes in ("true", "false"):
            for steps in (3, 4):
                expr = f"snapshot (signal {wakes}) [ (0, 6), (1, {steps}) ]"
                self.assertEqual(len(generated.select(expr)), 1)

    def test_misplaced_results(self):
        samples = generated.select("stack 0 64 1")
        for actual in ("", "1\t[]", "0\t[]\n1\t[]"):
            with self.subTest(actual=actual), self.assertRaises(SystemExit):
                generated.check_results(samples, ["[]"], actual, StringIO())

    def test_mismatch_identifies_input(self):
        for expr, antt, lean in [
            ("allocate_at 64 8", "impossible", "Result.undefined"),
            ("rounding binary32 0", "0 ∷ 0 ∷ []", "[0, 2147483648]"),
            ("snapshot message [ (0, 6) ]", "some ((true, false) ∷ [])", "some [(false, true)]"),
        ]:
            samples = generated.select(expr) + generated.select("stack 0 64 1")
            report = StringIO()
            with self.subTest(expr=expr), self.assertRaises(SystemExit) as err:
                generated.check_results(samples, [antt, "[]"], f"0\t{lean}\n1\t[]", report)
            self.assertIn(expr, str(err.exception))
            self.assertIn("stack 0 64 1", report.getvalue())


if __name__ == "__main__":
    unittest.main()
