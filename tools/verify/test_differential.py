"""Regression tests for the comparison of AnTT and Lean observations."""
import unittest

from grammar import check_value
from observations import tokens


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


if __name__ == "__main__":
    unittest.main()
