"""The exploratory screen must neither lose a refutation nor certify a theorem."""
from fractions import Fraction
import unittest

from research import screen as s


class FiniteScreen(unittest.TestCase):
    def test_exact_rank(self):
        self.assertEqual(s.rank([[0, 0], [0, 0]]), 0)
        self.assertEqual(s.rank([[0, 1], [1, 0]]), 2)
        k = 10**60
        self.assertEqual(s.rank([[k, k+1], [k-1, k]]), 2)
        self.assertEqual(s.rank([[1, 1, 3], [3, 3, 9]]), 1)

    def test_no_silent_pass(self):
        with self.assertRaises(ValueError):
            s.screen([], {"empty": lambda x: True})
        with self.assertRaises(TypeError):
            s.screen([0], {"missing": lambda x: None})
        with self.assertRaises(ValueError):
            s.measure_case([[0, 0], [0, 0]])

    def test_budget_edge(self):
        case = s.threshold_case(1, [1, 1, 2])
        self.assertEqual(case["binary_rank"], 1)
        self.assertEqual(case["signed_rank"], 2)
        self.assertTrue(case["reconstructs"])
        self.assertEqual(s.threshold_case(0, [1, 1])["signed_rank"], 1)

    def test_law_edge(self):
        case = s.measure_case([[0, 1], [2, 0]])
        self.assertEqual(case["marginal_excess"], 1)
        self.assertEqual(case["sum_maxima"], 2)
        case = s.measure_case([[0, 0], [2, 1]])
        self.assertEqual(case["envelope"], [Fraction(2, 3), Fraction(1, 3)])
        self.assertEqual(case["sum_maxima"], 1)

    def test_default_domains(self):
        for domain, rules, count in [(s.thresholds(6), s.TABLE_RULES, 1709),
                                     (s.measures(3, 2), s.LAW_RULES, 19764)]:
            results = s.screen(domain, rules)
            for key, result in results.items():
                self.assertEqual(result["tested"], count)
                if key in ("visible count predicts signed rank",
                           "rank times product of marginals dominates every cell"):
                    self.assertGreater(result["violations"], 0)
                    self.assertFalse(rules[key](result["first"]))
                else:
                    self.assertIsNone(result["first"], key)
                    self.assertEqual(result["violations"], 0)
