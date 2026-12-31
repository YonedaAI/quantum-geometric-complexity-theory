"""Regression cases for supplied observations. Lean checks the proposals separately."""
from itertools import product
from pathlib import Path
import unittest
from research import observations as obs


class Observations(unittest.TestCase):
    def test_input_contract(self):
        for bad in ['{}', '[]', '{"0":0, "0":1}', '{"1":true}', '{"2":1}', '{"":2}',
                    '{"":0.0}', '{"null":1}', '{"10":null}']:
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                obs.read_table(bad)
        self.assertEqual(obs.read_table('{"":0,"0":1}'), {"": 0, "0": 1})

    def test_truncation(self):
        self.assertEqual(list(obs.frames("1")), [(0, 1, "")])
        self.assertEqual(list(obs.frames("101")), [(0, 3, "0")])
        self.assertEqual(list(obs.frames("1100")), [(0, 3, "1"), (3, 4, "")])
        self.assertEqual(obs.equations("1010"), ([("10", "10")], None))
        self.assertEqual(obs.equations("10101"), ([("101", "101")], None))

    def test_empty_clause_precedes_missing_children(self):
        # The first clause has two literals, the next one is empty.
        self.assertEqual(obs.equations("101000"), ([], 0))
        self.assertEqual(obs.audit({"101000": 0})[1:], ([], []))
        self.assertEqual(obs.audit({"101000": 1})[1], [("101000",) * 3])

    def test_signs_and_noncanonical_names(self):
        def frame(s):
            return "".join("1" + bit for bit in s) + "0"
        def unit(bits, sign):
            return frame(frame(frame(bits) + sign))
        self.assertEqual(obs.equations(unit("10", "0") + unit("1", "1")), ([], 0))
        self.assertEqual(obs.equations(unit("10", "0") + unit("01", "1")), ([], 1))
        self.assertEqual(obs.literal("1101"), (1, True))
        self.assertEqual(obs.literal("10110"), (2, False))

    def test_no_assumed_values(self):
        self.assertEqual(obs.audit({"101110": 0, "10": 1})[2], ["101110"])
        self.assertEqual(obs.audit({"101110": 1, "10": 1, "1110": 1})[1:], ([], []))
        self.assertEqual(obs.audit({"101110": 1, "10": 0, "1110": 1})[2], ["101110"])
        self.assertEqual(obs.audit({"1": 1})[1], [("1", "1", "1")])
        self.assertEqual(obs.audit({"": 0})[1], [("", "", "")])

    def test_report_is_a_partition(self):
        for values in product((0, 1), repeat=7):
            answers = dict(zip(["", "0", "1", "10", "1010", "1110", "101110"], values))
            supported, bad, pending = obs.audit(answers)
            self.assertFalse(pending and not bad)
            self.assertCountEqual([x for x, _, _ in supported + bad] + pending, answers.keys())
            heads = {x for x, _, _ in supported}
            for x, y, z in supported:
                self.assertIn(y, heads)
                self.assertIn(z, heads)

    def test_fixture(self):
        table = obs.read_table((Path(__file__).resolve().parents[1] /
                                "research/observations.json").read_text())
        supported, bad, pending = obs.audit(table)
        self.assertEqual(len(supported), 7)
        self.assertEqual(bad, [("101110", "1110", "10")])
        self.assertEqual(pending, ["10100"])
        lean = obs.proposed_proof(table, supported, bad)
        self.assertIn("accepts_correct", lean)
        self.assertIn("refutes_alarm mismatch", lean)
        self.assertNotIn("native_decide", lean)
        self.assertNotIn("sorry", lean)
