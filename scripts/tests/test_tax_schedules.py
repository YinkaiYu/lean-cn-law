"""The statutory appendices are outside the numbered articles parsed by the skeleton."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from tax_schedules import SCHEDULE_TITLES, comprehensive_schedule_check, schedule_brackets

CORPUS = (Path(__file__).resolve().parents[2] / "corpus" / "income_tax_law.md").read_text(encoding="utf-8")


class IncomeTaxScheduleTests(unittest.TestCase):
    def test_rows_and_derived_quick_deductions(self):
        brackets = schedule_brackets(CORPUS, SCHEDULE_TITLES[1], 5)
        self.assertEqual(brackets[-2:], [(500000, 30), (None, 35)])
        proof = comprehensive_schedule_check(CORPUS)
        self.assertIn("if x ≤ 14400000 then (x * 10) / 100 - 252000 else", proof)
        self.assertIn("(x * 45) / 100 - 18192000", proof)

    def test_business_slices_come_from_schedule_ii(self):
        proof = comprehensive_schedule_check(CORPUS)
        self.assertIn("BusinessIncome.byBracket x =", proof)
        self.assertIn("min x 3000000 * 5 +", proof)
        self.assertIn("(min x 9000000 - 3000000) * 10 +", proof)
        self.assertIn("(min x 30000000 - 9000000) * 20 +", proof)
        self.assertIn("(min x 50000000 - 30000000) * 30 +", proof)
        self.assertIn("(x - 50000000) * 35 := by", proof)
        # Shape-preserving edits must change the obligations presented to Lean.
        edited = CORPUS.replace("90000元", "91000元").replace(
            "| 5 | 超过500000元的部分 | 35 |", "| 5 | 超过500000元的部分 | 36 |")
        changed = comprehensive_schedule_check(edited)
        self.assertIn("(min x 9100000 - 3000000) * 10 +", changed)
        self.assertIn("(min x 30000000 - 9100000) * 20 +", changed)
        self.assertIn("(x - 50000000) * 36 := by", changed)

    def test_incomplete_or_discontinuous_table_is_rejected(self):
        bad_inputs = [
            CORPUS.replace("| 7 | 超过960000元的部分 | 45 |", ""),
            CORPUS.replace("超过90000元至300000元的部分", "超过90001元至300000元的部分"),
        ]
        for corpus in bad_inputs:
            with self.subTest(corpus=corpus[-300:]), self.assertRaises(ValueError):
                comprehensive_schedule_check(corpus)
