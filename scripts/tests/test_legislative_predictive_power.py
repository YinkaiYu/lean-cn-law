"""Offline observation-window regressions using synthetic statute versions."""

import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import legislative_predictive_power as history  # noqa: E402


ANCHOR = "2021-01-02"
FLAGGED = "《合同法》。工商行政管理部门。"
CLEAR = "测试正文。"
REPAIR = "word_level_repair_in_amended_flagged"


class ObservationWindowTests(unittest.TestCase):
    def evaluate(self, *changes: tuple[str, str | None], initial=FLAGGED, anchor=ANCHOR):
        # Use each effective date as both the synthetic commit and article ID.
        versions = {anchor: initial, **dict(changes)}
        timeline = {"测试法": [(date, date, "") for date in sorted(versions)]}

        def list_blobs(mirror, sha, law):
            self.assertLessEqual(sha, "2026-12-31")
            # A repeal marker in the README takes precedence over retained articles.
            if versions[sha] is None:
                return "repeal", [anchor]
            return None, [sha]

        cache = {date: text for date, text in versions.items() if text is not None}
        cache["repeal"] = "已废止。"
        with (
            patch.object(history, "list_law_blobs_at_commit", side_effect=list_blobs),
            patch.object(history, "prefetch_blobs", side_effect=AssertionError),
        ):
            result = history.evaluate_anchor(Path("."), timeline, anchor, cache)
        self.assertEqual(result["horizons"]["all"]["flagged_amended"],
                         result[REPAIR]["amended_flagged_statutes"])
        return result

    def test_inclusive_cutoff_and_no_later_version(self):
        unchanged = self.evaluate()
        self.assertEqual(unchanged["flagged_statutes"], 1)
        self.assertEqual(unchanged[REPAIR], {
            "amended_flagged_statutes": 0,
            "total_flagged_defect_types": 0,
            "repaired_or_repealed_defect_types": 0,
            "repair_rate": 0.0,
        })
        self.assertEqual(unchanged["repaired_examples"], [])
        for date in ("2026-12-30", "2026-12-31"):
            with self.subTest(date=date):
                result = self.evaluate((date, CLEAR))
                self.assertEqual(result["horizons"]["5y"]["flagged_amended"], 0)
                self.assertEqual(result["horizons"]["all"]["flagged_amended"], 1)
                self.assertEqual(result[REPAIR]["repaired_or_repealed_defect_types"], 2)
        self.assertEqual(self.evaluate(("2027-01-01", CLEAR)), unchanged)

    def test_appending_future_versions_cannot_change_a_closed_window(self):
        for text, future, rate in ((FLAGGED, CLEAR, 0.0), (CLEAR, FLAGGED, 1.0), (FLAGGED, None, 0.0)):
            with self.subTest(text=text, future=future):
                change = ("2024-01-02", text)
                result = self.evaluate(change)
                self.assertEqual(result["horizons"]["3y"]["flagged_amended"], 1)
                self.assertEqual(result[REPAIR]["repair_rate"], rate)
                self.assertEqual(self.evaluate(change, ("2027-01-01", future)), result)

    def test_first_change_and_compared_version_are_distinct(self):
        result = self.evaluate(("2022-01-02", FLAGGED), ("2024-01-01", CLEAR),
                               ("2026-06-01", "工商行政管理部门。"))
        self.assertEqual(result["horizons"]["1y"]["flagged_amended"], 1)
        self.assertEqual(result[REPAIR]["repair_rate"], 0.5)
        example, = result["repaired_examples"]
        self.assertEqual(example["amended_date"], "2022-01-02")
        self.assertEqual(example["comparison_version_date"], "2026-06-01")
        self.assertFalse(example["repealed_by_end"])
        self.assertEqual(example["repaired_count"], 1)
        markdown = history.render_markdown([result])
        self.assertIn("首次修订/废止日 | 核对版本日期", markdown)
        self.assertIn("| `2022-01-02` | `2026-06-01`", markdown)

    def test_repeal_at_cutoff_and_after_cutoff(self):
        result = self.evaluate(("2024-01-01", FLAGGED), ("2026-12-31", None))
        self.assertEqual(result[REPAIR]["repaired_or_repealed_defect_types"], 2)
        example, = result["repaired_examples"]
        self.assertTrue(example["repealed_by_end"])
        self.assertEqual(example["comparison_version_date"], "2026-12-31")
        self.assertEqual(self.evaluate(("2027-01-01", None)), self.evaluate())

    def test_earlier_anchor_and_unflagged_baseline(self):
        result = self.evaluate(("2024-01-01", CLEAR), anchor="2019-01-01")
        self.assertEqual(result["horizons"]["5y"]["flagged_amended"], 1)
        self.assertEqual(result[REPAIR]["total_flagged_defect_types"], 1)
        baseline = self.evaluate(("2026-12-31", None), initial=CLEAR)
        self.assertEqual(baseline["horizons"]["all"]["unflagged_amended"], 1)
        self.assertEqual(baseline[REPAIR]["amended_flagged_statutes"], 0)
        self.assertEqual(baseline["repaired_examples"], [])


if __name__ == "__main__":
    unittest.main()
