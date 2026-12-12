"""Reconcile the national Norm report and its two read-only JSONL exports."""

import json
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
EXPORTS = {
    "numeric_penalty_catalog.jsonl": "numeric_penalty_rules",
    "norm_tension_candidates.jsonl": "norm_tension_candidates",
}


class TestNationalNormCoverage(unittest.TestCase):
    def check_coverage(self, report: dict, exports: Path) -> None:
        totals = report["totals"]
        departments = report["by_department"]
        # Each compiled item represents one distinct covered paragraph.
        for row in departments:
            self.assertEqual(
                row["items_compiled"], row["paragraphs_covered"],
                f"by_department.{row['department_en']}.items_compiled vs paragraphs_covered",
            )
        for field, total in (
            ("statutes", "statutes_total"),
            ("articles_covered", "articles_covered"),
            ("articles_total", "articles_non_empty"),
            ("paragraphs_covered", "paragraphs_covered"),
            ("paragraphs_total", "paragraphs_non_empty"),
            ("norms_compiled", "norms_compiled"),
        ):
            actual = sum(row[field] for row in departments)
            self.assertEqual(actual, totals[total], f"by_department.{field} vs totals.{total}")
        self.assertEqual(sum(report["by_kind"].values()), totals["norms_compiled"],
                         "by_kind vs totals.norms_compiled")
        for unit in ("article", "paragraph"):
            covered = totals[f"{unit}s_covered"]
            denominator = totals[f"{unit}s_non_empty"]
            field = f"{unit}_coverage_pct"
            self.assertEqual(round(covered / max(1, denominator) * 100, 2), totals[field], field)

        for filename, field in EXPORTS.items():
            count = 0
            with (exports / filename).open("rb") as lines:
                for number, line in enumerate(lines, 1):
                    try:
                        record = json.loads(line.decode("utf-8"))
                    except (UnicodeDecodeError, json.JSONDecodeError) as error:
                        self.fail(f"{filename}:{number}: {error}")
                    self.assertIsInstance(record, dict, f"{filename}:{number}: expected JSON object")
                    count += 1
            self.assertEqual(count, totals[field], f"{filename} vs totals.{field}")

    def test_checked_in_coverage(self) -> None:
        path = ROOT / "reports/national_300_norm_coverage.json"
        report = json.loads(path.read_text(encoding="utf-8"))
        self.check_coverage(report, ROOT / "results/national_300_norms")

    def test_sample_discrepancies(self) -> None:
        report = {
            "totals": {
                "statutes_total": 1, "norms_compiled": 3,
                "articles_covered": 1, "articles_non_empty": 1, "article_coverage_pct": 100,
                "paragraphs_covered": 2, "paragraphs_non_empty": 3, "paragraph_coverage_pct": 66.67,
                "numeric_penalty_rules": 2, "norm_tension_candidates": 1,
            },
            "by_department": [{
                "department_en": "Sample", "items_compiled": 2,
                "statutes": 1, "norms_compiled": 3, "articles_covered": 1, "articles_total": 1,
                "paragraphs_covered": 2, "paragraphs_total": 3,
            }],
            "by_kind": {"duty": 2, "right": 1},
        }
        with tempfile.TemporaryDirectory() as tmp:
            exports = Path(tmp)
            for filename, field in EXPORTS.items():
                (exports / filename).write_text("{}\n" * report["totals"][field], encoding="utf-8")
            self.check_coverage(report, exports)

            for filename, field in EXPORTS.items():
                path = exports / filename
                original = path.read_text(encoding="utf-8")
                shortened = original.removesuffix("{}\n")
                with self.subTest(filename=filename, error="missing row"):
                    path.write_text(shortened, encoding="utf-8")
                    with self.assertRaisesRegex(AssertionError, f"{filename} vs totals.{field}"):
                        self.check_coverage(report, exports)
                with self.subTest(filename=filename, error="bad row"):
                    path.write_text(shortened + "{\n", encoding="utf-8")
                    with self.assertRaisesRegex(AssertionError, f"{filename}:{report['totals'][field]}:"):
                        self.check_coverage(report, exports)
                path.write_text(original, encoding="utf-8")

            for row, key, label in (
                (report["by_department"][0], "norms_compiled", "by_department.norms_compiled"),
                (report["by_department"][0], "items_compiled", "by_department.Sample.items_compiled"),
                (report["by_kind"], "duty", "by_kind"),
                (report["totals"], "paragraph_coverage_pct", "paragraph_coverage_pct"),
            ):
                with self.subTest(subtotal=label):
                    row[key] += 1
                    with self.assertRaisesRegex(AssertionError, label):
                        self.check_coverage(report, exports)
                    row[key] -= 1


if __name__ == "__main__":
    unittest.main()
