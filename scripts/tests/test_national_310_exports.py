"""Tests for independently reconciling the national static audit exports."""

from __future__ import annotations

import csv
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from check_national_310_exports import check_exports  # noqa: E402


class National310ExportTests(unittest.TestCase):
    def setUp(self) -> None:
        self.export_dir = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.csv_path = self.export_dir / "faults.csv"
        self.jsonl_path = self.export_dir / "faults.jsonl"
        self.summary_path = self.export_dir / "summary.json"
        first_row = {
            "id": "000000000001",
            "family": "reference",
            "kind": "refToInactive",
            "basis": "proved",
            "department": "民法商法",
            "citation": "《示例法》第一条",
            "official_url": "https://example.test/statute",
            "words": '第一句, "引文"\n第二句',
            "target_citation": "《旧示例法》",
            "explanation": "示例说明",
            "lean_decl": "Audit.example",
            "as_of": "2026-01-02",
        }
        self.rows = [
            first_row,
            {
                **first_row,
                "id": "000000000002",
                "kind": "staleName",
                "family": "outdated",
                "basis": "mechanical",
                "department": "行政法",
                "target_citation": "",
                "lean_decl": "",
            },
        ]
        self.columns = list(first_row)
        self.summary = {
            "as_of": "2026-01-02",
            "total_faults": 2,
            "fault_counts_by_family": {"outdated": 1, "reference": 1},
            "fault_counts_by_kind": {"staleName": 1, "refToInactive": 1},
            "fault_counts_by_basis": {"mechanical": 1, "proved": 1},
            "fault_counts_by_department": {"民法商法": 1, "行政法": 1},
            "seeded_mutation_recall": {"overall_recall": 1.0},
        }
        self.write_csv(self.rows)
        self.write_jsonl(self.rows)
        self.write_summary(self.summary)

    def write_csv(self, rows: list[dict[str, str]]) -> None:
        with self.csv_path.open("w", encoding="utf-8", newline="") as stream:
            writer = csv.DictWriter(stream, fieldnames=self.columns, lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)

    def write_jsonl(self, rows: list[dict]) -> None:
        with self.jsonl_path.open("w", encoding="utf-8", newline="\n") as stream:
            for row in rows:
                stream.write(json.dumps(row, ensure_ascii=False) + "\n")

    def write_summary(self, summary: dict) -> None:
        self.summary_path.write_text(json.dumps(summary, ensure_ascii=False), encoding="utf-8")

    def test_quoted_multiline_fields_and_shuffled_row_order(self) -> None:
        self.write_csv(list(reversed(self.rows)))
        self.assertEqual(check_exports(self.export_dir), (2, "2026-01-02"))

    def test_zero_fault_exports(self) -> None:
        self.write_csv([])
        self.write_jsonl([])
        summary = {key: {} if key.startswith("fault_counts_by_") else value for key, value in self.summary.items()}
        self.write_summary({**summary, "total_faults": 0})
        self.assertEqual(check_exports(self.export_dir), (0, "2026-01-02"))

    def test_missing_and_duplicate_rows_in_each_export(self) -> None:
        for filename, write in (("faults.csv", self.write_csv), ("faults.jsonl", self.write_jsonl)):
            with self.subTest(filename=filename):
                write(self.rows[:1])
                with self.assertRaisesRegex(ValueError, rf"missing from {filename}: \['000000000002'\]"):
                    check_exports(self.export_dir)
                write([*self.rows, self.rows[0]])
                with self.assertRaisesRegex(ValueError, rf"{filename}:\d+: duplicate fault ID '000000000001'"):
                    check_exports(self.export_dir)
                write(self.rows)

    def test_matching_omissions_are_detected_by_summary_total(self) -> None:
        self.write_csv(self.rows[:1])
        self.write_jsonl(self.rows[:1])
        with self.assertRaisesRegex(ValueError, "total_faults expected 1, got 2"):
            check_exports(self.export_dir)

    def test_invalid_fault_id(self) -> None:
        self.write_jsonl([self.rows[0], {**self.rows[1], "id": "not-a-fault-id"}])
        with self.assertRaisesRegex(ValueError, r"faults\.jsonl:2: invalid fault ID"):
            check_exports(self.export_dir)

    def test_each_non_id_field_is_compared(self) -> None:
        for field in self.columns[1:]:
            with self.subTest(field=field):
                self.write_jsonl([self.rows[0], {**self.rows[1], field: "changed"}])
                with self.assertRaisesRegex(ValueError, rf"000000000002.*fields {field}$"):
                    check_exports(self.export_dir)

    def test_same_row_date_drift_in_both_exports_is_detected_by_summary(self) -> None:
        rows = [self.rows[0], {**self.rows[1], "as_of": "2026-01-03"}]
        self.write_csv(rows)
        self.write_jsonl(rows)
        with self.assertRaisesRegex(ValueError, r"summary\.json: as_of.*000000000002"):
            check_exports(self.export_dir)

    def test_invalid_summary_date(self) -> None:
        self.write_summary({**self.summary, "as_of": "2026-02-30"})
        with self.assertRaisesRegex(ValueError, "expected an as_of date"):
            check_exports(self.export_dir)

    def test_group_drift_with_unchanged_total_in_every_dimension(self) -> None:
        for field in ("family", "kind", "basis", "department"):
            key = f"fault_counts_by_{field}"
            with self.subTest(field=field):
                label = self.rows[0][field]
                self.write_summary({**self.summary, key: {label: 2}})
                with self.assertRaisesRegex(ValueError, f"{key} mismatch"):
                    check_exports(self.export_dir)

    def test_rejects_non_integer_totals_and_group_counts(self) -> None:
        self.write_summary({**self.summary, "total_faults": 2.0})
        with self.assertRaisesRegex(ValueError, "total_faults expected 2"):
            check_exports(self.export_dir)
        self.write_summary({**self.summary, "fault_counts_by_basis": {"proved": True, "mechanical": 1}})
        with self.assertRaisesRegex(ValueError, "fault_counts_by_basis must map labels to integer counts"):
            check_exports(self.export_dir)

    def test_malformed_csv(self) -> None:
        header = ",".join(self.columns)
        for contents, error in (
            ("id,id\n", "expected CSV header"),
            (f"{header}\n000000000001,short\n", "expected 12 CSV fields, got 2"),
            (f'{header}\n"unterminated', "invalid CSV"),
        ):
            with self.subTest(error=error):
                self.csv_path.write_text(contents, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, error):
                    check_exports(self.export_dir)

    def test_malformed_jsonl(self) -> None:
        for contents, error in (
            (b"{broken\n", "Expecting property name"),
            (b"[]\n", "expected a JSON object"),
            (b"\n", "Expecting value"),
            (b'{"id":"000000000001","id":"000000000001"}\n', "duplicate JSON key 'id'"),
            (b"\xff\n", "invalid UTF-8"),
        ):
            with self.subTest(error=error):
                self.jsonl_path.write_bytes(contents)
                with self.assertRaisesRegex(ValueError, error):
                    check_exports(self.export_dir)

        for row, error in (
            ({"id": self.rows[0]["id"]}, "missing="),
            ({**self.rows[0], "extra": ""}, "extra=.*extra"),
            ({**self.rows[0], "words": None}, "expected string for field 'words'"),
        ):
            with self.subTest(error=error):
                self.write_jsonl([row])
                with self.assertRaisesRegex(ValueError, error):
                    check_exports(self.export_dir)

    def test_malformed_summary(self) -> None:
        for contents, error in (
            ("{", "Expecting property name"),
            ("[" * 10000 + "]" * 10000, "JSON nesting too deep"),
            ("[]", "expected a JSON object"),
            ('{"total_faults":2,"total_faults":2}', "duplicate JSON key 'total_faults'"),
            ('{"seeded_mutation_recall":NaN}', "invalid JSON constant 'NaN'"),
        ):
            with self.subTest(error=error):
                self.summary_path.write_text(contents, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, rf"summary\.json: {error}"):
                    check_exports(self.export_dir)

    def test_cli_reports_failure_to_stderr_with_nonzero_exit(self) -> None:
        self.summary_path.unlink()
        result = subprocess.run(
            [sys.executable, "-B", str(ROOT / "scripts" / "check_national_310_exports.py"),
             "--export-dir", str(self.export_dir)],
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stdout, "")
        self.assertIn("Export check failed", result.stderr)
        self.assertIn("summary.json", result.stderr)


if __name__ == "__main__":
    unittest.main()
