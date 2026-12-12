"""Regression tests for the offline national Z3 report consistency check."""

from __future__ import annotations

import contextlib
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import national_z3_sweep as sweep  # noqa: E402


class ReportSyncTests(unittest.TestCase):
    def setUp(self) -> None:
        temp_dir = Path(self.enterContext(tempfile.TemporaryDirectory()))
        self.artifacts = []
        for output in ("OUT_JSON", "OUT_CSV", "OUT_REPORT"):
            committed = getattr(sweep, output)
            fixture = temp_dir / committed.name
            fixture.write_bytes(committed.read_bytes())
            self.enterContext(patch.object(sweep, output, fixture))
            self.artifacts.append(fixture)

    def check_cli(self, status: int, diagnostic: str = "") -> None:
        before = [(path.read_bytes(), path.stat().st_mtime_ns) for path in self.artifacts]
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()) as stderr:
            self.assertEqual(sweep.main(["--check-committed"]), status, stderr.getvalue())
        if diagnostic:
            self.assertIn(diagnostic, stderr.getvalue())
        else:
            self.assertEqual(stderr.getvalue(), "")
        after = [(path.read_bytes(), path.stat().st_mtime_ns) for path in self.artifacts]
        self.assertEqual(after, before)

    def test_committed_report_matches_json(self) -> None:
        self.check_cli(0)

    def test_report_truncation_and_content_drift(self) -> None:
        report = sweep.OUT_REPORT.read_bytes()
        first_line, _, _ = report.partition(b"\n")
        changed = report.replace(b"300", b"301", 1)
        self.assertNotEqual(changed, report)
        for sample in (b"# junk\n", first_line + b"\n", changed):
            with self.subTest(sample=sample[:10], length=len(sample)):
                sweep.OUT_REPORT.write_bytes(sample)
                self.check_cli(1, "national_300_z3_audit.md is out of sync with z3_findings.json")

    def test_report_encoding_and_line_endings(self) -> None:
        report = sweep.OUT_REPORT.read_bytes()
        cases = (
            (b"\xff" + report, "Invalid UTF-8 in national_300_z3_audit.md"),
            (b"\xef\xbb\xbf" + report, "national_300_z3_audit.md must be UTF-8 (no BOM)"),
            (report.replace(b"\n", b"\r\n"), "national_300_z3_audit.md must be UTF-8 (no BOM)"),
            (report[:-1], "national_300_z3_audit.md must end with trailing newline"),
        )
        for sample, diagnostic in cases:
            with self.subTest(diagnostic=diagnostic, length=len(sample)):
                sweep.OUT_REPORT.write_bytes(sample)
                self.check_cli(1, diagnostic)

    def test_json_change_makes_report_stale_without_changing_csv(self) -> None:
        payload = json.loads(sweep.OUT_JSON.read_bytes())
        # Exercise report rendering without tripping source or distribution checks.
        payload["summary"]["articles_scanned"] += 1
        sweep.OUT_JSON.write_bytes(json.dumps(payload).encode("utf-8"))
        self.assertEqual(sweep.check_committed_outputs(), [
            "national_300_z3_audit.md is out of sync with z3_findings.json",
        ])
        self.check_cli(1, "national_300_z3_audit.md is out of sync with z3_findings.json")

    def test_missing_report_keys_get_clear_diagnostics(self) -> None:
        committed = sweep.OUT_JSON.read_bytes()
        for field in ("articles_scanned", "paragraphs_scanned"):
            with self.subTest(field=field):
                payload = json.loads(committed)
                del payload["summary"][field]
                sweep.OUT_JSON.write_bytes(json.dumps(payload).encode("utf-8"))
                self.check_cli(1, f"from z3_findings.json: missing key '{field}'")

    def test_csv_projection_requires_a_boolean_audit_flag(self) -> None:
        payload = json.loads(sweep.OUT_JSON.read_bytes())
        row = payload["findings"][0]
        for value in (None, "false", 1):
            with self.subTest(value=value):
                if value is None:
                    del row["in_semantic_audit"]
                else:
                    row["in_semantic_audit"] = value
                sweep.OUT_JSON.write_bytes(json.dumps(payload).encode("utf-8"))
                self.check_cli(1, "findings[0].in_semantic_audit must be a boolean")

    def test_invalid_json_gets_clear_diagnostics(self) -> None:
        for sample, diagnostic in (
            (b"{", "Invalid z3_findings.json"),
            (b"\xff", "Invalid z3_findings.json"),
            (b"[]", "z3_findings.json must contain a JSON object"),
            (b'{"summary": {}, "findings": [null]}', "findings must be an array of objects"),
        ):
            with self.subTest(sample=sample):
                sweep.OUT_JSON.write_bytes(sample)
                self.check_cli(1, diagnostic)

    def test_invalid_csv_encoding_gets_clear_diagnostic(self) -> None:
        sweep.OUT_CSV.write_bytes(b"\xff")
        self.check_cli(1, "Invalid UTF-8 in z3_findings.csv")

    def test_invalid_report_field_type_gets_clear_diagnostic(self) -> None:
        payload = json.loads(sweep.OUT_JSON.read_bytes())
        payload["summary"]["articles_scanned"] = None
        sweep.OUT_JSON.write_bytes(json.dumps(payload).encode("utf-8"))
        self.check_cli(1, "Cannot render national_300_z3_audit.md from z3_findings.json")

    def test_invalid_witness_fraction_gets_clear_diagnostic(self) -> None:
        payload = json.loads(sweep.OUT_JSON.read_bytes())
        finding = next(
            finding for finding in payload["findings"]
            if finding["defect_class"] == "class_a_penalty_inversion"
            and finding["novelty_status"] == "new_z3_lean_proved"
        )
        witness = json.loads(finding["z3_witness"])
        witness["heavier_or_high_ceil_fen"] = "1/0"
        finding["z3_witness"] = json.dumps(witness)
        sweep.OUT_JSON.write_bytes(json.dumps(payload).encode("utf-8"))
        self.check_cli(1, "Cannot render national_300_z3_audit.md from z3_findings.json")
