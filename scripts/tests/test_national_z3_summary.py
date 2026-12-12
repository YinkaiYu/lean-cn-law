"""Regression tests for the offline national Z3 summary and benchmark checks."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import national_z3_sweep as sweep  # noqa: E402


class SummaryIntegrityTests(unittest.TestCase):
    def setUp(self) -> None:
        self.payload = json.loads(sweep.OUT_JSON.read_bytes())
        self.summary = self.payload["summary"]
        self.findings = self.payload["findings"]
        directory = Path(self.enterContext(tempfile.TemporaryDirectory()))
        for field in ("OUT_JSON", "OUT_CSV"):
            committed = getattr(sweep, field)
            path = directory / committed.name
            path.write_bytes(committed.read_bytes())
            self.enterContext(patch.object(sweep, field, path))

    def check_modified_artifacts(self, *diagnostics: str) -> None:
        sweep.OUT_JSON.write_bytes(sweep.render_json_text(self.payload).encode("utf-8"))
        sweep.OUT_CSV.write_bytes(sweep.render_csv_text(self.findings).encode("utf-8"))
        errors = sweep.check_committed_outputs()
        self.assertNotIn("z3_findings.csv is out of sync with z3_findings.json", errors)
        for diagnostic in diagnostics:
            self.assertTrue(any(diagnostic in error for error in errors), errors)

    def test_committed_summary_and_benchmarks_are_valid(self) -> None:
        self.assertEqual(sweep.check_committed_outputs(), [])

    def test_summary_header_drift(self) -> None:
        for field in ("schema_version", "as_of", "pinned_mirror_commit"):
            with self.subTest(field=field), patch.dict(self.summary, {field: "wrong"}):
                self.check_modified_artifacts(f"summary.{field}")

    def test_summary_statistics_drift(self) -> None:
        fields = (
            "by_defect_class", "by_novelty_status", "by_department", "by_taxonomy",
            "total_findings", "z3_only_missed_by_dual_llm",
        )
        for field in fields:
            value = {} if field.startswith("by_") else self.summary[field] + 1
            with self.subTest(field=field), patch.dict(self.summary, {field: value}):
                self.check_modified_artifacts(f"summary.{field}")

    def test_boolean_cannot_replace_integer_count(self) -> None:
        counts = self.summary["by_taxonomy"]
        self.assertEqual(counts["interpretiveGap"], 1)
        counts["interpretiveGap"] = True
        self.check_modified_artifacts("summary.by_taxonomy")

    def test_forged_complete_recall_and_percentage_drift(self) -> None:
        recall = self.summary["benchmark_recall"]
        with patch.dict(recall, {"reproduced": 1, "expected": 1}):
            self.check_modified_artifacts("benchmark_recall.reproduced", "benchmark_recall.expected")
        recall["recall_pct"] = 99.99
        self.check_modified_artifacts("benchmark_recall.recall_pct")

    def test_same_count_duplicate_cannot_replace_a_benchmark(self) -> None:
        first, second, *_ = (
            index for index, finding in enumerate(self.findings)
            if finding["novelty_status"] == "known_reproduced"
            and finding["defect_class"] == "class_a_penalty_inversion"
        )
        duplicate = dict(self.findings[first], id="000000000000")
        self.findings[second] = duplicate
        self.check_modified_artifacts("benchmark_recall: duplicate", "benchmark_recall: missing")

    def test_benchmark_citation_and_lean_declaration_match_identity(self) -> None:
        first, second, *_ = (
            finding for finding in self.findings
            if finding["novelty_status"] == "known_reproduced"
        )
        self.assertTrue(first["citation_zh"].endswith("第1款"))
        first["citation_zh"] = first["citation_zh"].removesuffix("第1款") + "第9款"
        first["lean_decl"] = second["lean_decl"]
        self.check_modified_artifacts("benchmark_recall", "citation_zh", "lean_decl")

    def test_benchmark_paragraph_cannot_be_changed_or_removed_in_both_fields(self) -> None:
        benchmark = next(
            finding for finding in self.findings
            if finding["provision_id"] == "/cn/law/cn_03_006/art56/p1"
            and finding["novelty_status"] == "known_reproduced"
        )
        provision = benchmark["provision_id"].removesuffix("/p1")
        citation = benchmark["citation_zh"].removesuffix("第1款")
        for provision_suffix, citation_suffix in (("/p999", "第999款"), ("", "")):
            with self.subTest(provision_suffix=provision_suffix), patch.dict(benchmark, {
                "provision_id": provision + provision_suffix,
                "citation_zh": citation + citation_suffix,
            }):
                self.check_modified_artifacts("benchmark_recall", "provision_id", "citation_zh")
