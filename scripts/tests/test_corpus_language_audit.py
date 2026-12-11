#!/usr/bin/env python3
"""Unit tests for the deterministic corpus language audit."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import pathlib
import sys
import tempfile
import unittest
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import audit_corpus_language as audit  # noqa: E402


def entry(law_id, rel, raw, **extra):
    try:
        lines = len(raw.decode("utf-8").splitlines())
    except UnicodeDecodeError:
        lines = 1
    data = {
        "id": law_id,
        "local_file": rel,
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
        "lines": lines,
        "title_zh": law_id,
        "title_en": law_id,
        "norm_level": "nationalLaw",
    }
    data.update(extra)
    return data


class AuditTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self.tmp.name)
        (self.root / "corpus").mkdir()

    def tearDown(self):
        self.tmp.cleanup()

    def write(self, rel, raw):
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)
        return raw

    def manifest(self, corpora, historical=None):
        data = {"schema_version": "0.1.0", "corpora": corpora}
        if historical is not None:
            data["historical_editions"] = historical
        path = self.root / "corpus" / "manifest.json"
        path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        return data

    def kinds(self, report):
        return [(f["law_id"], f["line_no"], f["column"], f["kind"]) for f in report["findings"]]

    def test_clean_corpus_has_no_findings(self):
        raw = self.write("corpus/clean.md", "第一条 甲乙丙。\n第二条 丁戊己。\n".encode("utf-8"))
        manifest = self.manifest([entry("clean", "corpus/clean.md", raw)])
        report = audit.build_report(manifest, self.root)
        self.assertEqual(report["findings"], [])
        self.assertEqual(report["totals"]["findings"], 0)
        self.assertEqual(report["by_kind"], {})

    def test_report_carries_deterministic_disclaimer(self):
        raw = self.write("corpus/clean.md", "第一条 甲。\n".encode("utf-8"))
        manifest = self.manifest([entry("clean", "corpus/clean.md", raw)])
        report = audit.build_report(manifest, self.root)
        self.assertEqual(report["disclaimer"], audit.DISCLAIMER)
        self.assertIn("不构成法律定性、效力判断或漏洞认定", report["disclaimer"])
        self.assertIn("待人工复核线索", report["disclaimer"])
        self.assertEqual(
            audit.render_report(report), audit.render_report(audit.build_report(manifest, self.root))
        )

    def test_dirty_corpus_reports_each_kind_with_position(self):
        text = (
            "\ufeff第一条 甲 乙。 \r\n"
            "第二条\t丙\u200b丁\x07。\n"
            "第三条 金额 １２3 元。\n"
        )
        raw = self.write("corpus/dirty.md", text.encode("utf-8"))
        manifest = self.manifest([entry("dirty", "corpus/dirty.md", raw)])
        report = audit.build_report(manifest, self.root)
        got = self.kinds(report)
        self.assertIn(("dirty", 1, 0, "bom"), got)
        self.assertIn(("dirty", 1, 0, "zero_width"), got)
        self.assertNotIn("consecutive_spaces", [k[3] for k in got])
        self.assertIn(("dirty", 1, 9, "trailing_whitespace"), got)
        self.assertIn(("dirty", 1, 10, "crlf"), got)
        self.assertIn(("dirty", 2, 3, "tab"), got)
        self.assertIn(("dirty", 2, 5, "zero_width"), got)
        self.assertIn(("dirty", 2, 7, "control_char"), got)
        self.assertIn(("dirty", 3, 7, "mixed_digit_width"), got)
        self.assertEqual(report["by_kind"]["tab"], 1)
        self.assertEqual(report["by_kind"]["zero_width"], 2)
        self.assertEqual(report["by_law"]["dirty"]["findings"], len(report["findings"]))

    def test_findings_are_sorted_and_deterministic(self):
        first = self.write("corpus/b.md", "甲\t乙\n".encode("utf-8"))
        second = self.write("corpus/a.md", "丙\u3000丁 \n".encode("utf-8"))
        manifest = self.manifest(
            [
                entry("zeta", "corpus/b.md", first),
                entry("alpha", "corpus/a.md", second),
            ]
        )
        one = audit.render_report(audit.build_report(manifest, self.root))
        two = audit.render_report(audit.build_report(manifest, self.root))
        self.assertEqual(one, two)
        report = json.loads(one)
        keys = [
            (f["law_id"], f["source_file"], f["line_no"], f["kind"], f["column"])
            for f in report["findings"]
        ]
        self.assertEqual(keys, sorted(keys))
        self.assertEqual([k[0] for k in keys], ["alpha", "zeta"])

    def test_historical_editions_excluded(self):
        current = self.write("corpus/current.md", "第一条 甲。\n".encode("utf-8"))
        historical = self.write("corpus/old.md", "旧\t版\u200b本\n".encode("utf-8"))
        manifest = self.manifest(
            [entry("current", "corpus/current.md", current)],
            [entry("current_old", "corpus/old.md", historical)],
        )
        report = audit.build_report(manifest, self.root)
        self.assertEqual(report["findings"], [])
        self.assertNotIn("current_old", report["by_law"])

    def test_bad_manifest_missing_field(self):
        raw = self.write("corpus/x.md", b"x\n")
        bad = entry("x", "corpus/x.md", raw)
        del bad["sha256"]
        with self.assertRaisesRegex(audit.AuditError, "missing field"):
            audit.load_manifest(self._write_manifest({"corpora": [bad]}))

    def test_bad_manifest_not_json(self):
        path = self.root / "corpus" / "manifest.json"
        path.write_bytes(b"not json")
        with self.assertRaisesRegex(audit.AuditError, "Cannot parse manifest"):
            audit.load_manifest(path)

    def test_sha_mismatch_fails_closed(self):
        raw = self.write("corpus/x.md", "甲\n".encode("utf-8"))
        bad = entry("x", "corpus/x.md", raw)
        bad["sha256"] = "0" * 64
        manifest = self.manifest([bad])
        with self.assertRaisesRegex(audit.AuditError, "Checksum mismatch"):
            audit.build_report(manifest, self.root)

    def test_size_and_line_mismatch_fail_closed(self):
        raw = self.write("corpus/x.md", "甲\n乙\n".encode("utf-8"))
        for field, value, pattern in (
            ("bytes", 1, "Size mismatch"),
            ("lines", 1, "Line count mismatch"),
        ):
            with self.subTest(field=field):
                bad = entry("x", "corpus/x.md", raw, **{field: value})
                manifest = self.manifest([bad])
                with self.assertRaisesRegex(audit.AuditError, pattern):
                    audit.build_report(manifest, self.root)

    def test_missing_file_fails_closed(self):
        manifest = self.manifest(
            [
                {
                    "id": "gone",
                    "local_file": "corpus/gone.md",
                    "sha256": "0" * 64,
                    "bytes": 1,
                    "lines": 1,
                    "title_zh": "x",
                    "title_en": "x",
                    "norm_level": "nationalLaw",
                }
            ]
        )
        with self.assertRaisesRegex(audit.AuditError, "Missing corpus file"):
            audit.build_report(manifest, self.root)

    def test_invalid_utf8_fails_closed(self):
        raw = self.write("corpus/x.md", b"\xff\xfe\n")
        manifest = self.manifest([entry("x", "corpus/x.md", raw)])
        with self.assertRaisesRegex(audit.AuditError, "UTF-8 decoding failed"):
            audit.build_report(manifest, self.root)

    def test_check_mode_compares_report_bytes(self):
        raw = self.write("corpus/x.md", "甲\t乙\n".encode("utf-8"))
        manifest_path = self._write_manifest(
            {"corpora": [entry("x", "corpus/x.md", raw)]}
        )
        report_path = self.root / "reports" / "corpus_language_audit.json"
        with mock.patch.object(audit, "MANIFEST", manifest_path), mock.patch.object(
            audit, "REPORT", report_path
        ), mock.patch.object(audit, "ROOT", self.root), contextlib.redirect_stdout(
            io.StringIO()
        ):
            self.assertEqual(audit.main(["--check"]), 1)
            self.assertEqual(audit.main([]), 0)
            self.assertTrue(report_path.exists())
            written = report_path.read_bytes()
            self.assertTrue(written.endswith(b"\n"))
            self.assertNotIn(b"\r", written)
            self.assertFalse(written.startswith(b"\xef\xbb\xbf"))
            self.assertEqual(audit.main(["--check"]), 0)
            report_path.write_bytes(written + b" ")
            self.assertEqual(audit.main(["--check"]), 1)

    def _write_manifest(self, data):
        path = self.root / "corpus" / "manifest.json"
        path.write_text(json.dumps(data, ensure_ascii=False), encoding="utf-8")
        return path


if __name__ == "__main__":
    unittest.main()
