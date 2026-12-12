"""Offline regression tests for per-row national Norm identifier validation."""

import json
import pathlib
import sys
import tempfile
import unittest
from types import SimpleNamespace
from unittest import mock

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1]))

import compile_national_norms as compiler  # noqa: E402
from national_norm_extract import validate_norm  # noqa: E402
from parsers import Article, Paragraph  # noqa: E402


INT_LIMIT = getattr(sys, "get_int_max_str_digits", lambda: 0)()


class TestNormIdentifiers(unittest.TestCase):
    def setUp(self):
        quote = "甲应当及时通知乙。"
        self.row = dict(law_id="demo", article="1", para=1, kind="duty",
                        who="甲", what="通知乙", quote=quote)
        self.article = Article(
            law_id="demo", article_no=1, header_raw="第一条",
            paragraphs=[Paragraph(para_no=i, text=quote, line_no=i) for i in (1, 2)],
            open_texture=[], source_file="demo.md", line_no=1,
        )
        self.digits = "9" * 5000

    @unittest.skipUnless(0 < INT_LIMIT < 5000, "requires a conversion limit below 5000 digits")
    def test_conversion_errors(self):
        huge_int = 10**4999
        for case, (fields, reason) in enumerate([
            (dict(article=self.digits), "invalid_article"),
            (dict(article="1_" + self.digits), "invalid_article"),
            (dict(para=self.digits), "invalid_para"),
            (dict(article=huge_int), "invalid_article"),
            (dict(para=huge_int), "invalid_para"),
        ]):
            with self.subTest(case=case, reason=reason):
                result = validate_norm(self.row | fields, "demo", {"1": self.article})
                self.assertEqual(result, (None, reason))

    def test_compile_continues_after_bad_identifiers(self):
        rows = [
            self.row,
            *[dict(self.row, law_id=value) for value in ([], {}, None, False, 1)],
            dict(self.row, law_id="missing"),
            dict(self.row, article=self.digits),
            dict(self.row, article="1_" + self.digits),
            dict(self.row, para=self.digits),
            dict(self.row, article="第一条", para="02"),
        ]
        meta = dict(law_id="demo", mirror_path="demo.md", department_en="Social",
                    department="社会法", title_zh="合成示例")
        record = SimpleNamespace(mirror_path="demo.md", articles={1: self.article})
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            reports = root / "reports"
            reports.mkdir()
            (reports / "national_300_skeleton_index.json").write_text(
                json.dumps({"statutes": [meta]}), encoding="utf-8")
            source = root / "rows.jsonl"
            source.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
            argv = ["compile", "--input", str(source), "--mirror", tmp, "--no-lean"]
            with (mock.patch.object(compiler, "ROOT", root),
                  mock.patch.object(compiler, "load_live_300_complete", return_value=[record]),
                  mock.patch.object(sys, "argv", argv)):
                self.assertEqual(compiler.main(), 0)
            report = reports / "national_300_norm_coverage.json"
            totals = json.loads(report.read_text(encoding="utf-8"))["totals"]

        self.assertEqual(totals["norms_compiled"], 2)
        self.assertEqual(totals["paragraphs_covered"], 2)
        prefix = "invalid" if 0 < INT_LIMIT < 5000 else "unknown"
        self.assertEqual(totals["rejected_at_compile"], {
            "invalid_law_id": 5, "unknown_law": 1,
            f"{prefix}_article": 2, f"{prefix}_para": 1,
        })
