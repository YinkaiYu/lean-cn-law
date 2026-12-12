"""Offline regression tests for pinned source-file URLs."""

from __future__ import annotations

import importlib.util
import sys
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import national_z3_sweep as z3s  # noqa: E402
from parsers import Article, ArticleId, Paragraph  # noqa: E402

HAS_Z3 = importlib.util.find_spec("z3") is not None
SOURCE_CASES = (
    (1, "法律/民法典/第0001条.md"),
    (999, "法律/生态环境法典/第0999条.md"),
    (ArticleId(133, 1), "法律/刑法/第133条之一.md"),
    (0, "法律/示例全文/全文.md"),
    (0, "法律/示例决定.md"),
    (15, "法律/示例普通法/第015条.md"),
)


def make_article(ano, source, text=""):
    return Article("synthetic", ano, "", [Paragraph(1, text)], [], source, 1)


class SourceLinkTests(unittest.TestCase):
    def test_exact_loaded_paths(self):
        for ano, source in SOURCE_CASES:
            with self.subTest(source=source):
                self.assertEqual(z3s.loaded_article_url(make_article(ano, source)),
                                 f"{z3s.GITHUB_MIRROR_BLOB_BASE}/{source}")

    def test_missing_source_does_not_guess(self):
        with self.assertRaises(AttributeError):
            z3s.loaded_article_url(SimpleNamespace(article_no=1))

    def test_legacy_two_argument_compatibility(self):
        base = z3s.GITHUB_MIRROR_BLOB_BASE
        self.assertEqual(z3s.mirror_article_url("法律/普通法", 15),
                         f"{base}/法律/普通法/第015条.md")
        self.assertEqual(z3s.mirror_article_url("法律/决定.md", 0),
                         f"{base}/法律/决定.md")
        self.assertEqual(z3s.mirror_article_url("法律/刑法", ArticleId(133, 1)),
                         f"{base}/法律/刑法/第133条之1.md")


@unittest.skipUnless(HAS_Z3, "install scripts/search-requirements.txt")
class ScanSourceLinkTests(unittest.TestCase):
    def test_scan_uses_loaded_files_including_primary_age_article(self):

        statutes = []
        index = {}
        expected = {}

        def add_statute(law_id, articles):
            statutes.append(SimpleNamespace(short_title=law_id, department="测试",
                                            articles=articles))
            index[law_id] = {"law_id": law_id, "effective_date": "2026-01-01",
                             "mirror_path": "not-the-loaded-source"}

        # Synthetic D2 clauses exercise all filename shapes through the real sweep.
        for i, (ano, source) in enumerate(SOURCE_CASES):
            law_id = f"synthetic_{i}"
            art = make_article(ano, source, "授权期限不得超过一年，期限届满的三个月以前报告。")
            add_statute(law_id, {ano: art})
            expected[(law_id, "deadline-unsat", f"/cn/law/{law_id}/art{ano}")] = source

        # D1 uses the eligibility article, not the dismissal or last iterated article.
        primary = "法律/示例年龄法/第0001条.md"
        add_statute("synthetic_age", {
            1: make_article(1, primary, "担任人员应当在六十五周岁以下。"),
            2: make_article(2, "法律/示例年龄法/第0002条.md", "年满六十五周岁的，应当免职。"),
            3: make_article(3, "法律/示例年龄法/第0003条.md", "其他规定。"),
        })
        expected[("synthetic_age", "age-boundary-overlap", "/cn/law/synthetic_age/art1")] = primary
        catalog = dict(numeric_catalog_rows=0, numeric_catalog_laws=0,
                       numeric_catalog_article_keys=set(), tension_candidates_rows=0,
                       tension_period_pairs_screened=0)
        with (
            patch("build_national_skeleton.load_live_300_complete", return_value=statutes),
            patch.object(z3s, "load_index_map", return_value=index),
            patch.object(z3s, "load_semantic_audit_records", return_value=[]),
            patch.object(z3s, "load_catalog_stats", return_value=catalog),
            patch.object(z3s, "mirror_article_url", side_effect=AssertionError("filename guess")),
            patch.object(Path, "read_text", side_effect=AssertionError("unexpected file read")),
        ):
            findings = z3s.run_national_z3_sweep(Path("unused"))["findings"]
        self.assertEqual(len(findings), len(expected))
        actual = {(f["law_id"], f["kind"], f["provision_id"]): f["official_url"] for f in findings}
        self.assertEqual(actual, {k: f"{z3s.GITHUB_MIRROR_BLOB_BASE}/{v}" for k, v in expected.items()})


if __name__ == "__main__":
    unittest.main()
