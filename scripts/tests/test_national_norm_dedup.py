"""Offline regression for national norm consolidation and independent compilation."""

import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import compile_national_norms as compiler
import national_norm_extract as extractor
from parsers import parse_single_markdown

QUOTE = "甲应在三日内通知乙，乙应在七日内答复甲。"
PREFIX = "共同前缀" * 11
LONG_PREFIX = "三日内通知" * 44
A = dict(law_id="demo", article="1", para=1, kind="duty", who="甲", what="通知乙",
         when="三日内", quote=QUOTE, cond=[], exc=[], amt="", scope="")
B = dict(A, who="乙", what="答复甲", when="七日内")


def write_rows(path, rows):
    path.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")


def read_rows(path):
    return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines()]


class NationalNormDedup(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.reports = self.root / "reports"
        self.reports.mkdir()
        meta = dict(law_id="demo", mirror_path="demo.md", title_zh="合成示例",
                    department="示例", department_en="Demo")
        write_rows(self.reports / "national_300_skeleton_index.json", [{"statutes": [meta]}])
        mirror = self.root / meta["mirror_path"]
        mirror.write_text(f"第一条　{QUOTE}{PREFIX}三日内。{PREFIX}七日内。"
                          f"{LONG_PREFIX}甲。{LONG_PREFIX}乙。\n{QUOTE}\n", encoding="utf-8")
        articles = parse_single_markdown("demo", mirror, mirror.name)
        self.live = [SimpleNamespace(mirror_path=mirror.name, articles={a.article_no: a for a in articles})]
        self.art_map = {extractor.art_key(a.article_no): a for a in articles}

    def extract(self, rows, repair=()):
        def accepted(items, model):
            result = []
            for row in items:
                clean, error = extractor.validate_norm(row, "demo", self.art_map)
                self.assertIsNone(error)
                result.append(dict(clean, model=model, prompt="offline"))
            return result

        write_rows(self.root / "batches.jsonl", [
            dict(status="ok", batch_id="demo_b000", law_id="demo", accepted=accepted(rows, "first"))])
        write_rows(self.root / "repair.jsonl", [
            dict(status="ok", repair_id="demo__1", law_id="demo", accepted=accepted(repair, "repair"))])
        argv = ["extract", "--mirror", str(self.root), "--out-dir", str(self.root), "--skip-repair"]
        with patch.object(extractor, "ROOT", self.root), \
                patch.object(extractor, "load_live_300_complete", return_value=self.live), \
                patch.object(extractor, "load_keys", return_value={"deepseek": {}}), \
                patch.object(extractor, "call_llm", side_effect=AssertionError) as call, \
                patch.object(sys, "argv", argv), redirect_stdout(io.StringIO()):
            self.assertEqual(extractor.main(), 0)
            call.assert_not_called()
        return read_rows(self.root / "verified_norms.jsonl")

    def compile_rows(self, rows, rejected=None):
        source = self.root / "direct.jsonl"
        write_rows(source, rows)
        argv = ["compile", "--mirror", str(self.root), "--input", str(source), "--no-lean"]
        with patch.object(compiler, "ROOT", self.root), \
                patch.object(compiler, "load_live_300_complete", return_value=self.live), \
                patch.object(sys, "argv", argv), redirect_stdout(io.StringIO()):
            self.assertEqual(compiler.main(), 0)
        totals = json.loads((self.reports / "national_300_norm_coverage.json").read_text("utf-8"))["totals"]
        catalog = read_rows(self.root / "results/national_300_norms/numeric_penalty_catalog.jsonl")
        self.assertEqual(totals["rejected_at_compile"], rejected or {})
        self.assertEqual(totals["norms_compiled"], len(catalog))
        self.assertEqual(totals["numeric_penalty_rules"], len(catalog))
        self.assertEqual(totals["paragraphs_covered"], len({r["para"] for r in catalog}))
        return catalog

    def check_cases(self, run):
        for other in (B, dict(A, who="乙"), dict(A, what="答复甲"), dict(A, para=2),
                      dict(A, kind="permission"), dict(A, cond=["收到通知"]), dict(A, exc=["已答复"]),
                      dict(A, when="七日内"), dict(A, amt="三元"), dict(A, scope="本地")):
            for rows in ([A, other, A], [other, A, A]):
                with self.subTest(other=other, first=rows[0]):
                    self.assert_rules(run(rows), [A, other])

        quotes = [dict(A, quote=PREFIX + end) for end in ("三日内。", "七日内。")]
        for rows in (quotes, quotes[::-1]):
            with self.subTest(prefix=rows[0]["quote"]):
                self.assert_rules(run(rows), quotes)
        # Differences beyond the old field and list cutoffs must survive validation.
        long_rows = [dict(A, quote=LONG_PREFIX + x) for x in ("甲。", "乙。")]
        for field in ("who", "what", "amt", "when", "scope"):
            long_rows.extend(dict(A, **{field: "长" * 300 + x}) for x in ("甲", "乙"))
        for field in ("cond", "exc"):
            long_rows.extend(dict(A, **{field: ["同"] * 6 + ["长" * 180 + x]}) for x in ("甲", "乙"))
        self.assert_rules(run(long_rows), long_rows)
        self.assert_rules(run([A, A]), [A])
        alias = dict(A, article="第一条", para="01", who=" 甲 ", quote="甲 应" + QUOTE[2:])
        self.assert_rules(run([A, alias]), [A])

    def assert_rules(self, actual, expected):
        self.assertCountEqual([{k: row[k] for k in A} for row in actual], expected)

    def test_numeric_catalog_uses_the_same_quote_normalization(self):
        spaced = dict(A, quote=QUOTE.replace("日", " 日"))
        for rows in ([spaced], [spaced, A], [A, spaced]):
            with self.subTest(rows=rows):
                self.assert_rules(self.compile_rows(rows), rows[:1])
                self.assert_rules(self.compile_rows(self.extract(rows)), rows[:1])

    def test_extract(self):
        self.check_cases(self.extract)

    def test_compile(self):
        self.check_cases(self.compile_rows)

    def test_repair_deduplicates_across_models(self):
        rows = self.extract([A], [A, B])
        self.assert_rules(rows, [A, B])
        self.assertEqual([r["model"] for r in rows], ["first", "repair"])

    def test_invalid_extraction_is_rejected_before_consolidation(self):
        reply = {"norms": [dict(A, quote="不存在的引文。"), dict(A, para=3), A, B]}
        argv = ["extract", "--mirror", str(self.root), "--out-dir", str(self.root),
                "--skip-repair", "--deepseek-workers", "1"]
        with patch.object(extractor, "ROOT", self.root), \
                patch.object(extractor, "load_live_300_complete", return_value=self.live), \
                patch.object(extractor, "load_keys", return_value={"deepseek": {}}), \
                patch.object(extractor, "call_llm", return_value=(reply, "offline")), \
                patch.object(sys, "argv", argv), redirect_stdout(io.StringIO()):
            self.assertEqual(extractor.main(), 0)
        batch, = read_rows(self.root / "batches.jsonl")
        self.assertEqual(batch["rejected_reasons"], dict(quote_mismatch=1, unknown_para=1))
        self.assert_rules(read_rows(self.root / "verified_norms.jsonl"), [A, B])

    def test_invalid_input_does_not_shadow_valid_rules(self):
        rows = [dict(A, quote="不存在的引文。"), dict(A, para=3), dict(A, law_id="missing"),
                dict(A, when=3), A, B]
        self.assert_rules(self.compile_rows(rows, dict(quote_mismatch=1, unknown_para=1,
                                                       unknown_law=1, invalid_qualifier=1)), [A, B])


if __name__ == "__main__":
    unittest.main()
