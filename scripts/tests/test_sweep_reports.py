"""Offline coverage and rendering regressions for the national semantic sweep."""

from __future__ import annotations

import json
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from sweep_reports import describe_run, export_reports  # noqa: E402


def unit(uid: str, short: str, articles: list[str], department: str = "刑法") -> dict:
    return {"unit_id": uid, "short_title": short, "article_keys": articles, "department": department}


def finding(short: str, primary: str | int | None, articles: list[str | int]) -> dict:
    return {
        "department": "刑法",
        "short_title": short,
        "quote_article": primary,
        "primary_article": primary or 0,
        "articles": articles,
        "category": "procedure_or_limitation_clash",
        "headline": "测试线索",
        "quote": "测试用引文",
        "counterexample": "测试用事实",
        "verdict": "CONFIRMED_HIGH",
    }


class SweepReportTest(unittest.TestCase):
    def test_partial_run_uses_units_and_discovery_results_even_without_findings(self) -> None:
        all_units = [
            unit("a1", "甲法", ["1", "1_1"]),
            unit("a2", "甲法", ["2"]),
            unit("b1", "乙决定", [], "宪法相关法"),
            unit("c1", "丙法", ["1"]),
            unit("d1", "丁法", ["1"]),
            unit("e1", "戊法", ["1"]),
        ]
        selected = [all_units[0], *all_units[2:]]
        success = {"findings": [], "error": None}
        failure = {"error": "service failure"}
        ds = {"a1": success, "a2": success, "b1": success, "c1": failure, "d1": failure}
        st = {"a1": success, "a2": success, "b1": success, "c1": success, "d1": failure}
        run = describe_run(all_units, selected, ds, st, "test-reasoner", "test-other", 1.25)
        scope = run["scope"]
        self.assertEqual(scope["available_units"], 6)
        self.assertEqual(scope["selected_units"], 5)
        self.assertEqual(scope["selected_statutes"], 5)
        self.assertEqual(scope["selected_whole_statutes"], 4)
        self.assertEqual(scope["selected_articles"], 5)
        self.assertEqual(scope["completed_articles"], 2)
        self.assertEqual(scope["partial_units"], 1)
        self.assertEqual(scope["failed_units"], 1)
        self.assertEqual(scope["missing_units"], 1)
        self.assertEqual(scope["units_with_errors"], 2)
        self.assertEqual(scope["discovery_results"]["deepseek"], {"completed": 2, "failed": 2, "missing": 1})
        self.assertEqual(scope["discovery_results"]["step5"], {"completed": 3, "failed": 1, "missing": 1})
        self.assertEqual(run["live_statutes_scanned"], 1)
        self.assertEqual(run["coherent_units_scanned"], 2)
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            export_reports([], {"raw_emitted": 0}, len(selected), out, run=run)
            self.assertEqual(json.loads((out / "summary.json").read_text(encoding="utf-8"))["scope"], scope)
            for name in ("README.md", "08_criminal.md", "02_constitutional_related.md"):
                report = (out / name).read_text(encoding="utf-8")
                with self.subTest(name=name):
                    self.assertIn("test-other (t=1.25)", report)
                    self.assertIn("双路失败 1 个", report)
                    self.assertNotIn("300 部", report)
            overview = (out / "README.md").read_text(encoding="utf-8")
            self.assertIn("《甲法》选中 1/2 个、双路完成 1/2 个", overview)
            criminal = (out / "08_criminal.md").read_text(encoding="utf-8")
            self.assertIn("4 部选中法源，选中 4 个单元，双路完成 1 个单元", criminal)

    def test_full_selection_counts_same_statute_once(self) -> None:
        units = [unit("a1", "甲法", ["1", "1_1"]), unit("a2", "甲法", ["2"])]
        results = {u["unit_id"]: {"findings": []} for u in units}
        run = describe_run(units, units, results, results, "one", "two", 0.0)
        self.assertEqual(run["coherent_units_scanned"], 2)
        self.assertEqual(run["live_statutes_scanned"], 1)
        self.assertEqual(run["scope"]["completed_articles"], 3)
        self.assertEqual(run["scope"]["selected_whole_statutes"], 1)
        self.assertEqual(run["tracks"], ["one", "two (t=0.0)"])

    def test_render_only_preserves_legacy_summary_and_jsonl_bytes(self) -> None:
        summary = {
            "as_of": "2001-02-03",
            "coherent_units_scanned": 4,
            "tracks": ["recorded-model-a", "recorded-model-b (t=0.1)"],
            "stage2_merge_stats": {"raw_emitted": 8},
        }
        candidate = finding("甲法", 3, [3])
        del candidate["quote_article"]
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            original = {
                "summary.json": ("  " + json.dumps(summary) + "\n\n").encode(),
                "all_screened.jsonl": (json.dumps(candidate) + "\n").encode(),
            }
            for name, data in original.items():
                (out / name).write_bytes(data)
            rendered = export_reports([candidate], {}, 854, out, run=summary, render_only=True)
            self.assertEqual(rendered["coherent_units_scanned"], 4)
            self.assertEqual(rendered["stage2_merge_stats"]["raw_emitted"], 8)
            self.assertEqual(rendered["confirmed_high_priority"], 1)
            for name, data in original.items():
                self.assertEqual((out / name).read_bytes(), data)
            self.assertFalse((out / "survived_candidates.jsonl").exists())
            overview = (out / "README.md").read_text(encoding="utf-8")
            self.assertIn("2001-02-03", overview)
            self.assertIn("recorded-model-b (t=0.1)", overview)
            self.assertIn("反方审查模型**：未记录", overview)
            self.assertIn("摘要记载的法源数**：未记录", overview)
            self.assertIn("摘要记载的单元数**：4", overview)
            self.assertIn("无法判定全量覆盖", overview)
            self.assertIn("原记录未单列引文条号", overview)
            self.assertNotIn("854", overview)

    def test_renders_exact_quote_article_and_unnumbered_decision(self) -> None:
        candidates = [
            finding("甲法", "10_1", [11, "10_1", 10]),
            finding("甲法", 10, [10]),
            finding("乙决定", None, []),
        ]
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            export_reports(candidates, {}, 1, out)
            for name in ("README.md", "08_criminal.md"):
                report = (out / name).read_text(encoding="utf-8")
                with self.subTest(name=name):
                    self.assertIn("**相关条款**：第10条、第10条之1、第11条", report)
                    self.assertLess(report.index("引文对应：第10条）"), report.index("引文对应：第10条之1）"))
                    self.assertIn("《乙决定》全文", report)
                    self.assertIn("引文对应：全文", report)
                    self.assertNotIn("第0条", report)


if __name__ == "__main__":
    unittest.main()
