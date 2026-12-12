"""Unit tests for deterministic anti-hallucination gates in scripts/national_semantic_sweep.py."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from national_batch_audit import StatuteRecord  # noqa: E402
from national_semantic_sweep import export_reports, extract_json_object, normalize_zh, verify_and_merge_candidates  # noqa: E402
from parsers import Article, Paragraph  # noqa: E402
import tempfile


class NationalSemanticSweepGateTests(unittest.TestCase):
    def test_extract_json_object_handles_fences_and_noise(self) -> None:
        raw = '前置说明\n```json\n{"findings": [{"articles": [159], "title": "倒挂"}]}\n```\n结语'
        parsed = extract_json_object(raw)
        self.assertEqual(len(parsed["findings"]), 1)
        self.assertEqual(parsed["findings"][0]["articles"], [159])
        self.assertEqual(extract_json_object("not json at all"), {})

    def test_fail_closed_quote_gate_drops_hallucinations_and_merges_dual_consensus(self) -> None:
        art = Article(
            law_id="test_law",
            article_no=265,
            header_raw="第二百六十五条",
            paragraphs=[
                Paragraph(
                    para_no=1,
                    text="控股股东，是指其出资额占有限责任公司资本总额超过百分之五十的股东；出资额低于百分之五十但足以产生重大影响的股东。",
                    line_no=1,
                )
            ],
            open_texture=[],
            source_file="test.md",
            line_no=1,
        )
        statute = StatuteRecord(
            serial=1,
            department="民法商法",
            title="中华人民共和国公司法",
            short_title="公司法",
            mirror_path="法律/公司法",
            catalog_effective="2024-07-01",
            catalog_repeal="",
            mirror_effective="2024-07-01",
            date_source="mirror",
            repealed_in_mirror=False,
            sha256="0" * 64,
            articles={265: art},
            raw_text_full="",
        )
        by_short = {"公司法": statute}
        valid_quote = "其出资额占有限责任公司资本总额超过百分之五十的股东"
        fake_quote = "本法条文由模型凭空编造且原文根本不存在这句话"

        track_a = {
            "u1": {
                "unit_id": "u1",
                "track": "deepseek",
                "model": "deepseek-reasoner",
                "short_title": "公司法",
                "title": "中华人民共和国公司法",
                "department": "民法商法",
                "error": None,
                "findings": [
                    {
                        "articles": [265],
                        "category": "threshold_gap_or_overlap",
                        "severity": "high",
                        "title": "恰好50%落空",
                        "quote": valid_quote,
                        "counterexample": "50%",
                        "analysis": "漏掉50%",
                        "taxonomy_guess": "legislativeDefect",
                    },
                    {
                        "articles": [265],
                        "category": "logical_contradiction_or_deadlock",
                        "severity": "high",
                        "title": "编造幻觉条文",
                        "quote": fake_quote,
                        "counterexample": "无",
                        "analysis": "无",
                        "taxonomy_guess": "legislativeDefect",
                    },
                ],
            }
        }
        track_b = {
            "u1": {
                "unit_id": "u1",
                "track": "step5",
                "model": "step-5",
                "short_title": "公司法",
                "title": "中华人民共和国公司法",
                "department": "民法商法",
                "error": None,
                "findings": [
                    {
                        "articles": [265],
                        "category": "threshold_gap_or_overlap",
                        "severity": "medium",
                        "title": "持股恰好50%定义真空",
                        "quote": valid_quote,
                        "counterexample": "甲乙各50%",
                        "analysis": "真空",
                        "taxonomy_guess": "legislativeDefect",
                    }
                ],
            }
        }

        cands, stats = verify_and_merge_candidates([track_a, track_b], by_short)
        self.assertEqual(stats["dropped_quote_mismatch"], 1)
        self.assertEqual(len(cands), 1)
        self.assertTrue(cands[0]["dual_model_consensus"])
        self.assertEqual(cands[0]["sources"], ["deepseek", "step5"])
        self.assertEqual(normalize_zh("a \u3000 b\nc"), "abc")

    def test_export_reports_excludes_skeptic_error_fail_closed(self) -> None:
        enriched = [
            {
                "id": "ok1",
                "department": "刑法",
                "short_title": "刑法",
                "articles": [333],
                "primary_article": 333,
                "category": "arithmetic_cliff_or_inversion",
                "headline": "倒挂",
                "quote": "以暴力、威胁方法强迫他人出卖血液的",
                "counterexample": "轻伤低于未致伤",
                "analysis": "分析",
                "sources": ["deepseek", "step5"],
                "dual_model_consensus": True,
                "verdict": "CONFIRMED_HIGH",
                "confidence": 0.94,
                "skeptic_reason": "成立",
                "skeptic_error": None,
            },
            {
                "id": "err1",
                "department": "刑法",
                "short_title": "刑法",
                "articles": [1],
                "primary_article": 1,
                "category": "logical_contradiction_or_deadlock",
                "headline": "超时未审",
                "quote": "为了惩罚犯罪",
                "counterexample": "无",
                "analysis": "无",
                "sources": ["deepseek"],
                "dual_model_consensus": False,
                "verdict": "SKEPTIC_ERROR",
                "confidence": 0.0,
                "skeptic_reason": "",
                "skeptic_error": "HTTP 522",
            },
        ]
        with tempfile.TemporaryDirectory() as tmp:
            summary = export_reports(enriched, {"raw_emitted": 2, "unique_verified_candidates": 2}, 10, Path(tmp))
            self.assertEqual(summary["survived_for_expert_review"], 1)
            self.assertEqual(summary["confirmed_high_priority"], 1)
            self.assertEqual(summary["skeptic_error_count"], 1)


if __name__ == "__main__":
    unittest.main()
