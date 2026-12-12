"""Offline evidence and grouping regressions for the national semantic sweep."""

from __future__ import annotations

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from national_batch_audit import StatuteRecord  # noqa: E402
from parsers import Article, ArticleId, Paragraph  # noqa: E402
from sweep_evidence import build_context, format_article, verify_and_merge_candidates  # noqa: E402


MAIN_TEXT = "适用普通条款的当事人应当遵守第一项规定。"
INSERTED_TEXT = "适用新增条款的当事人应当遵守第二项规定。"


def statute(articles, raw=""):
    return StatuteRecord(
        serial=1, department="经济法", title="测试法", short_title="测试法",
        mirror_path="test.md", catalog_effective="2024-01-01", catalog_repeal="",
        mirror_effective="", date_source="catalog", repealed_in_mirror=False, sha256="",
        articles={
            number: Article(
                law_id="测试法", article_no=number, header_raw=format_article(str(number)),
                paragraphs=[Paragraph(para_no=1, text=text, line_no=1)],
                open_texture=[], source_file="test.md", line_no=1,
            )
            for number, text in articles.items()
        },
        raw_text_full=raw,
    )


def finding(articles, quote, title="义务相冲突", case="甲同时承担相反的义务", analysis="两个条件同时成立"):
    return {
        "articles": articles,
        "quote": quote,
        "title": title,
        "counterexample": case,
        "analysis": analysis,
        "severity": "medium",
        "category": "threshold_gap_or_overlap",
    }


def track(name, findings, unit="unit"):
    return {
        unit: {"short_title": "测试法", "track": name, "model": f"model-{name}", "findings": findings}
    }


class SweepEvidenceTests(unittest.TestCase):
    def setUp(self):
        self.by_short = {"测试法": statute({10: MAIN_TEXT, ArticleId(10, 1): INSERTED_TEXT})}

    def test_inserted_article_keeps_exact_location_and_related_main_article(self):
        ct = track("alpha", [finding([10, "第十条之一", "第十条之十", 201], INSERTED_TEXT)])
        candidates, stats = verify_and_merge_candidates([ct], self.by_short)
        candidate, = candidates
        self.assertEqual(stats["verified_verbatim"], 1)
        self.assertEqual(candidate["articles"], [10, "10_1"])
        self.assertEqual(candidate["primary_article"], "10_1")
        self.assertEqual(candidate["quote_article"], "10_1")
        self.assertEqual(format_article(candidate["quote_article"]), "第10条之1")
        self.assertEqual(build_context(candidate, self.by_short),
                         f"【第10条】{MAIN_TEXT}\n【第10条之1】{INSERTED_TEXT}")

    def test_fallback_recovers_unique_article_without_accepting_cross_article_quote(self):
        across = MAIN_TEXT[-8:] + INSERTED_TEXT[:8]
        ct = track("alpha", [finding(10, INSERTED_TEXT), finding(["10_1"], across)])
        candidates, stats = verify_and_merge_candidates([ct], self.by_short)
        candidate, = candidates
        self.assertEqual(candidate["articles"], [10, "10_1"])
        self.assertEqual(candidate["quote_article"], "10_1")
        self.assertEqual(stats["dropped_quote_mismatch"], 1)

    def test_ambiguous_repeat_needs_one_explicit_matching_article(self):
        quote = "当事人应当遵守现行规定。"
        self.by_short = {"测试法": statute({10: MAIN_TEXT + quote, ArticleId(10, 1): INSERTED_TEXT + quote})}
        ct = track("alpha", [finding([], quote), finding([10, "10_1"], quote),
                              finding("第10条之一", quote), finding([True, "错误第10条"], quote)])
        candidates, stats = verify_and_merge_candidates([ct], self.by_short)
        candidate, = candidates
        self.assertEqual(stats["dropped_ambiguous_quote"], 3)
        self.assertEqual(candidate["quote_article"], "10_1")

    def test_distinct_quotes_or_problems_never_create_consensus(self):
        other = "实际实施中还应同时满足下列现行规定。"
        self.by_short = {"测试法": statute({10: MAIN_TEXT + other, ArticleId(10, 1): INSERTED_TEXT})}
        for different in [
            finding([10], other),
            finding(["10_1"], INSERTED_TEXT),
            finding([10], MAIN_TEXT, title="申请期限冲突", case="甲申请期限已经届满"),
            finding([10], MAIN_TEXT, analysis="两个条件不能同时成立"),
        ]:
            with self.subTest(different=different):
                candidates, stats = verify_and_merge_candidates([
                    track("alpha", [finding([10], MAIN_TEXT)]), track("beta", [different]),
                ], self.by_short)
                self.assertEqual(len(candidates), 2)
                self.assertEqual(stats["dual_model_consensus_count"], 0)

    def test_sources_and_examples_survive_grouping_in_any_input_order(self):
        left = finding([10], MAIN_TEXT, "恰好50%落空", "50%", "漏掉50%")
        right = finding([10], MAIN_TEXT[:4] + " \n" + MAIN_TEXT[4:],
                        "持股恰好50%定义真空", "甲乙各50%", "真空")
        alpha = track("alpha", [left, left, finding(["10_1"], INSERTED_TEXT)], "z") | track("alpha", [left], "a")
        beta = track("beta", [right])
        single, single_stats = verify_and_merge_candidates([alpha], self.by_short)
        self.assertEqual(len(single), 2)
        self.assertEqual(single_stats["dual_model_consensus_count"], 0)
        candidates, stats = verify_and_merge_candidates([alpha, beta], self.by_short)
        reverse = {key: {**rec, "findings": rec["findings"][::-1]}
                   for key, rec in reversed(alpha.items())}
        self.assertEqual((candidates, stats), verify_and_merge_candidates([beta, reverse], self.by_short))
        combined = candidates[0]
        self.assertTrue(combined["dual_model_consensus"])
        self.assertEqual(combined["sources"], ["alpha", "beta"])
        self.assertEqual({p["quote"] for p in combined["evidence"]}, {left["quote"], right["quote"]})
        self.assertEqual({p["counterexample"] for p in combined["evidence"]}, {"50%", "甲乙各50%"})
        self.assertEqual({p["unit_id"] for p in combined["evidence"]}, {"a", "z", "unit"})

    def test_matching_threshold_does_not_override_conflicting_analysis(self):
        a = finding([10], MAIN_TEXT, "恰好50%落空", "50%", "无表决资格，仍有召集权")
        b = finding([10], MAIN_TEXT, "持股恰好50%定义真空", "甲持股50%", "有表决资格，无召集权")
        for other in (b, dict(a, taxonomy_guess="constructiveLeave")):
            candidates, stats = verify_and_merge_candidates([
                track("alpha", [a]), track("beta", [other]),
            ], self.by_short)
            self.assertEqual(len(candidates), 2)
            self.assertEqual(stats["dual_model_consensus_count"], 0)

    def test_generic_boundary_does_not_connect_distinct_specific_problems(self):
        general = finding([10], MAIN_TEXT, "恰好50%落空", "50%", "漏掉50%")
        one = finding([10], MAIN_TEXT, "表决恰好50%落空", "赞成票恰好50%", "表决不成立")
        two = finding([10], MAIN_TEXT, "持股恰好50%定义真空", "甲乙各50%", "定义不成立")
        candidates, stats = verify_and_merge_candidates([
            track("alpha", [general]), track("beta", [one, two]),
        ], self.by_short)
        self.assertEqual(len(candidates), 3)
        self.assertEqual(stats["dual_model_consensus_count"], 0)

    def test_unnumbered_decision_has_body_evidence_and_no_numbered_location(self):
        raw = "---\ntitle: 元数据不能当作官方条文原文\n---\n" + INSERTED_TEXT
        for record in (statute({0: INSERTED_TEXT}, raw), statute({}, raw)):
            with self.subTest(article_keys=list(record.articles)):
                self.by_short = {"测试法": record}
                candidates, stats = verify_and_merge_candidates([
                    track("alpha", [finding([0, 10], INSERTED_TEXT), finding(0, "元数据不能当作官方条文原文")]),
                ], self.by_short)
                candidate, = candidates
                self.assertEqual(stats["dropped_quote_mismatch"], 1)
                self.assertEqual(candidate["articles"], [])
                self.assertEqual(candidate["primary_article"], 0)
                self.assertIsNone(candidate["quote_article"])
                self.assertEqual(format_article(candidate["primary_article"]), "全文")
                self.assertEqual(build_context(candidate, self.by_short), INSERTED_TEXT)

    def test_context_limit_keeps_the_matched_quote(self):
        self.by_short = {"测试法": statute({9: "前" * 17000, 10: "前" * 17000 + MAIN_TEXT})}
        candidates, _ = verify_and_merge_candidates([track("alpha", [finding([9, 10], MAIN_TEXT)])], self.by_short)
        candidate, = candidates
        context = build_context(candidate, self.by_short)
        self.assertTrue(context.startswith("【第10条】"))
        self.assertIn(MAIN_TEXT, context)
        self.assertLessEqual(len(context), 16000)


if __name__ == "__main__":
    unittest.main()
