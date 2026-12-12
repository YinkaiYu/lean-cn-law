"""Exercise the sweep with offline providers, including warm and cold starts."""

import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import national_semantic_sweep as sweep
from national_batch_audit import StatuteRecord
from parsers import Article, ArticleId, Paragraph


QUOTE = "样本内新设条款的独立正文，不能归到前一条。"
FINDING = dict(articles=["10_1"], title="样本标题", category="procedure_or_limitation_clash",
               quote=QUOTE, counterexample="样本事实", analysis="样本分析",
               taxonomy_guess="interpretiveGap", severity="medium")
REVIEW = dict(confidence=0, verdict="PLAUSIBLE_NEEDS_EXPERT", taxonomy="interpretiveGap",
              skeptic_reason="仍需人工核验", refined_title="")
CONFIG = dict(api_key="mock", base_url="mock", model="reviewer")


def source():
    def article(key, text):
        return Article("demo", key, "demo", [Paragraph(para_no=1, text=text, line_no=1)], [], "demo", 1)

    inserted = ArticleId(10, 1)
    return StatuteRecord(
        1, "经济法", "样本", "样本", "demo", "2024-01-01", "", "", "catalog", False, "",
        articles={10: article(10, "邻近条款"), inserted: article(inserted, QUOTE)},
    )


class SweepRuntimeTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.units, self.by_short = sweep.build_units([source()], max_arts_per_unit=1, chunk_size=1)
        self.config = {"deepseek": CONFIG, "step": CONFIG}
        self.review_path = self.root / "review.jsonl"
        self.scan_path = self.root / "scan.jsonl"
        record = dict(short_title="样本", track="deepseek", model="A", findings=[FINDING])
        self.candidates, _ = sweep.verify_and_merge_candidates([{"u": record}], self.by_short)
        silent = patch.object(sweep, "log")
        silent.start()
        self.addCleanup(silent.stop)

    def scan(self, units, **changes):
        kwargs = dict(track_name="step5", units=units, api_cfg=CONFIG, temperature=0.7,
                      max_tokens=1024, workers=1, checkpoint_path=self.scan_path)
        return sweep.run_scan_track(**(kwargs | changes))

    def review(self, candidates=None):
        return sweep.run_adversarial_skeptic(
            candidates=candidates or self.candidates, by_short=self.by_short, keys_cfg=self.config,
            checkpoint_path=self.review_path, workers=1,
        )[0]

    def test_bad_output_is_an_error_not_an_empty_success(self):
        unit = self.units[0]
        bad = ["not json", "{}", "[]", '[{"findings": []}]', '{"findings": null}',
               '{"findings": "none"}', '{"findings":[1]}', '{"findings":[{}]}',
               '{"findings":null,"findings":[]}', '{"findings":[],"note":NaN}',
               json.dumps({"findings": [dict(FINDING, extra=float("nan"))]}),
               json.dumps({"findings": [dict(FINDING, analysis="\ud800")]}),
               *[json.dumps({"findings": [FINDING, dict(FINDING, **bad_fields)]})
                 for bad_fields in (dict(articles=[True]), dict(articles=["broken"]), dict(quote="x"),
                                    dict(category="wrong"), dict(severity="wrong"), dict(taxonomy_guess="wrong"))],
               json.dumps({"findings": [FINDING] * 6})]
        with patch.object(sweep, "call_chat_api") as api:
            for content in bad:
                with self.subTest(content=content):
                    api.return_value = content, {}
                    records = self.scan([unit])
                    self.assertTrue(records[unit["unit_id"]]["error"])
                    _, stats = sweep.verify_and_merge_candidates([records], self.by_short)
                    self.assertEqual(stats["unit_errors"], 1)
            api.return_value = '{"findings":[]}', {"tokens": float("inf")}
            self.assertTrue(self.scan([unit])[unit["unit_id"]]["error"])
            api.return_value = '{"findings":[]}', {}
            self.assertIsNone(self.scan([unit])[unit["unit_id"]]["error"])
            self.scan([unit])
            self.assertEqual(api.call_count, len(bad) + 2)

    def test_review_errors_are_retryable_and_zero_is_preserved(self):
        with patch.object(sweep, "call_chat_api") as api:
            for content in ["not json", "{}", json.dumps(dict(REVIEW, verdict="unknown")),
                            json.dumps(dict(REVIEW, verdict="CONFIRMED_HIGH", taxonomy="falsePositive")),
                            json.dumps(dict(REVIEW, skeptic_reason="\ud800")),
                            *[json.dumps(dict(REVIEW, confidence=x))
                              for x in (-1, 1.01, True, None, "0.5", float("inf"), float("nan"))]]:
                api.return_value = content, {}
                row = self.review()
                self.assertEqual(row["verdict"], "SKEPTIC_ERROR")
                self.assertTrue(row["skeptic_error"])
                summary = sweep.export_reports([row], {}, 1, self.root / "bad")
                self.assertEqual(summary["skeptic_error_count"], 1)
                self.assertEqual(summary["survived_for_expert_review"], 0)
            api.return_value = json.dumps(REVIEW), {}
            good = self.review()
            self.assertIsNone(good["skeptic_error"])
            self.assertEqual(good["confidence"], 0)
            api.reset_mock()
            self.assertEqual(self.review(), good)
            api.assert_not_called()
        self.assertEqual(sweep.validate_review(dict(REVIEW, confidence=1))["confidence"], 1)

    def test_scan_reuse_is_scoped_to_request(self):
        a, b = self.units
        legacy = dict(unit_id=a["unit_id"], findings=[], error=None)
        self.scan_path.write_text(json.dumps(legacy) + "\n", encoding="utf-8")
        with patch.object(sweep, "call_chat_api", return_value=('{"findings":[]}', {})) as api:
            initial = self.scan([a, b])
            self.assertEqual(api.call_count, 2)
            api.reset_mock()
            self.assertEqual(list(self.scan([b, a])), list(reversed(initial)))
            self.assertEqual(list(self.scan([a])), [a["unit_id"]])
            api.assert_not_called()
            self.scan([dict(a, text="changed"), b])
            self.scan([a, b])
            self.assertEqual(api.call_count, 1)
            self.scan([a], temperature=0.4)
            self.scan([a], api_cfg=dict(CONFIG, model="other"))
            self.scan([a], max_tokens=800)
            with patch.object(sweep, "SCAN_SYSTEM_PROMPT", "changed"):
                self.scan([a])
            self.assertEqual(api.call_count, 5)
            self.assertEqual(self.scan([a, b]), initial)

    def test_interrupted_checkpoint_does_not_hide_earlier_or_later_units(self):
        a, b = self.units
        with patch.object(sweep, "call_chat_api", return_value=('{"findings":[]}', {})) as api:
            self.scan([a])
            valid = self.scan_path.read_bytes()
            for tail in (valid.rstrip(), valid + b'{"a":"\xe4\xb8'):
                self.scan_path.write_bytes(tail)
                api.reset_mock()
                self.scan([a, b])
                self.scan([a, b])
                self.assertEqual(api.call_count, 1)

    def test_review_cache_binds_content_context_and_model(self):
        c = self.candidates[0]
        self.review_path.write_text(json.dumps(dict(REVIEW, id=c["id"])) + "\n", encoding="utf-8")
        with patch.object(sweep, "call_chat_api", return_value=(json.dumps(REVIEW), {})) as api:
            original = self.review()
            self.assertEqual(api.call_count, 1)
            prompt = api.call_args.kwargs["user_prompt"]
            self.assertIn("第10条之1", prompt)
            self.assertIn("邻近条款", prompt)
            self.assertNotIn("deepseek", prompt)
            changed = dict(c, evidence=[dict(c["evidence"][0], analysis="changed")])
            self.review([changed])
            self.assertIn("changed", api.call_args.kwargs["user_prompt"])
            self.assertNotEqual(prompt, api.call_args.kwargs["user_prompt"])
            self.assertEqual(self.review(), original)
            self.assertEqual(api.call_count, 2)
            self.by_short["样本"].articles[10].paragraphs[0].text = "变更后的相邻条文"
            self.review()
            self.config["step"] = dict(CONFIG, model="new")
            self.review()
            with patch.object(sweep, "SKEPTIC_SYSTEM_PROMPT", "changed"):
                self.review()
            self.assertEqual(api.call_count, 5)

    def test_cli_partial_and_render_only(self):
        full, out = self.root / "full", self.root / "limited"
        keys = self.root / "config.json"
        keys.write_text(json.dumps(self.config), encoding="utf-8")
        args = ["sweep", "--mirror", "mock", "--keys-file", str(keys), "--checkpoint-dir", str(self.root)]
        def reply(**kw):
            if kw["system_prompt"] == sweep.SKEPTIC_SYSTEM_PROMPT:
                return json.dumps(REVIEW), {}
            return json.dumps({"findings": [FINDING]}), {}

        with patch.object(sweep, "load_national_310", return_value=([source()], None)), \
                patch.object(sweep, "DEFAULT_REPORT_DIR", full), \
                patch.object(sweep, "call_chat_api", side_effect=reply) as api:
            with patch.object(sys, "argv", args):
                self.assertEqual(sweep.main(), 0)
            original = {p.name: p.read_bytes() for p in full.iterdir()}
            self.assertEqual(json.loads(original["summary.json"])["confirmed_high_priority"], 0)
            self.assertEqual(json.loads(original["summary.json"])["survived_for_expert_review"], 1)
            self.assertEqual(api.call_count, 3)
            api.reset_mock()
            with patch.object(sys, "argv", ["sweep", "--render-only"]), contextlib.redirect_stderr(io.StringIO()):
                with self.assertRaises(SystemExit):
                    sweep.main()
            limited = args + ["--limit-units", "1", "--step-temp", "0.3"]
            for extra in ([], ["--out-dir", str(full)], ["--out-dir", str(full / "child")]):
                with patch.object(sys, "argv", limited + extra), contextlib.redirect_stderr(io.StringIO()):
                    with self.assertRaises(SystemExit):
                        sweep.main()
            api.assert_not_called()
            with patch.object(sys, "argv", limited + ["--out-dir", str(out)]):
                self.assertEqual(sweep.main(), 0)
            self.assertEqual({p.name: p.read_bytes() for p in full.iterdir()}, original)
            before = {p.name: p.read_bytes() for p in out.iterdir()}
            self.assertIn("0.3", before["05_economic.md"].decode())
            self.assertIn("第10条之1", before["README.md"].decode())
            api.reset_mock()
            with patch.object(sys, "argv", ["sweep", "--render-only", "--out-dir", str(out)]):
                self.assertEqual(sweep.main(), 0)
            api.assert_not_called()
            self.assertEqual({p.name: p.read_bytes() for p in out.iterdir()}, before)


if __name__ == "__main__":
    unittest.main()
