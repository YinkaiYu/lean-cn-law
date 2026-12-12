#!/usr/bin/env python3
"""Unit tests for the Fail-Closed Norm-IR batch validator and adversarial hallucination gates."""

from __future__ import annotations

import io
import json
import os
import tempfile
import threading
from unittest.mock import patch
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import run_norm_llm_batch as batch  # noqa: E402
from norm_batch import compile_lines  # noqa: E402
from norm_sources import CorpusIndex  # noqa: E402

PILOT_JSONL = ROOT / "results" / "norm_pilot" / "gemini_flash_pilot.jsonl"


class TestNormLlmBatchGates(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.index = CorpusIndex()
        cls.pilot_lines = [
            ln for ln in PILOT_JSONL.read_text(encoding="utf-8").splitlines() if ln.strip()
        ]
        cls.base_rule = json.loads(cls.pilot_lines[0])

    def run_batch(self, respond, corpus="income_tax_law"):
        def urlopen(req, timeout):
            prompt = json.loads(req.data)["messages"][1]["content"]
            header = dict(line.split(": ", 1) for line in prompt.split("\n\n")[0].splitlines())
            reply = respond(int(header["article"]), int(header["suffix"]))
            content = reply if isinstance(reply, str) else json.dumps(reply)
            return io.BytesIO(json.dumps({"choices": [{"message": {"content": content}}]}).encode())

        with tempfile.TemporaryDirectory() as tmp:
            out, report, lean = (Path(tmp) / name for name in ("rows", "report", "proof"))
            argv = ["batch", "--corpora", corpus, "--workers", "2", "--out-jsonl", str(out),
                    "--out-report", str(report), "--emit-lean", str(lean)]
            with patch.object(sys, "argv", argv), patch.dict(os.environ, NORM_LLM_API_KEY="mock"), \
                    patch.object(batch, "CorpusIndex", return_value=self.index), \
                    patch.object(batch.urllib.request, "urlopen", urlopen):
                status = batch.main()
            self.rows = [json.loads(line) for line in out.read_text("utf-8").splitlines()]
            self.lean = lean.read_text("utf-8")
            return status, json.loads(report.read_text("utf-8"))

    def test_missing_and_repeated_article(self):
        for other in ({}, {"rules": [self.base_rule]}):
            status, report = self.run_batch(lambda n, s: {"rules": [self.base_rule]} if n == 1 else other)
            self.assertEqual(status, 1)
            self.assertEqual(report["job_counts"], dict(total=22, covered=1, empty=0, failed=21))
            self.assertEqual(report["counts"]["accepted"], 1)
            self.assertEqual(report["counts"]["rejected"], 21 if other else 0)
            self.assertNotIn("def record_2 ", self.lean)
            self.assertEqual(report["jobs"][1]["request"]["article"], 2)

    def test_out_of_order_multiple_and_empty(self):
        second = threading.Event()
        by_article = {}
        for line in self.pilot_lines:
            rule = json.loads(line)
            if rule["source"]["corpus"] == "income_tax_law":
                by_article.setdefault(rule["source"]["article"], []).append(rule)

        def reply(n, suffix):
            if n == 1:
                self.assertTrue(second.wait(5))
            elif n == 2:
                second.set()
            return {"rules": by_article[n] if n != 22 else []}

        status, report = self.run_batch(reply)
        self.assertEqual(status, 0)
        self.assertEqual(report["job_counts"], dict(total=22, covered=21, empty=1, failed=0))
        self.assertEqual(self.rows, [r for n in range(1, 22) for r in by_article[n]])
        self.assertGreater(report["counts"]["accepted"], 21)
        self.assertEqual(report["jobs"][-1]["lines"], [])
        status, report = self.run_batch(lambda n, s: {"rules": []})
        self.assertEqual(status, 1)
        self.assertEqual(report["job_counts"], dict(total=22, covered=0, empty=22, failed=0))

    def test_bad_responses_preserve_other_jobs_and_rows(self):
        rule = self.base_rule
        replies = [[], {"rules": None}, {"rules": {}}, "{", '{"rules":[],"rules":[]}',
                   {"rules": [rule, None, {}]}, {"rules": [dict(rule, as_of="2026-12-11")]}]

        def reply(n, suffix):
            if n == 1:
                raise TimeoutError("do not log")
            return replies[n - 2] if n <= len(replies) + 1 else {"rules": []}

        status, report = self.run_batch(reply)
        self.assertEqual(status, 1)
        self.assertEqual(report["job_counts"], dict(total=22, covered=0, empty=14, failed=8))
        self.assertEqual(report["jobs"][0]["error"], "TimeoutError")
        self.assertEqual(report["jobs"][6]["lines"], [1, 2, 3])
        self.assertEqual(report["counts"]["by_reason"],
                         dict(request_mismatch=2, expected_object=1, missing_field=1))

    def test_exact_request_fields_and_mixed_response(self):
        rule = self.base_rule
        rows = [rule, None, dict(rule, as_of="2026-12-11")]
        for key, value in (("corpus", "other"), ("sha256", "0" * 64), ("suffix", 1), ("article", True)):
            rows.append(dict(rule, source={**rule["source"], key: value}))
        status, report = self.run_batch(lambda n, s: {"rules": rows if n == 1 else []})
        self.assertEqual(status, 1)
        self.assertEqual(report["counts"]["accepted"], 1)
        self.assertEqual(report["job_counts"]["covered"], 0)
        self.assertEqual([r["field"] for r in report["rejected"]],
                         ["rule", "as_of", "source.corpus", "source.sha256", "source.suffix", "source.article"])

    def test_missing_refs_is_not_an_empty_reference_list(self):
        rule = self.base_rule.copy()
        del rule["refs"]
        status, report = self.run_batch(lambda n, s: {"rules": [rule] if n == 1 else []})
        self.assertEqual(status, 1)
        self.assertEqual(report["job_counts"], dict(total=22, covered=0, empty=21, failed=1))
        self.assertEqual(report["rejected"], [dict(line=1, code="missing_field", field="rule.refs")])
        self.assertNotIn("refs", self.rows[0])

    def test_inserted_article(self):
        cid = "criminal_law_general"
        source = dict(corpus=cid, sha256=self.index.meta[cid]["sha256"], article=17, suffix=1, path=[1])
        quote = self.index.articles[cid, 17, 1].paragraphs[0].text
        rule = dict(self.base_rule, source=source, quote=quote)
        status, report = self.run_batch(lambda n, s: {"rules": [rule] if n == 17 else []}, cid)
        self.assertEqual(status, 1)
        self.assertEqual(report["job_counts"]["covered"], 1)
        self.assertEqual(report["rejected"], [dict(line=1, code="request_mismatch", field="source.suffix")])
        self.assertEqual(report["accepted"][0]["line"], 2)

    def test_validate_only(self):
        with tempfile.TemporaryDirectory() as tmp:
            lean = Path(tmp) / "pilot.lean"
            argv = ["batch", "--validate-only", str(PILOT_JSONL), "--emit-lean", str(lean)]
            with patch.object(sys, "argv", argv), patch.object(batch.urllib.request, "urlopen") as network:
                self.assertEqual(batch.main(), 0)
                network.assert_not_called()
            self.assertIn("def record_39 ", lean.read_text("utf-8"))

    def test_pilot_39_rules_all_accepted(self) -> None:
        res = compile_lines(self.pilot_lines, self.index)
        self.assertEqual(res["counts"]["accepted"], 39)
        self.assertEqual(res["counts"]["rejected"], 0)
        self.assertEqual(res["counts"]["by_reason"], {})

    def test_adversarial_hallucinations_rejected_fail_closed(self) -> None:
        cases = []

        # 1. Wrong SHA-256 digest (stale/tampered statutory text)
        bad_sha = json.loads(json.dumps(self.base_rule))
        bad_sha["source"]["sha256"] = "0" * 64
        cases.append(json.dumps(bad_sha, ensure_ascii=False))

        # 2. Paraphrased / hallucinated quote (1 character altered)
        bad_quote = json.loads(json.dumps(self.base_rule))
        bad_quote["quote"] = bad_quote["quote"].replace("一百八十三天", "一百八十天")
        cases.append(json.dumps(bad_quote, ensure_ascii=False))

        # 3. Non-existent paragraph path
        bad_path = json.loads(json.dumps(self.base_rule))
        bad_path["source"]["path"] = [99]
        cases.append(json.dumps(bad_path, ensure_ascii=False))

        # 4. Invalid deontic kind
        bad_kind = json.loads(json.dumps(self.base_rule))
        bad_kind["kind"] = "suggestion"
        cases.append(json.dumps(bad_kind, ensure_ascii=False))

        # 5. Ungrounded cross-reference pointing to non-existent article
        bad_ref = json.loads(json.dumps(self.base_rule))
        bad_ref["refs"] = [{
            "corpus": "income_tax_law",
            "sha256": self.base_rule["source"]["sha256"],
            "article": 999,
            "path": [1],
        }]
        cases.append(json.dumps(bad_ref, ensure_ascii=False))

        # 6. Malformed truncated JSON
        cases.append('{"schema":"cnlaw.norm.v1","broken":')

        res = compile_lines(cases, self.index)
        self.assertEqual(res["counts"]["accepted"], 0)
        self.assertEqual(res["counts"]["rejected"], 6)
        codes = {r["code"] for r in res["rejected"]}
        self.assertIn("invalid_json", codes)
        self.assertIn("unknown_kind", codes)
        self.assertIn("quote_mismatch", codes)


if __name__ == "__main__":
    unittest.main()
