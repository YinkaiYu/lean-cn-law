from contextlib import redirect_stderr, redirect_stdout
from copy import copy, deepcopy
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from norm_blind_sample import (PLAN_SCHEMA, ROOT, canonical, main, run, sample,
                               source_record, validate_plan)
from norm_sources import CorpusIndex, Position, Rejection


def plan_for(index, quotas, as_of="2026-12-12", seed=1555):
    return dict(schema=PLAN_SCHEMA, as_of=as_of, seed=seed,
                strata=[dict(corpus=law, sha256=index.meta[law]["sha256"], quota=quota)
                        for law, quota in quotas])


def identity(row):
    s = row["source"]
    return s["corpus"], s["sha256"], s["article"], s["suffix"], tuple(s["path"])


class RealCorpusSamplingTest(unittest.TestCase):
    """Acceptance uses the current checked-in sources, never model predictions."""

    @classmethod
    def setUpClass(cls):
        cls.index = CorpusIndex()

    def test_real_strata_accounting_and_literal_source_evidence(self):
        plan = plan_for(self.index, [("income_tax_law", 10), ("labor_contract_law", 12),
                                     ("criminal_law_general", 8)])
        result = sample(plan, self.index)
        self.assertEqual(result["status"], "complete")
        self.assertEqual(result["counts"]["selected"], 30)
        self.assertEqual(len(result["samples"]), 30)
        self.assertEqual(len({identity(row) for row in result["samples"]}), 30)
        self.assertIsNone(result["gold_norm_count"])
        for stratum in result["strata"]:
            counts = stratum["counts"]
            expected_population = sum(len(a.paragraphs) for k, a in self.index.articles.items()
                                      if k[0] == stratum["corpus"])
            self.assertEqual(counts["population"], expected_population)
            self.assertEqual(counts["population"], counts["eligible"] + counts["excluded"])
            self.assertEqual(counts["requested"], counts["selected"] + counts["shortfall"])
            self.assertEqual(counts["excluded"], len(stratum["exclusions"]))
            self.assertEqual(sum(stratum["exclusions_by_reason"].values()), counts["excluded"])
            self.assertEqual(counts["selected"], sum(row["source"]["corpus"] == stratum["corpus"]
                                                    for row in result["samples"]))
        for row in result["samples"]:
            raw_bytes = (ROOT / row["source_file"]).read_bytes()
            raw = raw_bytes.decode("utf-8")
            self.assertEqual(row["source_file_sha256"], hashlib.sha256(raw_bytes).hexdigest())
            law, pin, art, suffix, path = identity(row)
            p = Position(law, pin, art, suffix, path)
            self.assertEqual(len(path), 1)
            self.assertEqual([(s["start_char"], s["end_char"]) for s in row["segments"]],
                             self.index.locate(p, "source"))
            for segment in row["segments"]:
                self.assertEqual(segment["text"], raw[segment["start_char"]:segment["end_char"]])
                self.assertEqual(segment["start_line"], raw[:segment["start_char"]].count("\n") + 1)
                self.assertEqual(segment["end_line"], raw[:segment["end_char"] - 1].count("\n") + 1)
            self.assertEqual(row["annotation"], dict(status="unlabelled", annotator=None, norms=None, notes=None))

    def test_reversed_plan_articles_paragraphs_and_repeated_runs_are_identical(self):
        plan = plan_for(self.index, [("labor_contract_law", 20), ("income_tax_law", 12)])
        expected = canonical(sample(plan, self.index))
        reversed_index = copy(self.index)
        reversed_index.articles = {}
        for key, article in reversed(list(self.index.articles.items())):
            article_copy = copy(article)
            article_copy.paragraphs = list(reversed(article.paragraphs))
            reversed_index.articles[key] = article_copy
        reversed_index.meta = dict(reversed(list(self.index.meta.items())))
        reversed_index.windows = dict(reversed(list(self.index.windows.items())))
        reverse = {**plan, "strata": list(reversed(plan["strata"]))}
        self.assertEqual(expected, canonical(sample(reverse, reversed_index)))
        self.assertEqual(expected, canonical(sample(plan, self.index)))
        changed = sample({**plan, "seed": plan["seed"] + 1}, self.index)
        self.assertNotEqual({identity(r) for r in changed["samples"]},
                            {identity(r) for r in sample(plan, self.index)["samples"]})

    def test_strata_are_independent_and_no_quota_reallocation(self):
        only = plan_for(self.index, [("income_tax_law", 5)])
        both = plan_for(self.index, [("income_tax_law", 5), ("labor_contract_law", 10000)])
        first, second = sample(only, self.index), sample(both, self.index)
        self.assertEqual(first["samples"], [r for r in second["samples"]
                                           if r["source"]["corpus"] == "income_tax_law"])
        self.assertEqual(second["status"], "quota_shortfall")
        self.assertGreater(second["counts"]["shortfall"], 0)
        for stratum in second["strata"]:
            c = stratum["counts"]
            self.assertEqual(c["selected"], min(c["requested"], c["eligible"]))

    def test_inserted_articles_and_sibling_paragraphs_are_separate(self):
        result = sample(plan_for(self.index, [("criminal_law_general", 10000)]), self.index)
        positions = {(r["source"]["article"], r["source"]["suffix"], tuple(r["source"]["path"]))
                     for r in result["samples"]}
        self.assertIn((17, 0, (1,)), positions)
        self.assertIn((17, 1, (1,)), positions)
        self.assertIn((17, 0, (2,)), positions)
        self.assertEqual(len(positions), len(result["samples"]))

    def test_edition_cutover_includes_start_excludes_end(self):
        quotas = [("labor_contract_law_2007", 1), ("labor_contract_law", 1)]
        before = sample(plan_for(self.index, quotas, "2013-06-30"), self.index)
        after = sample(plan_for(self.index, quotas, "2013-07-01"), self.index)
        self.assertEqual({r["source"]["corpus"] for r in before["samples"]}, {"labor_contract_law_2007"})
        self.assertEqual({r["source"]["corpus"] for r in after["samples"]}, {"labor_contract_law"})
        for result, law, reason in [(before, "labor_contract_law", "not_yet_effective"),
                                    (after, "labor_contract_law_2007", "no_longer_effective")]:
            s = next(s for s in result["strata"] if s["corpus"] == law)
            self.assertEqual(s["exclusions_by_reason"], {reason: s["counts"]["population"]})
            self.assertEqual(s["counts"]["shortfall"], 1)

    def test_real_partial_repeal_preserves_effective_sibling(self):
        law = next(law for (law, rank, art, suffix, path), (_, end) in self.index.windows.items()
                   if rank == 1 and art == 32 and path == (1,) and end and end[0] == 20250901)
        before = sample(plan_for(self.index, [(law, 10000)], "2025-08-31"), self.index)
        after = sample(plan_for(self.index, [(law, 10000)], "2025-09-01"), self.index)
        at = lambda r: (r["source"]["article"], tuple(r["source"]["path"]))
        self.assertIn((32, (1,)), {at(r) for r in before["samples"]})
        self.assertNotIn((32, (1,)), {at(r) for r in after["samples"]})
        self.assertIn((32, (2,)), {at(r) for r in after["samples"]})
        rejected = next(r for r in after["strata"][0]["exclusions"] if at(r) == (32, (1,)))
        self.assertEqual(rejected["reason"], "no_longer_effective")
        self.assertEqual(rejected["validity"]["effective_until"], "2025-09-01")

    def test_unnumbered_and_directory_sources_keep_actual_identity(self):
        result = sample(plan_for(self.index, [("public_institution_service_reply", 100),
                                             ("administrative_penalty_law", 5)]), self.index)
        unnumbered = [r for r in result["samples"] if r["source"]["corpus"] == "public_institution_service_reply"]
        self.assertTrue(unnumbered)
        self.assertTrue(all(r["source"]["article"] == 0 for r in unnumbered))
        directory = [r for r in result["samples"] if r["source"]["corpus"] == "administrative_penalty_law"]
        self.assertEqual(len(directory), 5)
        for row in directory:
            meta = self.index.meta[row["source"]["corpus"]]
            member = Path(row["source_file"]).relative_to(meta["local_file"]).as_posix()
            self.assertEqual(row["source_file_sha256"], meta["files_sha256"][member])
            self.assertEqual(row["source"]["sha256"], meta["sha256"])

    def test_offline_input_pins_and_no_prediction_reads(self):
        real_open = Path.open
        reads = []

        def guarded_open(path, *args, **kwargs):
            reads.append(path)
            if any(part in ("results", "CnLawNational") for part in path.parts) or "candidate" in path.name:
                raise AssertionError(f"Prediction read: {path}")
            return real_open(path, *args, **kwargs)

        with patch.object(Path, "open", guarded_open), patch("subprocess.Popen", side_effect=AssertionError("subprocess")):
            result = run(plan_for(self.index, [("labor_contract_law_2007", 1)], "2013-06-30"))
        self.assertTrue(reads)
        for filename, pin in result["input_files"].items():
            self.assertEqual(pin, hashlib.sha256((ROOT / filename).read_bytes()).hexdigest())
        self.assertIn("labor_contract_law_2012_amendment", {e["event_id"] for e in result["edition_events"]})


class ControlledBoundaryTest(unittest.TestCase):
    """These small synthetic texts and timelines are fixtures, not legal findings."""

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        (self.root / "corpus").mkdir()
        raw = "# 抽样测试夹具（非法律原文）\n\n第一条 款首。\n\n（一）测试子项。\n\n另一款。\n\n第二条 另一个抽样单元。\n"
        self.file = self.root / "corpus/fixture.md"
        self.file.write_text(raw, encoding="utf-8")
        meta = dict(id="fixture", local_file="corpus/fixture.md", effective_date="2020-01-01",
                    title_zh="抽样测试夹具", source_url="fixture:synthetic",
                    sha256=hashlib.sha256(raw.encode("utf-8")).hexdigest())
        (self.root / "corpus/manifest.json").write_text(json.dumps(dict(corpora=[meta])), encoding="utf-8")
        (self.root / "corpus/edition_events.json").write_text("[]", encoding="utf-8")
        self.index = CorpusIndex(self.root)
        self.plan = plan_for(self.index, [("fixture", 10)])

    def cli(self, plan):
        path = self.root / "plan.json"
        path.write_text(json.dumps(plan), encoding="utf-8")
        stdout, stderr = io.StringIO(), io.StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            code = main([str(path), "--root", str(self.root)])
        return code, stdout.getvalue(), stderr.getvalue()

    def test_unknown_validity_is_excluded_not_assumed_effective(self):
        self.index.windows = {}
        result = sample(self.plan, self.index)
        self.assertEqual(result["samples"], [])
        self.assertEqual(result["strata"][0]["exclusions_by_reason"], {"unknown_validity": 3})
        self.assertEqual(result["counts"]["shortfall"], 10)

    def test_inactive_child_excludes_whole_paragraph_without_trimming(self):
        child = ("fixture", 1, 1, 0, (1, 1))
        self.index.windows[child] = (20200101, (20250901, "repealed"))
        before = sample({**self.plan, "as_of": "2025-08-31"}, self.index)
        after = sample({**self.plan, "as_of": "2025-09-01"}, self.index)
        self.assertEqual(len(before["samples"]), 3)
        self.assertEqual(len(after["samples"]), 2)
        rejected = after["strata"][0]["exclusions"][0]
        self.assertEqual(rejected["source"]["path"], [1])
        self.assertEqual(rejected["reason"], "unavailable_descendant")
        self.assertEqual(rejected["descendants"][0]["reason"], "no_longer_effective")
        self.assertEqual(rejected["descendants"][0]["source"]["path"], [1, 1])
        self.index.windows[child] = (20260101, None)
        future_child = sample({**self.plan, "as_of": "2025-09-01"}, self.index)
        self.assertEqual(future_child["strata"][0]["exclusions"][0]["descendants"][0]["reason"], "not_yet_effective")

    def test_unlocatable_registered_child_and_missing_paragraph_are_reported(self):
        self.index.windows[("fixture", 1, 1, 0, (1, 99))] = (20200101, None)
        result = sample(self.plan, self.index)
        self.assertEqual(result["strata"][0]["exclusions"][0]["descendants"][0]["reason"], "missing_path")
        self.index.windows.pop(("fixture", 1, 1, 0, (1, 99)))
        real_locate = self.index.locate

        def missing(p, field):
            if p.article == 2:
                raise Rejection("missing_path", field)
            return real_locate(p, field)

        with patch.object(self.index, "locate", missing):
            result = sample(self.plan, self.index)
        self.assertEqual(result["strata"][0]["exclusions_by_reason"], {"missing_path": 1})

    def test_multispan_text_is_not_flattened_into_an_invented_quote(self):
        p = Position("fixture", self.index.meta["fixture"]["sha256"], 1, 0, (1,))
        raw = self.index.raw["corpus/fixture.md"]
        a = raw.index("款首。")
        b = raw.index("另一款。")
        with patch.object(self.index, "locate", return_value=[(a, a + 3), (b, b + 4)]):
            row = source_record(self.index, p, {})
        self.assertEqual([s["text"] for s in row["segments"]], ["款首。", "另一款。"])
        self.assertNotIn("quote", row)

    def test_wrong_snapshot_and_unknown_corpus_fail_before_any_output(self):
        for field, value, reason in [("sha256", "0" * 64, "wrong_snapshot"),
                                     ("corpus", "not_registered", "unknown_corpus")]:
            plan = deepcopy(self.plan)
            plan["strata"][0][field] = value
            code, out, err = self.cli(plan)
            self.assertEqual(code, 2)
            self.assertEqual(out, "")
            self.assertEqual(json.loads(err)["code"], reason)

    def test_tampered_source_fails_checksum_gate(self):
        self.file.write_text(self.file.read_text(encoding="utf-8") + "变更", encoding="utf-8")
        code, out, err = self.cli(self.plan)
        self.assertEqual((code, out), (2, ""))
        self.assertEqual(json.loads(err)["code"], "source_verification_failed")
        self.assertIn("Checksum mismatch", json.loads(err)["detail"])

    def test_missing_or_null_metadata_date_is_a_source_error(self):
        path = self.root / "corpus/manifest.json"
        manifest = json.loads(path.read_bytes())
        manifest["corpora"][0]["effective_date"] = None
        path.write_text(json.dumps(manifest), encoding="utf-8")
        code, out, err = self.cli(self.plan)
        self.assertEqual((code, out), (2, ""))
        self.assertEqual(json.loads(err)["code"], "source_verification_failed")
        del manifest["corpora"][0]["effective_date"]
        path.write_text(json.dumps(manifest), encoding="utf-8")
        code, out, err = self.cli(self.plan)
        self.assertEqual((code, out), (2, ""))
        self.assertEqual(json.loads(err)["code"], "source_verification_failed")

    def test_malformed_edition_event_containers_are_source_errors(self):
        path = self.root / "corpus/edition_events.json"
        for value in (["missing event object"], {"event": "missing event array"}, None):
            path.write_text(json.dumps(value), encoding="utf-8")
            code, out, err = self.cli(self.plan)
            self.assertEqual((code, out), (2, ""))
            self.assertEqual(json.loads(err)["code"], "source_verification_failed")

    def test_malformed_unicode_metadata_cannot_emit_partial_samples(self):
        path = self.root / "corpus/manifest.json"
        manifest = json.loads(path.read_bytes())
        manifest["corpora"][0]["title_zh"] = "\ud800"
        path.write_text(json.dumps(manifest), encoding="utf-8")
        code, out, err = self.cli(self.plan)
        self.assertEqual((code, out), (2, ""))
        self.assertEqual(json.loads(err)["code"], "source_verification_failed")

    def test_exact_quota_zero_quota_and_shortfall_exit_codes(self):
        for quota, expected_code, selected in [(0, 0, 0), (3, 0, 3), (4, 1, 3)]:
            code, out, err = self.cli(plan_for(self.index, [("fixture", quota)]))
            self.assertEqual((code, err), (expected_code, ""))
            result = json.loads(out)
            self.assertEqual(result["counts"]["selected"], selected)
            self.assertEqual(result["counts"]["shortfall"], quota - selected)

    def test_invalid_plan_fields_types_dates_and_duplicates(self):
        cases = []
        for key, value in [("schema", "cnlaw.norm.v1"), ("as_of", "2025-02-29"),
                           ("as_of", "20260101"), ("as_of", None), ("seed", True),
                           ("seed", -1), ("seed", 1.5), ("strata", [])]:
            cases.append({**self.plan, key: value})
        for key, value in [("quota", True), ("quota", -1), ("quota", 1.5), ("sha256", "bad")]:
            plan = deepcopy(self.plan)
            plan["strata"][0][key] = value
            cases.append(plan)
        cases += [{**self.plan, "model": "forbidden"},
                  {**self.plan, "strata": self.plan["strata"] * 2}]
        for plan in cases:
            with self.subTest(plan=plan), self.assertRaises(Rejection):
                validate_plan(plan)
        plan = deepcopy(self.plan)
        del plan["strata"][0]["sha256"]
        with self.assertRaises(Rejection):
            validate_plan(plan)

    def test_cli_duplicate_json_keys_and_real_process_repeatability(self):
        path = self.root / "plan.json"
        path.write_text('{"seed": 1, "seed": 2}', encoding="utf-8")
        stderr = io.StringIO()
        with redirect_stderr(stderr):
            self.assertEqual(main([str(path), "--root", str(self.root)]), 2)
        self.assertEqual(json.loads(stderr.getvalue())["code"], "duplicate_key")
        path.write_text(json.dumps(self.plan), encoding="utf-8")
        command = [sys.executable, str(ROOT / "scripts/norm_blind_sample.py"), str(path), "--root", str(self.root)]
        first = subprocess.run(command, capture_output=True, check=False)
        second = subprocess.run(command, capture_output=True, check=False)
        self.assertEqual((first.returncode, first.stderr), (1, b""))
        self.assertEqual((first.returncode, first.stdout, first.stderr),
                         (second.returncode, second.stdout, second.stderr))

    def test_cli_streams_are_utf8_lf_under_non_utf8_environments(self):
        path = self.root / "plan.json"
        path.write_text(json.dumps(self.plan), encoding="utf-8")
        command = [sys.executable, str(ROOT / "scripts/norm_blind_sample.py"), str(path), "--root", str(self.root)]
        outputs = []
        for encoding in ("utf-8", "ascii", "gbk", "utf-16"):
            env = {**os.environ, "PYTHONIOENCODING": encoding}
            got = subprocess.run(command, env=env, capture_output=True, check=False)
            self.assertEqual((got.returncode, got.stderr), (1, b""))
            self.assertEqual(json.loads(got.stdout.decode("utf-8"))["schema"], "cnlaw.norm.blind-sample.v1")
            self.assertNotIn(b"\r", got.stdout)
            outputs.append(got.stdout)
        self.assertTrue(all(out == outputs[0] for out in outputs))
        # A non-ASCII filename must also survive structured stderr diagnostics.
        manifest_path = self.root / "corpus/manifest.json"
        manifest = json.loads(manifest_path.read_bytes())
        manifest["corpora"][0]["local_file"] = "corpus/不存在.md"
        manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
        for encoding in ("ascii", "gbk"):
            got = subprocess.run(command, env={**os.environ, "PYTHONIOENCODING": encoding},
                                 capture_output=True, check=False)
            self.assertEqual((got.returncode, got.stdout), (2, b""))
            diagnostic = json.loads(got.stderr.decode("utf-8"))
            self.assertEqual(diagnostic["code"], "source_verification_failed")
            self.assertIn("不存在.md", diagnostic["detail"])

    def test_unknown_surrogate_key_has_a_structured_diagnostic(self):
        path = self.root / "plan.json"
        path.write_text(json.dumps({**self.plan, "\ud800": 0}), encoding="utf-8")
        command = [sys.executable, str(ROOT / "scripts/norm_blind_sample.py"), str(path), "--root", str(self.root)]
        got = subprocess.run(command, capture_output=True, check=False)
        self.assertEqual((got.returncode, got.stdout), (2, b""))
        self.assertEqual(json.loads(got.stderr.decode("utf-8"))["code"], "unknown_field")


if __name__ == "__main__":
    unittest.main()
