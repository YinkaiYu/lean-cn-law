#!/usr/bin/env python3
"""Tests for the deterministic statutory definition extractor."""

from __future__ import annotations

import contextlib
import hashlib
import io
import json
import pathlib
import subprocess
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import extract_definitions as extractor  # noqa: E402


class DefinitionExtractionTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.real_report = extractor.build_report(ROOT / "corpus" / "manifest.json", ROOT)

    def setUp(self) -> None:
        self._tmp = tempfile.TemporaryDirectory()
        self.root = pathlib.Path(self._tmp.name)
        self.manifest_path = self.root / "corpus" / "manifest.json"

    def tearDown(self) -> None:
        self._tmp.cleanup()

    def add_law(
        self,
        text: str,
        law_id: str = "sample_law",
        local_file: str | None = None,
        sha256: str | None = None,
        fmt: str | None = None,
    ) -> dict[str, object]:
        local_file = local_file or f"corpus/{law_id}.md"
        path = self.root / local_file
        path.parent.mkdir(parents=True, exist_ok=True)
        data = text.encode("utf-8")
        path.write_bytes(data)
        entry: dict[str, object] = {
            "id": law_id,
            "local_file": local_file,
            "sha256": sha256 if sha256 is not None else hashlib.sha256(data).hexdigest(),
        }
        if fmt is not None:
            entry["format"] = fmt
        return entry

    def write_manifest(self, corpora: object) -> None:
        self.manifest_path.parent.mkdir(parents=True, exist_ok=True)
        self.manifest_path.write_text(
            json.dumps({"schema_version": "0.1.0", "corpora": corpora}, ensure_ascii=False),
            encoding="utf-8",
        )

    def report(self) -> dict[str, object]:
        return extractor.build_report(self.manifest_path, self.root)

    def definitions(self) -> list[dict[str, object]]:
        return self.report()["definitions"]  # type: ignore[return-value]

    def test_real_corpus_known_samples(self) -> None:
        rows = self.real_report["definitions"]
        company = [
            row for row in rows
            if row["law_id"] == "company_law" and row["article"] == "第2条" and row["term"] == "公司"
        ]
        self.assertEqual(len(company), 1)
        self.assertEqual(company[0]["marker"], "本法")
        self.assertEqual(company[0]["verb"], "是指")
        self.assertIn("有限责任公司", company[0]["definition_zh"])
        self.assertIn("股份有限公司", company[0]["definition_zh"])

        criminal = {
            row["article"]: row["term"]
            for row in rows
            if row["law_id"] == "criminal_law_general" and 91 <= row["article_no"] <= 99
        }
        self.assertEqual(
            criminal,
            {
                "第91条": "公共财产",
                "第92条": "公民私人所有的财产",
                "第93条": "国家工作人员",
                "第94条": "司法工作人员",
                "第95条": "重伤",
                "第96条": "违反国家规定",
                "第97条": "首要分子",
                "第98条": "告诉才处理",
                "第99条": "以上、以下、以内",
            },
        )

        # 劳动合同法第58条 uses the reversed formula “劳务派遣单位是本法所称用人单位”,
        # which is outside the marker-first whitelist and must not be reported.
        labor = [
            row for row in rows
            if row["law_id"] == "labor_contract_law" and row["article_no"] == 58
        ]
        self.assertEqual(labor, [])

    def test_company_law_194_does_not_swallow_following_paragraphs(self) -> None:
        rows = [
            row for row in self.real_report["definitions"]
            if row["law_id"] == "company_law" and row["article"] == "第194条"
        ]
        self.assertEqual(len(rows), 1)
        body = rows[0]["definition_zh"]
        self.assertTrue(body.startswith("公司发行"))
        self.assertNotIn("可以公开发行", body)
        self.assertNotIn("证券法", body)
        flagged = {
            (item["law_id"], item["term"])
            for item in self.real_report["analysis"]["term_repeated_in_definiens"]
        }
        self.assertNotIn(("company_law", "公司债券"), flagged)

    def test_criminal_law_93_keeps_legal_fiction_continuation(self) -> None:
        rows = [
            row for row in self.real_report["definitions"]
            if row["law_id"] == "criminal_law_general" and row["article"] == "第93条"
        ]
        self.assertEqual(len(rows), 1)
        body = rows[0]["definition_zh"]
        self.assertIn("国家机关中从事公务的人员", body)
        self.assertIn("以国家工作人员论", body)
        self.assertIn("国有公司、企业、事业单位", body)

    def test_whitelist_positive_and_negative_examples(self) -> None:
        self.write_manifest([
            self.add_law(
                "\n".join([
                    "第一条 本法所称甲公司，是指依法设立的营利法人。",
                    "第二条 本法所称的乙，包括丙和丁。",
                    "第三条 本规定所称戊为自然人。",
                    "第四条 本解释所称己系特别法人。",
                    "第五条 本规定所称人脸信息属于个人信息。",
                    "第六条 本法所称的期限，按照本法规定计算。",
                    "第七条 前款所称庚，是指辛。",
                    "第八条 本法所称壬",
                    "第九条 本法所称甲：乙。",
                ])
            )
        ])
        got = {row["term"]: row["article"] for row in self.definitions()}
        self.assertEqual(got, {"甲公司": "第1条", "乙": "第2条", "戊": "第3条", "己": "第4条"})

    def test_multiple_definitions_in_one_paragraph_keep_separate_bodies(self) -> None:
        self.write_manifest([
            self.add_law("第一条 本法所称甲，是指第一种情形；本法所称乙，是指第二种情形。")
        ])
        rows = self.definitions()
        self.assertEqual([(row["term"], row["definition_zh"]) for row in rows], [
            ("甲", "第一种情形"),
            ("乙", "第二种情形。"),
        ])

    def test_continuation_requires_legal_fiction_or_back_reference(self) -> None:
        self.write_manifest([
            self.add_law(
                "\n".join([
                    "第一条 本法所称甲，是指乙。",
                    "丙可以公开发行，包括公开和非公开发行。",
                    "第二条 本法所称丁，是指戊。",
                    "己以丁论。",
                ])
            )
        ])
        bodies = {row["term"]: row["definition_zh"] for row in self.definitions()}
        self.assertEqual(bodies["甲"], "乙。")
        self.assertIn("以丁论", bodies["丁"])

    def test_empty_definiens_is_rejected(self) -> None:
        self.write_manifest([self.add_law("第一条 本法所称甲，是指。")])
        with self.assertRaisesRegex(ValueError, "空定义"):
            self.definitions()

    def test_report_is_deterministic_and_ordered(self) -> None:
        first = self.real_report
        second = extractor.build_report(ROOT / "corpus" / "manifest.json", ROOT)
        self.assertEqual(extractor.render(first), extractor.render(second))
        by_law: dict[str, list[tuple[int, int, int, int, str]]] = {}
        for row in first["definitions"]:
            by_law.setdefault(row["law_id"], []).append(
                (row["article_no"], row["article_suffix"], row["paragraph"], row["line_no"], row["term"])
            )
        for law_id, keys in by_law.items():
            self.assertEqual(keys, sorted(keys), law_id)

    def test_report_records_manifest_digest(self) -> None:
        self.write_manifest([self.add_law("第一条 本法所称甲，是指乙。")])
        report = self.report()
        self.assertEqual(
            report["manifest_sha256"],
            hashlib.sha256(self.manifest_path.read_bytes()).hexdigest(),
        )
        self.assertEqual(report["corpora_count"], 1)
        self.assertEqual(report["totals"], {"definitions": 1, "laws_with_definitions": 1})

    def test_report_carries_scope_disclaimer(self) -> None:
        self.write_manifest([self.add_law("第一条 本法所称甲，是指乙。")])
        disclaimer = self.report()["disclaimer"]
        self.assertEqual(disclaimer, extractor.DISCLAIMER)
        for phrase in ("确定性筛查", "不构成法律定性", "待人工复核"):
            self.assertIn(phrase, disclaimer)

    def test_check_mode_accepts_fresh_and_rejects_missing_or_stale(self) -> None:
        output = self.root / "report.json"
        rendered = '{"definitions": []}\n'
        with contextlib.redirect_stderr(io.StringIO()):
            self.assertEqual(extractor.check_output(output, rendered), 1)
            output.write_text("stale\n", encoding="utf-8")
            self.assertEqual(extractor.check_output(output, rendered), 1)
        output.write_text(rendered, encoding="utf-8")
        self.assertEqual(extractor.check_output(output, rendered), 0)

    def test_cli_check_passes_on_checked_in_report(self) -> None:
        proc = subprocess.run(
            [sys.executable, str(ROOT / "scripts" / "extract_definitions.py"), "--check"],
            cwd=ROOT,
            capture_output=True,
            text=True,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr)

    def test_bad_manifest_is_rejected(self) -> None:
        good_file = self.root / "corpus" / "good.md"
        good_file.parent.mkdir(parents=True, exist_ok=True)
        good_file.write_text("第一条 本法所称甲，是指乙。", encoding="utf-8")
        digest = hashlib.sha256(good_file.read_bytes()).hexdigest()
        good = {"id": "good", "local_file": "corpus/good.md", "sha256": digest}

        cases = {
            "empty": {"schema_version": "0.1.0", "corpora": []},
            "missing-corpora": {"schema_version": "0.1.0"},
            "not-object": {"corpora": ["x"]},
            "missing-digest": {"corpora": [{**good, "sha256": None}]},
            "bad-digest-format": {"corpora": [{**good, "sha256": "abc"}]},
            "missing-id": {"corpora": [{**good, "id": None}]},
            "missing-file": {"corpora": [{**good, "local_file": "corpus/nope.md"}]},
            "escape-root": {"corpora": [{**good, "local_file": "../outside.md"}]},
            "unknown-format": {"corpora": [{**good, "format": "pdf"}]},
            "duplicate-id": {"corpora": [good, {**good, "local_file": "corpus/other.md"}]},
            "duplicate-file": {"corpora": [good, {**good, "id": "other"}]},
        }
        for name, manifest in cases.items():
            with self.subTest(name=name):
                self.manifest_path.parent.mkdir(parents=True, exist_ok=True)
                self.manifest_path.write_text(json.dumps(manifest), encoding="utf-8")
                with self.assertRaises(ValueError):
                    self.report()

        self.manifest_path.write_text("{not json", encoding="utf-8")
        with self.assertRaises(ValueError):
            self.report()

    def test_bad_corpus_digest_is_rejected(self) -> None:
        self.write_manifest([self.add_law("第一条 本法所称甲，是指乙。", sha256="0" * 64)])
        with self.assertRaisesRegex(ValueError, "摘要不匹配"):
            self.report()

    def test_uppercase_digest_is_accepted(self) -> None:
        text = "第一条 本法所称甲，是指乙。"
        digest = hashlib.sha256(text.encode("utf-8")).hexdigest().upper()
        self.write_manifest([self.add_law(text, sha256=digest)])
        self.assertEqual([row["term"] for row in self.definitions()], ["甲"])

    def test_analysis_reports_repeats_shared_terms_cycles_and_self_use(self) -> None:
        self.write_manifest([
            self.add_law(
                "\n".join([
                    "第一条 本法所称甲，是指乙。",
                    "第二条 本法所称乙，是指甲。",
                    "第三条 本法所称甲，是指甲。",
                    "第四条 本法所称丙，是指丁。",
                    "第五条 本法所称戊，是指己。",
                ]),
                law_id="law_one",
            ),
            self.add_law(
                "第一条 本规定所称甲，是指乙。\n第二条 本规定所称戊，是指己。",
                law_id="law_two",
            ),
        ])
        analysis = self.report()["analysis"]
        self.assertEqual(
            [(item["law_id"], item["term"], item["count"]) for item in analysis["same_law_repeated_terms"]],
            [("law_one", "甲", 2)],
        )
        shared = {item["term"]: item for item in analysis["cross_law_shared_terms"]}
        self.assertEqual(shared["甲"]["law_ids"], ["law_one", "law_two"])
        self.assertFalse(shared["甲"]["identical_wording"])
        self.assertTrue(shared["戊"]["identical_wording"])
        self.assertEqual(analysis["same_law_two_cycles"], [{"law_id": "law_one", "terms": ["乙", "甲"]}])
        self.assertEqual(
            analysis["term_repeated_in_definiens"],
            [{"law_id": "law_one", "term": "甲", "article": "第3条"}],
        )


if __name__ == "__main__":
    unittest.main()
