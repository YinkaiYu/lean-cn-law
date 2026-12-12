import json
import sys
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from extract_definitions import definition_report  # noqa: E402


class DefinitionReportTests(unittest.TestCase):
    def test_numbered_corpus_definitions_keep_scope_and_source(self) -> None:
        report = definition_report(ROOT)
        by_provision = {row["provision"]: row for row in report["definitions"]}

        company = by_provision["company_law#art2p1"]
        self.assertEqual((company["term"], company["scope"], company["operator"]), ("公司", "本法", "是指"))
        self.assertEqual(company["version_date"], "2023-12-29")
        self.assertEqual(company["effective_date"], "2024-07-01")
        self.assertEqual(company["article_label"], "第二条")

        public_property = by_provision["criminal_law_general#art91p1"]
        self.assertEqual(public_property["term"], "公共财产")
        self.assertEqual(len(public_property["items"]), 3)
        source = (ROOT / public_property["source_file"]).read_text(encoding="utf-8").splitlines()
        for item in public_property["items"]:
            self.assertIn(item, source)

        inheritance = [by_provision[f"civil_code_succession#art1127p{p}"] for p in (3, 4, 5)]
        self.assertEqual([row["term"] for row in inheritance], ["子女", "父母", "兄弟姐妹"])
        self.assertTrue(all(row["scope"] == "本编" and row["operator"] == "包括" for row in inheritance))
        self.assertIn("public_institution_service_reply", report["skipped_unnumbered"])

        for row in report["definitions"]:
            source = (ROOT / row["source_file"]).read_text(encoding="utf-8").splitlines()
            self.assertTrue(source[row["line"] - 1].endswith(row["quote"].splitlines()[0]), row["provision"])

    def test_repeals_keep_full_scope_and_evidence_in_path_order(self) -> None:
        paragraph = {
            "article": 1, "paragraph": 1, "effective_date": "2026-09-01",
            "authority_id": "notice", "authority_article": 3,
        }
        first = dict(paragraph, path=[1, 1], authority_evidence={
            "paragraph": 2, "sentence": "测试依据甲。", "source_sha256": "a" * 64,
        })
        another_basis = dict(first, authority_article=5)
        second = dict(paragraph, path=[1, 2], effective_date="2026-07-01", authority_article=4)

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            corpus.mkdir()
            (corpus / "sample.md").write_text(
                "第一条 本法所称测试对象，包括下列各项：\n\n（一）甲；\n\n（二）乙。\n\n"
                "本法所称其他对象，是指丙。\n", encoding="utf-8",
            )
            entry = {
                "id": "sample", "local_file": "corpus/sample.md", "title_zh": "测试用条文",
                "norm_level": "nationalLaw", "amended_date": "2026-01-01",
                "effective_date": "2026-03-01", "source_url": "https://example.invalid/test",
            }

            def report(rules):
                manifest = {"corpora": [dict(entry, repealed_paragraphs=rules)]}
                (corpus / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
                return definition_report(root)

            plain, other = report([])["definitions"]
            self.assertEqual(len(plain["items"]), 2)
            for row in (plain, other):
                self.assertNotIn("repeal", row)
                self.assertNotIn("repeals", row)
            for rules in ([first, second], [first], [paragraph, first, second], [first, another_basis]):
                with self.subTest(rules=rules):
                    result = report(rules)
                    self.assertEqual(result["definitions"], [dict(plain, repeals=rules), other])
                    self.assertEqual(report(rules[::-1]), result)
            for rule in (paragraph, dict(paragraph, path=[1])):
                self.assertEqual(report([rule])["definitions"], [dict(plain, repeal=rule), other])

    def test_historical_entries_and_mentions_stay_out_of_cross_corpus_groups(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            corpus = root / "corpus"
            articles = corpus / "second"
            articles.mkdir(parents=True)

            first = corpus / "first.md"
            first.write_text(
                "本法所称元数据，是指说明文字。\n\n<!-- INFO END -->\n\n"
                "第一条 本法所称标的物是指登记的物。\n\n"
                "本法所称标的物，是指再次定义的物。\n\n"
                "本法所称孤立术语，是指甲。\n\n本法所称孤立术语，是指乙。\n\n"
                "本法所称“原文是指甲”，包括乙。\n\n"
                "本法所称参照范围属于第七条所列范围。\n\n"
                "管理者应当记录本法所称标的物，是指示例中的标记。\n\n"
                "本法所称空缺，是指\n",
                encoding="utf-8",
            )
            (articles / "第一条之一.md").write_text(
                "第一条之一\n\n本规定所称的标的物，包括随附物。\n", encoding="utf-8"
            )
            repeal = {"article": 1, "paragraph": 2, "effective_date": "2026-09-01"}
            source = {
                "title_zh": "测试用条文",
                "norm_level": "nationalLaw",
                "amended_date": "2026-01-01",
                "effective_date": "2026-03-01",
                "source_url": "https://example.invalid/test",
            }
            manifest = {
                "corpora": [
                    {**source, "id": "first", "local_file": "corpus/first.md", "repealed_paragraphs": [repeal]},
                    {**source, "id": "second", "local_file": "corpus/second", "format": "per_article_dir"},
                ],
                "historical_editions": [{**source, "id": "old", "local_file": "corpus/old.md"}],
            }
            (corpus / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
            report = definition_report(root)

        rows = report["definitions"]
        self.assertEqual([row["term"] for row in rows], ["标的物", "标的物", "孤立术语", "孤立术语", "“原文是指甲”", "标的物"])
        self.assertEqual(rows[1]["repeal"], repeal)
        self.assertEqual(rows[-1]["source_file"], "corpus/second/第一条之一.md")
        self.assertEqual(rows[-1]["line"], 3)
        self.assertEqual(report["same_term_candidates"], [
            {"term": "标的物", "provisions": ["first#art1p1", "first#art1p2", "second#art1_1p1"]},
        ])


if __name__ == "__main__":
    unittest.main()
