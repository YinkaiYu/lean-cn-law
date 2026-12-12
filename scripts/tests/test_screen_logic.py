"""Unit tests for scripts/screen_logic.py."""

from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import screen_logic  # noqa: E402


class ScreenLogicTests(unittest.TestCase):
    def test_screen_all_covers_all_registered_faults(self) -> None:
        rows = screen_logic.screen_all(ROOT)
        faults = screen_logic.FAULTS_JSONL.read_text(encoding="utf-8").splitlines()
        self.assertEqual([r["id"] for r in rows], [json.loads(line)["id"] for line in faults])

    def test_registered_quotes(self) -> None:
        rows = {r["id"]: r for r in screen_logic.screen_all(ROOT)}
        complete = rows["abea91320860"]
        self.assertTrue(complete["quote_verified"])
        self.assertTrue(complete["clean_pass"])
        self.assertEqual(complete["matched_lines"], [277])

        mixed = rows["bdf96e4f49b5"]
        self.assertEqual(mixed["reviewStatus"], "confirmed")
        self.assertFalse(mixed["quote_verified"])
        self.assertFalse(mixed["clean_pass"])
        self.assertEqual(mixed["corpus_file"], "corpus/labor_contract_law.md")
        self.assertEqual(mixed["matched_lines"], [107])
        self.assertIn("partial_quote_match:1/2_segments_in_labor_contract_law", mixed["screen_notes"])
        abridged = rows["58844d14a402"]
        self.assertFalse(abridged["quote_verified"])
        self.assertFalse(abridged["clean_pass"])
        self.assertEqual(abridged["matched_lines"], [])
        self.assertIn("quote_prefix_only_in_enterprise_bankruptcy_law", abridged["screen_notes"])

    def test_full_segments_and_exact_lines(self) -> None:
        prefix = "甲" * 42
        corpus = {"demo": ("demo.md", [prefix + "错", "乙", prefix[:10], "", prefix[10:] + "“丙”"])}
        quote = prefix + '"丙"'
        row = {"provision_id": "/cn/law/demo/art1", "reviewStatus": "confirmed"}
        for words, lines in [(prefix + "伪", []), (quote + " / 缺", [3, 5]),
                             (" / ", []), ("乙 / ", [2])]:
            with self.subTest(words=words):
                result = screen_logic.screen_fault(dict(row, words=words), corpus)
                self.assertFalse(result["quote_verified"])
                self.assertFalse(result["clean_pass"])
                self.assertEqual(result["matched_lines"], lines)
                self.assertTrue(result["screen_notes"])

        row["words"] = quote + " / 乙"
        result = screen_logic.screen_fault(row, corpus)
        self.assertTrue(result["clean_pass"])
        self.assertEqual(result["matched_lines"], [2, 3, 5])
        row["reviewStatus"] = "underReview"
        result = screen_logic.screen_fault(row, corpus)
        self.assertTrue(result["quote_verified"])
        self.assertFalse(result["clean_pass"])

    def test_directory_keeps_file_boundaries(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            folder = root / "corpus" / "demo"
            folder.mkdir(parents=True)
            manifest = {"corpora": [{"id": "demo", "local_file": "corpus/demo"}]}
            (folder.parent / "manifest.json").write_text(json.dumps(manifest), encoding="utf-8")
            (folder / "第一.md").write_text("甲", encoding="utf-8")
            (folder / "第二.md").write_text("乙\n丙", encoding="utf-8")
            corpus = screen_logic.load_corpus_texts(root)
        row = {"provision_id": "/cn/law/demo/art1", "reviewStatus": "confirmed"}
        self.assertFalse(screen_logic.screen_fault(dict(row, words="甲乙"), corpus)["quote_verified"])
        missing = screen_logic.screen_fault(dict(row, words="丁"), corpus)
        self.assertEqual(missing["corpus_file"], "")
        self.assertEqual(missing["matched_lines"], [])
        split = screen_logic.screen_fault(dict(row, words="甲 / 乙"), corpus)
        self.assertFalse(split["quote_verified"])
        self.assertFalse(split["clean_pass"])
        self.assertIn("partial_quote_match:1/2_segments_in_demo", split["screen_notes"])
        result = screen_logic.screen_fault(dict(row, words="丙"), corpus)
        self.assertTrue(result["clean_pass"])
        self.assertEqual(result["corpus_file"], "corpus/demo/第二.md")
        self.assertEqual(result["matched_lines"], [2])

    def test_sunset_detection_flags_annual_bonus_policy_announcement(self) -> None:
        rows = screen_logic.screen_all(ROOT)
        bonus = next((r for r in rows if r["corpus_id"] == "mof_sta_2023_30"), None)
        self.assertIsNotNone(bonus)
        assert bonus is not None
        self.assertTrue(any("sunset_or_temporary" in n for n in bonus["screen_notes"]))


if __name__ == "__main__":
    unittest.main()
