"""Regression checks for the offline judicial-interpretation evidence report."""
from copy import copy
from dataclasses import replace
import json
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from authority_evidence import edition_gap, mention, registration, report
from citation_index import INDEX_PATH, article_key, target_key
from norm_sources import CorpusIndex
from parsers import ArticleId, extract_refs_for_corpus


def address_key(position):
    if position["suffix"]:
        return article_key(ArticleId(position["article"], position["suffix"]))
    return article_key(position["article"])


class AuthorityEvidenceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = CorpusIndex()
        cls.data = report(cls.index)
        cls.rows = {r["source"]["edition"]: r for r in cls.data["interpretations"]}

    def test_cli_is_stable_and_covers_each_current_interpretation_once(self):
        cmd = [sys.executable, str(ROOT / "scripts/authority_evidence.py")]
        result = subprocess.check_output(cmd)
        self.assertEqual(result, subprocess.check_output(cmd))
        self.assertEqual(json.loads(result.decode("utf-8")), self.data)
        manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf-8"))
        expected = sorted(m["id"] for m in manifest["corpora"] if m["norm_level"] == "judicialInterpretation")
        self.assertTrue(expected)
        self.assertEqual([r["source"]["edition"] for r in self.data["interpretations"]], expected)
        for row in self.rows.values():
            self.assertEqual(row["review"], "pending")
            self.assertIn("authority_basis", row["unverified"])
            self.assertIn("procedure_and_document_number", row["unverified"])

    def test_account_for_indexed_edges_and_check_both_ends(self):
        index = json.loads((ROOT / INDEX_PATH).read_text(encoding="utf-8"))
        expected = {
            (r["source"]["corpus"], r["source"]["article"], r["source"]["paragraph"], t, address)
            for t, targets in index["incoming"].items()
            if t in self.index.current_statutes and self.index.meta[t]["norm_level"] == "nationalLaw"
            for address, refs in targets.items() for r in refs if r["source"]["corpus"] in self.rows
        }
        actual = set()
        for row in self.rows.values():
            for item in row["citations"] + row["excluded"]:
                s, t = item["source"], item["target"]
                for pos in (s, t):
                    self.assertEqual(pos["sha256"], self.index.meta[pos["edition"]]["sha256"])
                address = target_key(address_key(t), t["path"][0] if t["path"] else None)
                actual.add((s["edition"], address_key(s), s["path"][0], t["edition"], address))
                if "reason" in item:
                    self.assertNotIn("relation", item)
                    continue
                self.assertEqual(t["norm_level"], "nationalLaw")
                self.assertTrue(t["line"])
                line = self.index.line_data[s["file"]][0][item["citation_line"] - 1]
                self.assertIn(item["words"], line)
        self.assertEqual(actual, expected)

    def test_registration_is_independent_of_citations(self):
        labor = self.rows["labor_dispute_interp1"]
        self.assertEqual(labor["parent_law_id"], "labor_contract_law")
        self.assertEqual({c["relation"] for c in labor["citations"]}, {"registered_edition", "other_law"})
        reply = self.rows["public_institution_service_reply"]
        self.assertIsNone(reply["parent"])
        self.assertEqual({c["relation"] for c in reply["citations"]}, {"no_comparable_parent"})
        self.assertEqual(reply["citations"][0]["source"]["article"], 0)
        empty = self.rows["bride_price_rules"]
        self.assertEqual(empty["citations"], [])
        self.assertIn("no_located_national_law_citation", empty["review_reasons"])

    def test_distinct_books_and_item_qualifiers(self):
        row = self.rows["civil_code_succession_interp1"]
        self.assertEqual(row["parent"]["edition"], "civil_code_succession")
        self.assertEqual({c["target"]["law_id"] for c in row["citations"]}, {"civil_code"})
        self.assertEqual({c["relation"] for c in row["citations"]},
                         {"registered_edition", "same_law_other_corpus"})
        self.assertTrue(any("项" in c["words"] and c["reason"] == "unconfirmed_mention" for c in row["excluded"]))
        self.assertFalse(any("项" in c["words"] for c in row["citations"]))

    def test_dates_and_ambiguous_editions(self):
        traffic = self.rows["traffic_accident_interp1"]
        self.assertTrue(any(c["target"]["edition"] == "road_traffic_safety_law"
                            and c["reason"] == "target_edition_unconfirmed" for c in traffic["excluded"]))
        index = copy(self.index)
        old, current, source = "labor_contract_law_2007", "labor_contract_law", "labor_dispute_interp1"
        family = [current, old]
        words = next(c["words"] for c in self.rows[source]["citations"] if c["target"]["edition"] == current)
        index.meta = {**index.meta, source: {**index.meta[source], "effective_date": "2013-06-30"}}
        self.assertEqual(edition_gap(index, family, source, current, words)["candidate_editions"], [old])
        index.meta[source]["effective_date"] = "2013-07-01"
        self.assertIsNone(edition_gap(index, family, source, current, words))
        index.windows = {}
        self.assertEqual(edition_gap(index, family, source, current, words)["candidate_editions"], family)
        for label in ("旧版", "修订前的", "原"):
            text = label + words
            self.assertIsNone(mention(text, [(0, len(text))], words))

    def test_version_markers_exclude_every_target_in_a_chain(self):
        source = "labor_dispute_interp1"
        article = self.index.current_statutes[source][41]
        original = article.paragraphs[0]
        words = next(c["words"] for c in self.rows[source]["citations"] if c["source"]["article"] == 41)
        for label in ("", "2007年版的", "2007年修订的", "旧版的", "2007年修正的", "2007年修改的"):
            with self.subTest(label=label):
                # Insert a synthetic marker in memory only, retaining the pinned citation chain.
                para = replace(original, text=original.text.replace(words, label + words), line_no=1)
                fixture = replace(article, paragraphs=[para])
                index = copy(self.index)
                index.current_statutes = {**index.current_statutes, source: {41: fixture}}
                index.articles = {**index.articles, (source, 41, 0): fixture}
                index.raw = {**index.raw, article.source_file: para.text}
                index.line_data = {**index.line_data, article.source_file: ([para.text], [0])}
                row = next(r for r in report(index)["interpretations"] if r["source"]["edition"] == source)
                if label:
                    self.assertEqual(row["citations"], [])
                    self.assertEqual([r["reason"] for r in row["excluded"]], ["unconfirmed_mention"] * 3)
                else:
                    self.assertEqual(row["excluded"], [])
                    self.assertEqual([r["relation"] for r in row["citations"]], ["registered_edition"] * 3)

    def test_another_book_alone_does_not_confirm_the_registration(self):
        source = "civil_code_succession_interp1"
        ref = next(r for r in extract_refs_for_corpus(self.index.current_statutes)
                   if r.source_law_id == source and r.target_law_id == "civil_code_general")
        with patch("authority_evidence.extract_refs_for_corpus", return_value=[ref]):
            row = next(r for r in report(self.index)["interpretations"] if r["source"]["edition"] == source)
        self.assertIn("no_registered_edition_citation", row["review_reasons"])
        self.assertNotIn("other_law", row["review_reasons"])

    def test_unusable_registration_and_rejected_edges(self):
        for parent, status in [("unknown", "unknown"), ("labor_contract_law_2007", "historical"),
                               ("labor_contract_law_impl", "outside_scope")]:
            self.assertEqual(registration(self.index, parent)[0], status)
        source = "labor_dispute_interp1"
        ref = next(r for r in extract_refs_for_corpus(self.index.current_statutes)
                   if r.source_law_id == source and r.target_law_id == "labor_contract_law")
        refs = [replace(ref, source_article=32, source_para=1), replace(ref, resolved=False),
                replace(ref, target_law_id="labor_contract_law_2007"),
                replace(ref, target_law_id="labor_contract_law_impl")]
        with patch("authority_evidence.extract_refs_for_corpus", return_value=refs):
            row = next(r for r in report(self.index)["interpretations"] if r["source"]["edition"] == source)
        self.assertEqual(row["citations"], [])
        self.assertIn("no_registered_edition_citation", row["review_reasons"])
        self.assertEqual({r["reason"] for r in row["excluded"]}, {"historical_provision", "unresolved_target"})


if __name__ == "__main__":
    unittest.main()
