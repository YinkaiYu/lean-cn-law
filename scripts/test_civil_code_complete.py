"""Check the published Civil Code ranges and every explicit article-number citation in its body."""
from hashlib import sha256
import json
from pathlib import Path
import re
import unittest

from parsers import (ARTICLE_LABEL, ArticleMap, Coverage, civil_code_target, extract_refs_for_corpus,
                     parse_article_label, parse_single_markdown)


ROOT = Path(__file__).resolve().parents[1]
BOOKS = (
    ("civil_code_general", 1, 204),
    ("civil_code_property", 205, 462),
    ("civil_code_contracts", 463, 988),
    ("civil_code_personality", 989, 1039),
    ("civil_code_family", 1040, 1118),
    ("civil_code_succession", 1119, 1163),
    ("civil_code_tort", 1164, 1258),
    ("civil_code_supplementary", 1259, 1260),
)


class CompleteCivilCodeTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.books = {}
        for law_id, _, _ in BOOKS:
            rel = f"corpus/{law_id}.md"
            cls.books[law_id] = parse_single_markdown(law_id, ROOT / rel, rel)
        cls.refs = extract_refs_for_corpus({
            law_id: ArticleMap(cls.books[law_id], "body", Coverage(law_id, "body", tuple(range(first, last + 1))))
            for law_id, first, last in BOOKS
        })

    def test_physical_text_follows_the_promulgated_order(self):
        manifest = json.loads((ROOT / "corpus/manifest.json").read_text(encoding="utf8"))
        rows = {r["id"]: r for r in manifest["corpora"]}
        numbers = []
        for law_id, first, last in BOOKS:
            articles = sorted(self.books[law_id], key=lambda a: a.line_no)
            printed = [a.article_no for a in articles]
            self.assertEqual(printed, list(range(first, last + 1)), law_id)
            self.assertEqual(rows[law_id]["enacted_date"], "2020-05-28")
            self.assertEqual(rows[law_id]["effective_date"], "2021-01-01")
            numbers.extend(printed)
        self.assertEqual(numbers, list(range(1, 1261)))

    def test_official_article_and_paragraph_fingerprint(self):
        # The SPC text and Yueyang's full publication of Presidential Order 45 independently
        # produce this digest. Preserve paragraph/item breaks and punctuation, ignoring whitespace.
        digest = sha256()
        for articles in self.books.values():
            for article in articles:
                segments = [re.sub(r"\s", "", segment) for para in article.paragraphs
                            for segment in (para.text, *para.items)]
                record = "\n".join([str(article.article_no), *segments]) + "\n\n"
                digest.update(record.encode("utf8"))
        self.assertEqual(digest.hexdigest(),
                         "fb2622688dabbf36866d8ba9628954077e9d8a3505ef956e7c9ca632d148357a")

    def test_article_numbers_in_body_all_have_resolved_edges(self):
        # Independent of the chain extractor: read each article token in text and printed items.
        # In the 2020 enactment all such explicit, numbered references in the Code name the Code itself.
        edges = {(r.source_law_id, r.source_article, r.source_para, r.target_law_id, r.target_article)
                 for r in self.refs if r.resolved and not r.is_external}
        self.assertTrue(all(r.resolved and not r.is_external for r in self.refs))
        tokens = []
        for law_id, articles in self.books.items():
            for article in articles:
                for para in article.paragraphs:
                    for label in re.finditer(ARTICLE_LABEL, "\n".join([para.text, *para.items])):
                        number = parse_article_label(label.group(0))
                        target = civil_code_target(number)
                        tokens.append((law_id, article.article_no, para.para_no, target, number))
        self.assertEqual(len(tokens), 62)
        self.assertEqual(set(tokens) - edges, set())
        self.assertEqual({(src, dst) for law, src, _, target, dst in tokens if law != target},
                         {(466, 142), (474, 137), (475, 141), (484, 137), (485, 141)})

    def test_no_civil_code_targets_remain_external_in_repository_audit(self):
        audit = json.loads((ROOT / "reports/skeleton_audit.json").read_text(encoding="utf8"))
        self.assertTrue(all(not row["target"].startswith("civil_code")
                            for row in audit["external_ref_details"]))


if __name__ == "__main__":
    unittest.main()
