"""Check the bilingual article index against the numbered text of the Legislation Law."""
import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from parsers import parse_cn_numeral


class LegislationCoverageTests(unittest.TestCase):
    def setUp(self):
        self.corpus = ROOT / "corpus/legislation_law.md"
        self.lines = self.corpus.read_text(encoding="utf-8").splitlines()
        self.article = re.compile(r"^第([零一二三四五六七八九十百]+)条\s")

    def test_chapters_and_sections_precede_their_first_articles(self):
        # Two headings can introduce the same article (Chapter II, Section 1).
        headings = []
        articles_seen = 0
        for line in self.lines:
            if match := re.match(r"^## 第([一二三四五六]+)(章|节)\s", line):
                headings.append((articles_seen + 1, match[2], parse_cn_numeral(match[1])))
            if self.article.match(line):
                articles_seen += 1
        self.assertEqual(headings, [
            (1, "章", 1), (10, "章", 2), (10, "节", 1), (17, "节", 2),
            (29, "节", 3), (48, "节", 4), (54, "节", 5), (72, "章", 3),
            (80, "章", 4), (80, "节", 1), (91, "节", 2), (98, "章", 5),
            (117, "章", 6),
        ])

    def test_each_article_links_to_its_source_in_both_languages(self):
        source = []
        for line_number, line in enumerate(self.lines, 1):
            if article := self.article.match(line):
                source.append((parse_cn_numeral(article[1]), line_number))
        self.assertEqual([n for n, _ in source], list(range(1, 121)))

        row_link = re.compile(r"^\|\s*\[(\d+)\]\(([^)#]+)#L(\d+)\)")
        parts = [("foundations", 1, 16), ("npc", 17, 54), ("local", 55, 97), ("review", 98, 120)]
        for directory in (
            ROOT / "docs/topics/constitutional",
            ROOT / "docs/en/topics/constitutional",
        ):
            index = (directory / "legislation-law.md").read_text(encoding="utf-8")
            index_rows = re.findall(
                r"^\| \[(?:第 )?(\d+)[–-](\d+)(?: 条)?\]\(([^)]+)\) \|",
                index, re.MULTILINE,
            )
            self.assertEqual(
                index_rows,
                [(str(first), str(last), f"legislation-{name}.md") for name, first, last in parts],
            )
            for name, first, last in parts:
                with self.subTest(language=directory, part=name):
                    page = directory / f"legislation-{name}.md"
                    rows = []
                    for line in page.read_text(encoding="utf-8").splitlines():
                        if match := row_link.match(line):
                            self.assertEqual((directory / match[2]).resolve(), self.corpus)
                            rows.append((int(match[1]), int(match[3])))
                    self.assertEqual(rows, source[first - 1:last])
