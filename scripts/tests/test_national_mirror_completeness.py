"""Offline regression tests for the pinned national mirror's loaded sources."""

import csv
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import national_batch_audit as audit


class NationalMirrorCompletenessTest(unittest.TestCase):
    LAW = "法律/测试法"
    DECISION = "决定/2020/测试决定.md"
    FULL = "法律/测试规定"

    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.mirror = self.root / "mirror"
        self.mirror.mkdir()
        self.catalog = self.root / "catalog.csv"
        self.lock = self.root / "mirror.json"
        self.sources = self.root / "sources.json"
        self.sources.write_text('{}', encoding="utf-8")
        mocks = patch.multiple(
            audit, CATALOG_CSV=self.catalog, MIRROR_LOCK=self.lock,
            SOURCES_LOCK=self.sources,
        )
        mocks.start()
        self.addCleanup(mocks.stop)
        head = patch.object(audit.subprocess, "check_output",
                            return_value=audit.PINNED_COMMIT + "\n")
        head.start()
        self.addCleanup(head.stop)
        dates = patch.object(audit, "batch_git_last_dates", return_value={})
        dates.start()
        self.addCleanup(dates.stop)

    def configure(self, *entries):
        """Entries: (path, title, numbered count, mirror state, catalog repeal)."""
        with self.catalog.open("w", encoding="utf-8", newline="") as f:
            writer = csv.DictWriter(f, fieldnames=[
                "serial", "department", "title", "effective", "repeal",
            ])
            writer.writeheader()
            for i, (_, title, _, _, repeal) in enumerate(entries, 1):
                writer.writerow(dict(serial=i, department="测试", title=title,
                                     effective="2020-01-01", repeal=repeal))
        instruments = [dict(path=p, title=t, articles=n, state=s,
                            effective="2020-01-01")
                       for p, t, n, s, _ in entries]
        # An unrelated locked source need not be checked out.
        instruments.append(dict(path="法律/其他法", title="其他法", articles=99,
                                state="text", effective="2020-01-01"))
        self.lock.write_text(json.dumps(dict(commit=audit.PINNED_COMMIT,
                                             instruments=instruments)), encoding="utf-8")

    def write(self, rel, raw):
        path = self.mirror / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(raw, encoding="utf-8")

    def numbered(self):
        self.configure((self.LAW, "测试法", 2, "text", ""))
        self.write(f"{self.LAW}/第001条.md", "# 第1条\n测试正文。\n")
        self.write(f"{self.LAW}/第001条之一.md", "# 第1条之一\n测试增设条文。\n")

    def test_complete_numbered_and_unrelated_source_absent(self):
        self.numbered()
        records, errata = audit.load_national_310(self.mirror)
        self.assertEqual(len(records), 1)
        self.assertEqual(errata, [])
        self.assertEqual(len(records[0].articles), 2)
        self.assertIn(1, records[0].articles)
        self.assertFalse(records[0].is_decision_file)
        self.assertEqual(records[0].raw_text_full, "")

    def test_missing_numbered_article(self):
        self.numbered()
        (self.mirror / self.LAW / "第001条之一.md").unlink()
        with self.assertRaisesRegex(ValueError, self.LAW + r": expected 2.*actual 1"):
            audit.load_national_310(self.mirror)

    def test_duplicate_number_cannot_hide_missing_article(self):
        self.numbered()
        (self.mirror / self.LAW / "第001条之一.md").unlink()
        self.write(f"{self.LAW}/第1条.md", "# 第1条\n重复编号。\n")
        with self.assertRaisesRegex(ValueError, self.LAW + r": expected 2.*actual 1"):
            audit.load_national_310(self.mirror)

    def test_missing_directory(self):
        self.configure((self.LAW, "测试法", 2, "text", ""))
        with self.assertRaisesRegex(ValueError, self.LAW + r": expected directory.*actual missing"):
            audit.load_national_310(self.mirror)

    def test_empty_directory(self):
        self.configure((self.LAW, "测试法", 2, "text", ""))
        self.write(f"{self.LAW}/README.md", "# 测试法\n")
        with self.assertRaisesRegex(ValueError, self.LAW + r": expected 2.*actual 0"):
            audit.load_national_310(self.mirror)

    def test_decision_representation_preserved(self):
        self.configure((self.DECISION, "测试决定", 0, "text", ""))
        raw = "---\ntitle: 测试决定\n---\n# 测试决定\n\n决定正文。\n"
        self.write(self.DECISION, raw)
        records, _ = audit.load_national_310(self.mirror)
        rec = records[0]
        self.assertTrue(rec.is_decision_file)
        self.assertEqual(rec.raw_text_full, raw)
        self.assertEqual(set(rec.articles), {0})
        self.assertEqual(rec.articles[0].source_file, self.DECISION)
        self.assertEqual(rec.articles[0].full_text, "决定正文。")

    def test_missing_or_wrong_type_decision(self):
        self.configure((self.DECISION, "测试决定", 0, "text", ""))
        for wrong_type in (False, True):
            with self.subTest(wrong_type=wrong_type):
                if wrong_type:
                    (self.mirror / self.DECISION).mkdir(parents=True)
                with self.assertRaisesRegex(ValueError, r"expected decision file.*actual missing"):
                    audit.load_national_310(self.mirror)

    def test_empty_decision_body(self):
        self.configure((self.DECISION, "测试决定", 0, "text", ""))
        self.write(self.DECISION, "---\ntitle: 测试决定\n---\n# 测试决定\n")
        with self.assertRaisesRegex(ValueError, r"expected decision body.*actual zero"):
            audit.load_national_310(self.mirror)

    def test_full_text_representation_preserved(self):
        self.configure((self.FULL, "测试规定", 0, "text", ""))
        self.write(f"{self.FULL}/全文.md", "# 测试规定\n无编号正文。\n")
        records, _ = audit.load_national_310(self.mirror)
        rec = records[0]
        self.assertEqual(rec.articles, {})
        self.assertEqual(rec.raw_text_full, "")
        self.assertFalse(rec.is_decision_file)

    def test_missing_full_text(self):
        self.configure((self.FULL, "测试规定", 0, "text", ""))
        self.write(f"{self.FULL}/README.md", "# 测试规定\n")
        with self.assertRaisesRegex(ValueError, self.FULL + r"/全文\.md: expected.*actual missing"):
            audit.load_national_310(self.mirror)

    def test_empty_full_text(self):
        self.configure((self.FULL, "测试规定", 0, "text", ""))
        self.write(f"{self.FULL}/全文.md", " \n")
        with self.assertRaisesRegex(ValueError, self.FULL + r"/全文\.md: expected.*actual empty"):
            audit.load_national_310(self.mirror)

    def test_title_only_numbered_article(self):
        self.numbered()
        rel = f"{self.LAW}/第001条.md"
        for raw in ("# 第1条\n\n", "# 第1条\n<!-- metadata only -->\n",
                    "<!-- INFO START -->\n来源: 测试\n<!-- INFO END -->\n# 第1条\n"):
            with self.subTest(raw=raw):
                self.write(rel, raw)
                with self.assertRaisesRegex(ValueError, rel + r": expected numbered.*actual empty"):
                    audit.load_national_310(self.mirror)

    def test_numbered_numeric_and_deleted_body_preserved_without_reread(self):
        self.numbered()
        rel = f"{self.LAW}/第001条.md"
        self.write(rel, "<!-- INFO START -->\n来源: 测试\n<!-- INFO END -->\n# 第一条\n123\n")
        suffix = f"{self.LAW}/第001条之一.md"
        self.write(suffix, "# 第一条之一\n（删去）\n")
        with patch.object(Path, "read_text", autospec=True, side_effect=Path.read_text) as read:
            records, _ = audit.load_national_310(self.mirror)
        self.assertEqual([a.full_text for a in records[0].articles.values()], ["123", "（删去）"])
        for path in (rel, suffix):
            self.assertEqual(sum(call.args[0] == self.mirror / path for call in read.call_args_list), 1)

    def test_pinned_original_empty_article_preserved(self):
        law = "法律/海上交通安全法"
        self.configure((law, "海上交通安全法", 2, "text", ""))
        self.write(f"{law}/第113条.md", "# 第一百一十三条\n\n")
        self.write(f"{law}/第114条.md", "# 第一百一十四条\n本法正文。\n")
        records, _ = audit.load_national_310(self.mirror)
        self.assertEqual(records[0].articles[113].paragraphs, [])
        self.assertEqual(records[0].articles[114].full_text, "本法正文。")
        self.write(f"{law}/第114条.md", "# 第一百一十四条\n")
        with self.assertRaisesRegex(ValueError, law + r"/第114条.md: expected numbered"):
            audit.load_national_310(self.mirror)

    def test_empty_113_not_exempt_in_other_source_or_commit(self):
        self.configure((self.LAW, "测试法", 1, "text", ""))
        self.write(f"{self.LAW}/第113条.md", "# 第一百一十三条\n\n")
        with self.assertRaisesRegex(ValueError, self.LAW + r"/第113条.md: expected numbered"):
            audit.load_national_310(self.mirror)
        law = "法律/海上交通安全法"
        self.configure((law, "海上交通安全法", 1, "text", ""))
        self.write(f"{law}/第113条.md", "# 第一百一十三条\n\n")
        other = "f" * 40
        with patch.object(audit, "PINNED_COMMIT", other), patch.object(
                audit.subprocess, "check_output", return_value=other + "\n"):
            with self.assertRaisesRegex(ValueError, law + r"/第113条.md: expected numbered"):
                audit.load_national_310(self.mirror)

    def test_metadata_only_unnumbered_sources(self):
        for rel, title, diagnostic in (
            (self.DECISION, "测试决定", r"expected decision body.*actual zero"),
            (f"{self.FULL}/全文.md", "测试规定", r"expected full-text body.*actual empty"),
        ):
            mpath = self.DECISION if rel == self.DECISION else self.FULL
            self.configure((mpath, title, 0, "text", ""))
            for raw in (
                f"---\ntitle: {title}\n---\n",
                f"---\ntitle: {title}\n---\n# {title}\n",
                f"---\ntitle: {title}\n",  # Truncated YAML
                f"# {title}\n{title}\n（1980年9月29日通过）\n",
                f"<!-- INFO START -->\n来源: {title}\n<!-- INFO END -->\n# {title}\n",
                f"<!-- INFO START -->\n来源: {title}\n",  # Truncated INFO
                "<!-- metadata only\ncontinued -->\n",
            ):
                with self.subTest(rel=rel, raw=raw):
                    self.write(rel, raw)
                    with self.assertRaisesRegex(ValueError, diagnostic):
                        audit.load_national_310(self.mirror)

    def test_unnumbered_metadata_with_real_body_preserves_representation(self):
        for raw in (
            "---\ntitle: 测试决定\n---\n# 测试决定\n（1980年9月29日通过）\n123\n",
            "<!-- INFO START -->\n来源: 测试决定\n<!-- INFO END -->\n# 测试决定\n123\n",
        ):
            with self.subTest(raw=raw):
                self.configure((self.DECISION, "测试决定", 0, "text", ""))
                self.write(self.DECISION, raw)
                records, _ = audit.load_national_310(self.mirror)
                rec = records[0]
                self.assertEqual(rec.raw_text_full, raw)
                self.assertTrue(rec.is_decision_file)
                self.assertEqual(set(rec.articles), {0})
                # Preserve even the old INFO paragraph numbering/content.
                body = raw[4:].partition("\n---\n")[2] if raw.startswith("---\n") else raw
                self.assertEqual([(p.para_no, p.text, p.line_no) for p in rec.articles[0].paragraphs],
                                 [(i, line.strip(), i) for i, line in enumerate(body.splitlines(), 1)
                                  if line.strip() and not line.strip().startswith("#")])
                self.configure((self.FULL, "测试决定", 0, "text", ""))
                self.write(f"{self.FULL}/全文.md", raw)
                records, _ = audit.load_national_310(self.mirror)
                self.assertEqual(records[0].articles, {})
                self.assertEqual(records[0].raw_text_full, "")
                self.assertFalse(records[0].is_decision_file)

    def test_repealed_sources_not_required(self):
        self.configure(
            ("法律/旧法", "旧法", 3, "repealed_text", ""),
            ("法律/废止公告", "废止公告", 0, "repeal_notice", ""),
            (self.DECISION, "测试决定", 0, "text", "2020-02-01"),
        )
        records, errata = audit.load_national_310(self.mirror)
        self.assertEqual(len(records), 3)
        self.assertTrue(all(r.repealed_in_mirror and not r.articles for r in records))
        self.assertEqual([e["kind"] for e in errata], ["missing_repeal_marker_in_mirror"])


if __name__ == "__main__":
    unittest.main()
