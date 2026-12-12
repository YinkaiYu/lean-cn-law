"""Protect the numbered tiers and unnumbered continuation in Order No. 481."""
from pathlib import Path
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from parsers import child_paths, parse_single_markdown

LAW = "litigation_fee_measures"
FILE = Path("corpus") / f"{LAW}.md"


class LitigationFeeStructureTests(unittest.TestCase):
    def test_fee_schedule_boundaries(self):
        articles = parse_single_markdown(LAW, ROOT / FILE, str(FILE))
        self.assertEqual([a.article_no for a in articles], list(range(1, 57)))
        acceptance, applications = articles[12:14]
        self.assertEqual(child_paths(acceptance)[1:11], [[1, 1, i] for i in range(1, 11)])
        self.assertEqual(len(acceptance.paragraphs), 2)
        self.assertTrue(acceptance.paragraphs[1].text.startswith("省、自治区、直辖市人民政府"))
        self.assertEqual(len(applications.paragraphs), 1)
        preservation, order = applications.paragraphs[0].items[1:3]
        self.assertTrue(preservation.splitlines()[1].endswith("最多不超过5000元。"))
        self.assertTrue(order.startswith("(三)依法申请支付令的"))

    def test_missing_preservation_schedule_cannot_absorb_payment_order(self):
        lines = (ROOT / FILE).read_text(encoding="utf-8").splitlines()
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / FILE.name
            path.write_text("\n".join(s for s in lines if not s.startswith("财产数额不超过1000元")),
                            encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "missing an item continuation block"):
                parse_single_markdown(LAW, path, str(FILE))
