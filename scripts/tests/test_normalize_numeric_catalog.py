"""Offline regression tests for the numeric catalog, including every source row."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from normalize_numeric_catalog import CATALOG, normalize, parse_amount, read_catalog


class NumericCatalogTests(unittest.TestCase):
    def test_money(self):
        for literal, fen in (("0元", 0), ("0.01元", 1), ("1.23万元", 1230000),
                             ("一亿零三万元", 10003000000), ("两千零五元", 200500)):
            with self.subTest(literal=literal):
                point = {"value": fen, "closed": True}
                self.assertEqual(parse_amount(literal), {"unit": "fen", "lower": point, "upper": point})
        interval = parse_amount("一万元以上不满十万元")
        self.assertEqual(interval["lower"], {"value": 1000000, "closed": True})
        self.assertEqual(interval["upper"], {"value": 10000000, "closed": False})
        self.assertEqual(parse_amount("一万元以上十万元以下的罚款")["upper"],
                         {"value": 10000000, "closed": True})

    def test_exact_fractions(self):
        for text, n, d in (("百分之零点五", 1, 200), ("12.5%", 1, 8), ("千分之三", 3, 1000), ("三分之二", 2, 3),
                           ("万分之五", 1, 2000), ("0.1‰", 1, 10000)):
            interval = parse_amount(text)
            self.assertEqual(interval["unit"], "ratio")
            self.assertEqual(interval["lower"], {"numerator": n, "denominator": d, "closed": True})
        interval = parse_amount("违法所得1.5倍以上五倍以下罚款")
        self.assertEqual(interval, {"unit": "multiple", "base": "违法所得",
                                    "lower": {"numerator": 3, "denominator": 2, "closed": True},
                                    "upper": {"numerator": 5, "denominator": 1, "closed": True}})

    def test_one_sided_limits_and_periods(self):
        for unit in ("个工作日", "日", "天", "年", "个月", "月", "小时"):
            interval = parse_amount("超过十" + unit)
            self.assertEqual(interval, {"unit": unit, "lower": {"value": 10, "closed": False}, "upper": None})
        self.assertEqual(parse_amount("超过一元且低于两元"),
                         {"unit": "fen", "lower": {"value": 100, "closed": False},
                          "upper": {"value": 200, "closed": False}})
        self.assertEqual(parse_amount("不足三日"), {"unit": "日", "lower": None,
                                                   "upper": {"value": 3, "closed": False}})
        self.assertEqual(parse_amount("一年至五年")["upper"], {"value": 5, "closed": True})
        self.assertIsNone(parse_amount("三十日内")["lower"])
        self.assertTrue(parse_amount("不得超过百分之十")["upper"]["closed"])

    def test_no_partial_matches(self):
        for text in ("", "十", "一至五万元", "五元以上三元以下", "五元以上不满五元",
                     "超过一万元以上",
                     "0.001元", "一万二元", "三十十元", "零分之一", "五元或十元", "1e2元",
                     "一倍以上十万元以下", "三分之一至一倍", "三个月至一年", "五日罚款",
                     "违法所得或者货值金额五倍以下", "五倍；不足一万元的按一万元", "三倍以上以下"):
            with self.subTest(text=text):
                self.assertIsNone(parse_amount(text))

    def test_review_is_independent_of_parsing(self):
        with CATALOG.open(encoding="utf-8") as stream:
            source = json.loads(next(stream))
        row = dict(source, amt="一倍", cond=[], exc=[], when="")
        self.assertEqual(normalize(row, 5)["review_reasons"], ["base_required"])
        row.update(amt="十元", cond=[" 甲 ", "甲"], exc=["乙"], when="丙")
        result = normalize(row, 6)
        self.assertEqual(result["review_reasons"], ["cond", "exc", "when"])
        self.assertEqual(result["source"]["cond"], [" 甲 ", "甲"])
        self.assertEqual(result["source"]["exc"], ["乙"])
        for key, invalid in (("cond", None), ("exc", "甲"), ("cond", [1]), ("amt", 3), ("para", True)):
            with self.assertRaisesRegex(ValueError, "line 7"):
                normalize(dict(row, **{key: invalid}), 7)

    def test_duplicate_truncated_and_broken_input(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "rows.jsonl"
            with CATALOG.open(encoding="utf-8") as stream:
                raw = next(stream)
            path.write_text(raw * 2, encoding="utf-8")
            self.assertEqual([x["line"] for x in read_catalog(path, 2)], [1, 2])
            with self.assertRaises(ValueError):
                read_catalog(path, 3)
            for broken in ("\n", "[]", "{", '{"cond":["甲"], "cond":[]}'):
                path.write_text(raw + broken, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "line 2"):
                    read_catalog(path, 2)

    def test_full_export(self):
        command = [sys.executable, str(ROOT / "scripts/normalize_numeric_catalog.py")]
        data = subprocess.check_output(command)
        self.assertEqual(data, subprocess.check_output(command))
        results = list(map(json.loads, data.splitlines()))
        with CATALOG.open(encoding="utf-8") as stream:
            rows = list(map(json.loads, stream))
        self.assertEqual(len(rows), 6895)
        self.assertEqual(len(results), len(rows))
        for line, (row, result) in enumerate(zip(rows, results), 1):
            self.assertEqual(result["line"], line)
            self.assertEqual(result["source"], row)
            self.assertTrue(result["review_reasons"])
        # Identical literal periods have opposite qualifiers in the source.
        for index, qualifier in ((3332, "累计满"), (3333, "累计不满")):
            self.assertIn(qualifier, rows[index]["quote"])
            self.assertEqual(results[index]["interval"]["lower"]["value"], 183)
            self.assertIn("source_context_unverified", results[index]["review_reasons"])
        self.assertEqual(results[763]["interval"]["unit"], "multiple")
        for index in (781, 782):
            self.assertIsNone(results[index]["interval"])
        summary = json.loads(subprocess.check_output(command + ["--check"]))
        self.assertEqual(sum(summary["units"].values()), len(rows))
        self.assertEqual(summary["review_reasons"]["missing_amt"], sum(not r["amt"] for r in rows))


if __name__ == "__main__":
    unittest.main()
