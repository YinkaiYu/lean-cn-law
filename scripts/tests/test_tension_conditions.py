"""Synthetic annotations only. No legal interpretation of the archive."""
from contextlib import redirect_stderr
import copy
import hashlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import call, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_tension_conditions import CANDIDATES, candidate_id, evaluate, read_rows, screen


def span(lo, hi, left=True, right=True):
    return dict(lower=lo, upper=hi, lower_closed=left, upper_closed=right)


class Conditions(unittest.TestCase):
    def setUp(self):
        def norm(article, kind, quote):
            return dict(article=article, para=1, kind=kind, what="模拟操作", quote=quote)

        self.raw = dict(law_id="demo", actor="模拟主体", title_zh="模拟规则",
                        norm_a=norm("1", "duty", "模拟甲条件"),
                        norm_b=norm("2", "exemption", "模拟乙条件"),
                        shared_bigrams=["模拟"], overlap_score=100)

        def side(key, interval):
            return dict(source=self.raw[key].copy(), basis=self.raw[key]["quote"],
                        variable="长度", unit="米", scope="同一试件同一测次",
                        domain="rational", interval=interval, exceptions=[], complete=True)

        self.note = dict(candidate_id=candidate_id(self.raw), reviewer="test",
                         norm_a=side("norm_a", span("0", "1/3")),
                         norm_b=side("norm_b", span("1/3", "2")))

    def check(self, status, witness=None):
        out = evaluate(self.raw, self.note)
        self.assertEqual(out["status"], status, out)
        self.assertEqual(out.get("witness"), witness)
        if status != "overlap":
            self.assertTrue(out["reason"])
        for key in ("norm_a", "norm_b"):
            self.assertEqual(out[key], self.raw[key])

    def test_touch_and_gap(self):
        self.check("overlap", "1/3")
        self.note["norm_b"]["interval"]["lower_closed"] = False
        self.check("disjoint")
        self.note["norm_b"]["interval"] = span("1", "2")
        self.check("disjoint")

    def test_exact_and_exceptions(self):
        self.note["norm_a"]["interval"] = span("0", "1")
        self.note["norm_a"]["exceptions"] = [span("0", "0.5")]
        self.note["norm_b"]["exceptions"] = [span("0.500000000000000001", "1")]
        self.check("overlap", "1000000000000000001/2000000000000000000")
        self.note["norm_b"]["exceptions"].append(span("1/2", "1"))
        self.check("disjoint")

    def test_point_exclusion(self):
        self.note["norm_b"]["exceptions"] = [span("1/3", "1/3")]
        self.check("disjoint")

    def test_unknowns(self):
        for key, value in [
            ("unit", "厘米"), ("scope", "不同测次"), ("variable", "高度"),
            ("domain", "integer"), ("basis", "模拟甲条件"), ("complete", 1),
            ("exceptions", None), ("exceptions", [span("1", "0")]),
            ("interval", span(0.1, "1")), ("interval", span("1", "1", False)),
            ("interval", span("0", "1/0")), ("interval", span("0", "1", 1)),
            ("interval", span("NaN", "1")), ("unknown", "另有条件"),
            ("source", self.raw["norm_a"]), ("source", dict(self.raw["norm_b"], para=True)),
        ]:
            with self.subTest(key=key, value=value):
                note = copy.deepcopy(self.note)
                note["norm_b"][key] = value
                self.assertEqual(evaluate(self.raw, note)["status"], "pending")
        del self.note["norm_a"]["exceptions"]
        self.check("pending")

    def test_whole_candidate(self):
        self.raw["extra"] = "另一个版本"
        self.check("pending")
        self.assertEqual(candidate_id(self.raw), candidate_id(dict(reversed(self.raw.items()))))

    def test_one_hash_per_candidate(self):
        other = dict(self.raw, actor="另一主体")
        rows = [self.raw, other]
        payloads = [json.dumps(row, ensure_ascii=False, sort_keys=True,
                               separators=(",", ":"), allow_nan=False).encode("utf-8")
                    for row in rows]
        for reviews, expected in [([], "pending"), ([self.note], "overlap"),
                                  ([self.note] * 2, "pending")]:
            with self.subTest(count=len(reviews)), patch(
                "check_tension_conditions.hashlib.sha256", wraps=hashlib.sha256
            ) as digest:
                results = list(screen(rows, reviews))
                self.assertEqual([r["status"] for r in results], [expected, "pending"])
                self.assertEqual(digest.call_args_list, [call(data) for data in payloads])
        with patch("check_tension_conditions.hashlib.sha256", wraps=hashlib.sha256) as digest:
            self.assertEqual(evaluate(other, self.note)["status"], "pending")
            digest.assert_called_once_with(payloads[1])

    def test_batch(self):
        self.assertEqual(list(screen([self.raw], [self.note] * 2))[0]["status"], "pending")
        self.assertEqual(list(screen([self.raw], []))[0]["status"], "pending")
        self.assertEqual(list(screen([self.raw], [self.note]))[0]["status"], "overlap")

    def test_only_one_point_survives(self):
        self.note["norm_a"]["interval"] = span("0", "2")
        self.note["norm_a"]["exceptions"] = [span("0", "1", True, False)]
        self.note["norm_b"]["exceptions"] = [span("1", "2", False, True)]
        self.check("overlap", "1")

    def test_unknown_evidence(self):
        for key in ("scope", "unit", "variable"):
            for side in ("norm_a", "norm_b"):
                self.note[side][key] = "未明确"
            self.check("pending")
            for side in ("norm_a", "norm_b"):
                self.note[side][key] = key
        self.raw["norm_b"]["condition"] = "另有条件"
        self.note["norm_b"]["source"] = self.raw["norm_b"].copy()
        self.note["candidate_id"] = candidate_id(self.raw)
        self.check("pending")

    def test_annotation_order_and_missing_id(self):
        other = dict(self.raw, law_id="other")
        other_note = copy.deepcopy(self.note)
        other_note["candidate_id"] = candidate_id(other)
        other_note["norm_a"]["interval"] = span("-1", "0")
        for reviews in ([other_note, self.note], [self.note, other_note]):
            result = list(screen([self.raw, other], reviews))
            self.assertEqual([x["status"] for x in result], ["overlap", "disjoint"])
        with redirect_stderr(io.StringIO()) as errors:
            result = list(screen([self.raw, other], [{}, other_note]))
        self.assertIn("candidate_id", errors.getvalue())
        self.assertEqual([x["status"] for x in result], ["pending", "disjoint"])

    def test_invalid_jsonl(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "notes.jsonl"
            for line in ('{"x":1,"x":2}', '{"x":NaN}', '{"x":Infinity}'):
                path.write_text(line, encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "notes.jsonl:1"):
                    list(read_rows(path))

    def test_archive_without_annotations(self):
        rows = list(read_rows(CANDIDATES))
        self.assertTrue(rows)
        for raw, result in zip(rows, screen(rows, []), strict=True):
            encoded = json.dumps(raw, ensure_ascii=False, sort_keys=True,
                                 separators=(",", ":"), allow_nan=False).encode("utf-8")
            self.assertEqual(result["candidate_id"], hashlib.sha256(encoded).hexdigest())
            self.assertEqual(result["status"], "pending")
            self.assertEqual(result["norm_a"], raw["norm_a"])
            self.assertEqual(result["norm_b"], raw["norm_b"])
