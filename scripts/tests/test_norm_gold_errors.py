"""Small synthetic #974 reports, with no dependency on the scorer or corpus."""
from unittest.mock import patch
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import norm_gold_errors as errors


def position(article=1):
    return dict(as_of="2024-02-29", source=dict(corpus="sample", sha256="a" * 64,
                article=article, suffix=2, path=[1, 2, 3]),
                matches=[], false_positives=[], false_negatives=[])


def ratio(n, d, value):
    return dict(numerator=n, denominator=d, value=value)


def report():
    p = position()
    p["matches"] = [dict(gold_line=1, prediction_line=1)]
    p["false_positives"] = [
        dict(prediction_line=3, reason="duplicate_prediction", first_line=1),
        dict(prediction_line=5, reason="field_mismatch", compare_gold_line=4, fields=["who", "amt"]),
        dict(prediction_line=6, reason="duplicate_prediction", first_line=5)]
    p["false_negatives"] = [
        dict(gold_line=4, reason="field_mismatch", compare_prediction_line=5, fields=["who", "amt"])]
    return dict(scope="all_input_rows", rule_fields="kind who what quote when amt scope cond exc external_facts refs".split(),
                positions=[p], tp=1, fp=3, fn=1, precision=ratio(1, 4, "1/4"), recall=ratio(1, 2, "1/2"))


class ErrorReportTest(unittest.TestCase):
    def test_examples_are_not_extra_errors(self):
        data = report()
        p = data["positions"][0]
        p["false_negatives"].append(dict(gold_line=8, reason="field_mismatch",
                                         compare_prediction_line=5, fields=["what", "amt", "refs"]))
        data.update(fn=2, recall=ratio(1, 3, "1/3"))
        out = errors.analyze(data)
        self.assertEqual((out["tp"], out["fp"], out["fn"]), (1, 3, 2))
        self.assertEqual(out["prediction"]["reasons"], {"field_mismatch": 1, "duplicate_prediction": 2})
        self.assertEqual(out["gold"]["reasons"], {"field_mismatch": 2})
        self.assertEqual(out["prediction"]["fields"], {"who": 1, "amt": 1})
        self.assertEqual(out["gold"]["fields"], {"who": 1, "amt": 2, "what": 1, "refs": 1})
        detail = out["by_source"][0]["positions"][0]
        self.assertEqual(detail["counts"]["fp"], 3)
        for key in p:
            self.assertEqual(detail[key], p[key])

    def test_source_versions_dates_and_paths(self):
        data = report()
        for index, key in enumerate(("article", "suffix", "path", "corpus", "sha256", "as_of"), 10):
            p = position()
            if key == "as_of":
                p[key] = "2024-03-01"
            else:
                p["source"][key] = dict(article=0, suffix=0, path=[], corpus="other", sha256="b"*64)[key]
            p["false_negatives"] = [dict(gold_line=index, reason="no_prediction_at_position")]
            data["positions"].append(p)
        data.update(fn=7, recall=ratio(1, 8, "1/8"))
        out = errors.analyze(data)
        self.assertEqual(sorted(s["fn"] for s in out["by_source"]), [1, 1, 1, 4])
        self.assertEqual(out["gold"]["reasons"]["no_prediction_at_position"], 6)
        for s in out["by_source"]:
            for key in ("tp", "fp", "fn"):
                self.assertEqual(sum(p["counts"][key] for p in s["positions"]), s[key])
        data["positions"].reverse()
        self.assertEqual(errors.analyze(data), out)

    def test_empty_and_one_sided(self):
        data = report()
        data.update(positions=[], tp=0, fp=0, fn=0, precision=ratio(0, 0, None), recall=ratio(0, 0, None))
        self.assertEqual(errors.analyze(data)["by_source"], [])
        p = position()
        p["false_positives"] = [dict(prediction_line=8, reason="no_gold_at_position")]
        data.update(positions=[p], fp=1, precision=ratio(0, 1, "0"))
        self.assertEqual(errors.analyze(data)["fp"], 1)
        p["false_positives"] = []
        p["false_negatives"] = [dict(gold_line=2, reason="no_prediction_at_position")]
        data.update(fn=1, fp=0, precision=ratio(0, 0, None), recall=ratio(0, 1, "0"))
        self.assertEqual(errors.analyze(data)["fn"], 1)
        data["precision"]["value"] = "0"
        self.assertRaises(ValueError, errors.analyze, data)

    def test_only_duplicates_left_on_prediction_side(self):
        data = report()
        p = data["positions"][0]
        p["false_positives"] = p["false_positives"][:1]
        p["false_negatives"] = [dict(gold_line=4, reason="no_remaining_prediction")]
        data.update(fp=1, precision=ratio(1, 2, "1/2"))
        self.assertEqual(errors.analyze(data)["fn"], 1)
        p["false_negatives"] = []
        p["false_positives"].append(dict(prediction_line=9, reason="no_remaining_gold"))
        data.update(fp=2, fn=0, precision=ratio(1, 3, "1/3"), recall=ratio(1, 1, "1"))
        self.assertEqual(errors.analyze(data)["fp"], 2)

    def test_missing_extra_or_corrupted_fields(self):
        data = report()
        p = data["positions"][0]
        duplicate, mismatch, last = p["false_positives"]
        for obj in (data, p, p["source"], data["precision"], data["recall"], *p["matches"],
                    *p["false_positives"], *p["false_negatives"]):
            for key in list(obj):
                with self.subTest(key=key):
                    value = obj.pop(key)
                    self.assertRaises(ValueError, errors.analyze, data)
                    obj[key] = value
        for obj, key, values in [
            (data, "scope", ["partial"]), (data, "rule_fields", [[], data["rule_fields"][::-1]]),
            (data, "positions", [{}, [p, p], [position()]]), (data, "tp", [True, 2]),
            (data, "fp", [3.0, 2]), (data, "fn", [0]), (data, "errors", [[]]),
            (data["precision"], "numerator", [True, 0]), (data["recall"], "denominator", [1, 2.0]),
            (data["precision"], "value", ["2/8", 0.25, None]),
            (p, "as_of", ["2024-02-30", "20240229"]), (p["source"], "corpus", ["", " "]),
            (p["source"], "path", [[True], [0], [1]*4]), (p["source"], "article", [-1, True]),
            (p["source"], "sha256", ["g"*64]), (p["source"], "suffix", [False]),
            (duplicate, "first_line", [True, 2, 5]), (last, "first_line", [3, 6]),
            (mismatch, "fields", [[], 1, ["amt", "who"], ["who"]*2, ["other"], ["what", "amt"]]),
            (mismatch, "compare_gold_line", [1, 5]), (mismatch, "prediction_line", [1, 0, True]),
            (p["false_negatives"][0], "compare_prediction_line", [1, 6]),
            (p["false_negatives"][0], "reason", ["duplicate_prediction", "no_prediction_at_position"]),
        ]:
            for value in values:
                with self.subTest(key=key, value=value), patch.dict(obj, {key: value}):
                    self.assertRaises(ValueError, errors.analyze, data)

    def test_tied_examples_follow_rule_order_not_line_numbers(self):
        data = report()
        p = data["positions"][0]
        p["matches"] = []
        p["false_positives"] = [
            dict(prediction_line=n, reason="field_mismatch", compare_gold_line=8, fields=["amt"])
            for n in (9, 2)]
        p["false_negatives"] = [
            dict(gold_line=n, reason="field_mismatch", compare_prediction_line=9, fields=["amt"])
            for n in (8, 1)]
        data.update(tp=0, fp=2, fn=2, precision=ratio(0, 2, "0"), recall=ratio(0, 2, "0"))
        self.assertEqual(errors.analyze(data)["fp"], 2)
        p["false_positives"][1]["compare_gold_line"] = 1
        p["false_negatives"][0]["compare_prediction_line"] = 2
        self.assertRaises(ValueError, errors.analyze, data)

    def test_cross_position_line_reuse(self):
        data = report()
        p = position(2)
        p["matches"].append(dict(gold_line=4, prediction_line=8))
        data.update(tp=2, precision=ratio(2, 5, "2/5"), recall=ratio(2, 3, "2/3"))
        data["positions"].append(p)
        self.assertRaises(ValueError, errors.analyze, data)
        p["matches"][0].update(gold_line=9, prediction_line=6)
        self.assertRaises(ValueError, errors.analyze, data)

    def test_cli_all_or_nothing(self):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "report.json"
            valid = json.dumps(report()).encode()
            for payload in (valid, b"\xff", b"{", b'{"errors":[]}', b'null',
                            valid.replace(b'"tp": 1', b'"tp": 0, "tp": 1')):
                path.write_bytes(payload)
                proc = subprocess.run([sys.executable, errors.__file__, path], capture_output=True)
                if payload == valid:
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    self.assertEqual(json.loads(proc.stdout), errors.analyze(report()))
                else:
                    self.assertEqual(proc.returncode, 1)
                    self.assertFalse(proc.stdout)
                    self.assertNotIn(b"Traceback", proc.stderr)


if __name__ == "__main__":
    unittest.main()
