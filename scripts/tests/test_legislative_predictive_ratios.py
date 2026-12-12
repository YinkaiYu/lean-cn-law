"""Offline regression tests for legislative backtest risk and odds ratios."""

import io
import json
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import legislative_predictive_power as history  # noqa: E402


ANCHOR = "2021-01-02"


def evaluate(fa, fn, ua, un):
    timeline = {}
    cache = {"flagged": "工商行政管理部门。", "clear": "测试正文。"}
    for kind, amended, unchanged in (("flagged", fa, fn), ("clear", ua, un)):
        for i in range(amended + unchanged):
            versions = [(ANCHOR, kind, "")]
            if i < amended:
                versions.append(("2021-03-01", "clear", ""))
            timeline[f"{kind}{i}"] = versions

    with patch.object(history, "list_law_blobs_at_commit", lambda mirror, sha, law: (None, [sha])):
        return history.evaluate_anchor(Path("."), timeline, ANCHOR, cache)


class RatioTests(unittest.TestCase):
    def test_contingency_tables(self):
        infinite = (None, "infinite")
        missing = (None, "not_estimable")
        zero = (0.0, "finite")
        cases = [
            # Flagged amended/unchanged, unflagged amended/unchanged.
            ((1, 0, 0, 1), infinite, infinite, 0.5),
            ((1, 1, 0, 1), infinite, infinite, 0.666667),
            ((1, 0, 1, 1), (2.0, "finite"), infinite, 0.666667),
            ((0, 1, 1, 0), zero, zero, 1.0),
            ((0, 1, 1, 1), zero, zero, 1.0),
            ((1, 1, 1, 0), (0.5, "finite"), zero, 1.0),
            ((0, 1, 0, 1), missing, missing, 1.0),
            ((1, 0, 1, 0), (1.0, "finite"), missing, 1.0),
            ((0, 0, 1, 1), missing, missing, 1.0),
            ((1, 1, 0, 0), missing, missing, 1.0),
            ((0, 0, 0, 0), missing, missing, 1.0),
            ((2, 3, 1, 2), (1.2, "finite"), (1.333, "finite"), 0.714286),
            ((2, 1, 1, 1), (1.333, "finite"), (2.0, "finite"), 0.7),
        ]
        for table, rr, odds, p in cases:
            with self.subTest(table=table):
                for h in evaluate(*table)["horizons"].values():
                    self.assertEqual((h["relative_risk"], h["relative_risk_status"]), rr)
                    self.assertEqual((h["odds_ratio"], h["odds_ratio_status"]), odds)
                    self.assertEqual(h["fisher_p_one_sided"], p)

    def test_reports(self):
        cases = [
            ((1, 0, 1, 1), "**2.00×** | ∞"),
            ((2, 3, 1, 2), "**1.20×** | 1.33"),
            ((1, 0, 0, 1), "**∞** | ∞"),
            ((0, 1, 1, 1), "**0.00×** | 0.00"),
            ((1, 0, 1, 0), "**1.00×** | 不可估计"),
            ((0, 0, 1, 1), "**不可估计** | 不可估计"),
            ((2, 1, 1, 1), "**1.33×** | 2.00"),
        ]
        for table, display in cases:
            with self.subTest(table=table), TemporaryDirectory() as tmp:
                reports = Path(tmp) / "reports"
                reports.mkdir()
                anchor = evaluate(*table)
                stdout = io.StringIO()
                with (
                    patch.object(history, "ROOT", Path(tmp)),
                    patch.object(history, "ANCHORS", [ANCHOR]),
                    patch.object(history, "build_statute_commit_timeline", return_value={}),
                    patch.object(history, "evaluate_anchor", return_value=anchor),
                    patch.object(sys, "argv", ["backtest", "--mirror", tmp]),
                    redirect_stdout(stdout),
                ):
                    self.assertEqual(history.main(), 0)
                data = json.loads((reports / "legislative_predictive_power.json").read_text(encoding="utf-8"))
                json.dumps(data, allow_nan=False)
                self.assertEqual(data["anchors"], [anchor])
                self.assertEqual(json.loads(stdout.getvalue()), data)
                markdown = (reports / "legislative_predictive_power.md").read_text(encoding="utf-8")
                self.assertEqual(markdown.count(f"| {display} |"), 4)


if __name__ == "__main__":
    unittest.main()
