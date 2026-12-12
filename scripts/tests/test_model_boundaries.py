import importlib.util
import io
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
if importlib.util.find_spec("z3"):
    import search_model_boundaries as batch


@unittest.skipUnless(importlib.util.find_spec("z3"), "install scripts/search-requirements.txt")
class ModelBoundaries(unittest.TestCase):
    def setUp(self):
        self.rows = list(batch.cases())

    def test_bonus(self):
        full, limited, combined = self.rows[:3]
        self.assertEqual([r["status"] for r in self.rows[:3]], ["sat", "unsat", "inapplicable"])
        self.assertEqual(limited["domain"], [0, 3600000])
        self.assertEqual([b["center"] for b in full["boundaries"]],
                         [3600000, 14400000, 30000000, 42000000, 66000000, 96000000])
        for b in full["boundaries"]:
            left, center, right = b["points"]
            self.assertLessEqual(left["netFen"], center["netFen"])
            self.assertLess(right["netFen"], center["netFen"])
        self.assertFalse(list(batch.claims(combined)))

    def test_fine_and_ratio(self):
        fine, *_, ratio = self.rows[3:8]
        self.assertEqual([[(p["fineFen"], p["inBand"]) for p in b["points"]]
                          for b in fine["boundaries"]],
                         [[(201, False), (202, True), (203, True)],
                          [(504, True), (505, True), (506, False)]])
        self.assertEqual([(p["ratio"], p["result"]) for p in ratio["boundaries"][0]["points"]],
                         [("1/19", "withinCap"), ("2/20", "withinCap"), ("3/21", "aboveCap")])
        self.assertEqual([r["status"] for r in self.rows[4:7]],
                         ["inapplicable", "inapplicable", "unknown"])
        self.assertEqual([r["status"] for r in self.rows[8:12]],
                         ["inapplicable", "inapplicable", "unknown", "unknown"])

    def test_time(self):
        rows = self.rows[12:-2]
        self.assertEqual([r["statutoryYears"] for r in rows], [2, 2, 2, 5, 2])
        self.assertEqual([r["boundaries"][0]["center"] for r in rows],
                         [740, 740, 740, 1835, 830])
        for r in rows:
            self.assertEqual([p["inTime"] for p in r["boundaries"][0]["points"]],
                             [True, True, False])
        self.assertTrue(all(r["status"] == "inapplicable" for r in self.rows[-2:]))

    def test_incomplete_search_isolated(self):
        with patch.object(batch, "solve", side_effect=RuntimeError("unfinished")) as solve:
            rows = list(batch.cases())
        self.assertEqual(solve.call_count, 9)
        self.assertEqual(rows[1]["status"], "unknown")
        self.assertEqual(rows[-1]["status"], "inapplicable")

    @patch("sys.stderr", new_callable=io.StringIO)
    def test_replay_failure(self, errors):
        with patch.object(subprocess, "run", side_effect=subprocess.CalledProcessError(1, "lean")) as run:
            self.assertFalse(batch.replay(self.rows))
        self.assertIn("lean", errors.getvalue())
        source = run.call_args.kwargs["input"]
        for name in ("IncomeTax.bonusSeparateNetFen", "SocialInsuranceFundFraud.assess",
                     "o.inFineBand", "LaborDispatchRatio.assess",
                     "AdministrativePenaltyLimitation.limitationVerdictContinuous"):
            self.assertIn(name, source)
        self.assertEqual({r["lean"] for r in self.rows}, {"pending", "not_run"})
