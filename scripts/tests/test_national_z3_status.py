"""Regression tests for determinate Z3 query results."""

from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from functools import partial
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import national_z3_sweep as z3s  # noqa: E402

HAS_Z3 = importlib.util.find_spec("z3") is not None


@unittest.skipUnless(HAS_Z3, "install scripts/search-requirements.txt")
class Z3StatusTests(unittest.TestCase):
    def assert_unknown(self, query, solver_type, check_number, context):
        original_check = solver_type.check
        checked = []

        def check(solver, *args, **kwargs):
            checked.append(solver)
            if len(checked) == check_number:
                return z3s.z3.unknown
            return original_check(solver, *args, **kwargs)

        with patch.object(solver_type, "check", autospec=True, side_effect=check), patch.object(
            solver_type, "reason_unknown", autospec=True, return_value="injected timeout"
        ) as reason:
            with self.assertRaises(RuntimeError) as error:
                query()
            self.assertIn(f"Z3 unknown for {context}", str(error.exception))
            self.assertIn("injected timeout", str(error.exception))
            self.assertEqual(len(checked), check_number)
            reason.assert_called_once_with(checked[-1])

    def test_unknown_solver_queries(self):
        gap = partial(z3s.z3_solve_boundary_gap, Fraction(1, 2))
        overlap = partial(
            z3s.z3_solve_boundary_overlap, Fraction(4000), lo_val_at_thr=Fraction(3200), hi_val_at_thr=Fraction(3200),
            lo_modality="mandatory", hi_modality="mandatory",
        )
        ratio = partial(z3s.z3_solve_ratio_unsat, Fraction(1, 10), Fraction(1, 5), max_n=2)
        age = partial(z3s.z3_solve_age_overlap, 25, 65, 65)
        penalty = self.penalty
        cases = (
            (gap, 1, "boundary gap threshold=1/2"),
            (gap, 2, "boundary gap patch"),
            (overlap, 1, "boundary overlap threshold"),
            (overlap, 2, "boundary overlap continuity"),
            (overlap, 3, "boundary overlap patch"),
            (ratio, 2, "ratio n=2"),
            (ratio, 3, "ratio patch n=1"),
            (age, 1, "age overlap patch"),
            (penalty, 1, "penalty inversion patch"),
            (lambda: z3s.z3_solve_leadtime_unsat(60, 6), 2, "leadtime T=2"),
        )
        for query, number, context in cases:
            with self.subTest(context=context):
                self.assert_unknown(query, z3s.z3.Solver, number, context)

    @staticmethod
    def penalty():
        return z3s.z3_solve_penalty_inversion(
            mode="threshold_lt", threshold_fen=100, fix_lo_fen=200, fix_hi_fen=500,
            prop_lo=Fraction(1), prop_hi=Fraction(2),
        )

    def test_unknown_optimizer_queries(self):
        reconsideration = partial(z3s.z3_solve_reconsideration_clash, 30)
        cases = (
            (self.penalty, 1, "penalty inversion ceiling"),
            (self.penalty, 2, "penalty inversion floor"),
            (self.penalty, 3, "penalty inversion complete"),
            (lambda: z3s.z3_solve_age_overlap(25, 65, 65), 1, "age overlap ["),
            (reconsideration, 1, "reconsideration minimum"),
            (reconsideration, 2, "reconsideration maximum"),
            (lambda: z3s.z3_solve_deadline_order_clash(7, 10), 1, "deadline order"),
        )
        for query, number, context in cases:
            with self.subTest(context=context):
                self.assert_unknown(query, z3s.z3.Optimize, number, context)

    def test_unknown_inline_c2(self):
        paragraph = SimpleNamespace(para_no=1, text="超过准予注册的最低募集份额总额。", items=[])
        statute = SimpleNamespace(short_title="fixture", articles={58: SimpleNamespace(paragraphs=[paragraph])})
        loader = SimpleNamespace(load_live_300_complete=lambda mirror: [statute])
        index = {"fixture": {"law_id": "fixture", "effective_date": "2026-01-01"}}
        with patch.dict(sys.modules, {"build_national_skeleton": loader}), patch.object(
            z3s, "load_index_map", return_value=index
        ), patch.object(z3s, "load_semantic_audit_records", return_value=[]), patch.object(
            z3s, "load_catalog_stats", return_value={"numeric_catalog_article_keys": set()}
        ):
            self.assert_unknown(
                lambda: z3s.run_national_z3_sweep(ROOT), z3s.z3.Solver, 1, "C2 strict minimum fixture art58"
            )

    def test_known_status_checked_once(self):
        for status in (z3s.z3.sat, z3s.z3.unsat):
            with self.subTest(status=status):
                solver = z3s.z3.Solver()
                with patch.object(solver, "check", return_value=status) as check, patch.object(
                    solver, "reason_unknown"
                ) as reason:
                    self.assertEqual(z3s._checked_status(solver, "fixture"), status)
                    check.assert_called_once_with()
                    reason.assert_not_called()

    def test_maximum_unsat_is_explicit_error(self):
        original_check = z3s.z3.Optimize.check
        checked = []

        def check(opt):
            checked.append(opt)
            return original_check(opt) if len(checked) == 1 else z3s.z3.unsat

        with patch.object(z3s.z3.Optimize, "check", autospec=True, side_effect=check):
            with self.assertRaisesRegex(RuntimeError, "unexpected unsat for reconsideration maximum"):
                z3s.z3_solve_reconsideration_clash(30)
        self.assertEqual(len(checked), 2)

    def test_normal_and_optimized_reconsideration(self):
        expected = {"clash_sat": True, "min_conflict_day": 31, "max_conflict_day": 60, "conflict_window_days": 30}
        self.assertEqual(z3s.z3_solve_reconsideration_clash(30), expected)
        self.assertEqual(z3s.z3_solve_reconsideration_clash(60), {"clash_sat": False})
        result = subprocess.run(
            [sys.executable, "-B", "-O", "-c",
             "import json, national_z3_sweep as z; print(json.dumps(z.z3_solve_reconsideration_clash(30)))"],
            cwd=ROOT / "scripts", check=True, capture_output=True, text=True,
        )
        self.assertEqual(json.loads(result.stdout), expected)

    def test_normal_gap_and_unsat_age(self):
        self.assertEqual(
            z3s.z3_solve_boundary_gap(Fraction(1, 2)),
            {"gap_sat": True, "witness": "1/2", "patch_verified": True},
        )
        self.assertEqual(
            z3s.z3_solve_age_overlap(25, 64, 65),
            {"overlap_sat": False, "witness_age": None, "patch_verified": False},
        )


if __name__ == "__main__":
    unittest.main()
