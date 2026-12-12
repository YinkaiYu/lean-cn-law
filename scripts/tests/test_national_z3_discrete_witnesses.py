"""Independent offline arithmetic replay of committed class B/D witnesses."""
import json
import unittest
from fractions import Fraction
from math import ceil, floor
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
FINDINGS = ROOT / "results/national_300_z3/z3_findings.json"
B = "class_b_integer_ratio_unsat"
D = "class_d_age_period_limitation"
GAP = "unsat_domain_gap"
SAT = "sat_counterexample"
# kind -> (defect_class, z3_status, checker)
KINDS = {
    "integer-unsat": (B, GAP, "check_ratio"),
    "deadline-unsat": (D, GAP, "check_lead"),
    "age-boundary-overlap": (D, SAT, "check_age"),
    "period-limitation-clash": (D, SAT, "check_limitation"),
    "deadline-ordering-gap": (D, SAT, "check_order"),
}


class DiscreteWitnessTests(unittest.TestCase):
    def integer(self, value, name, minimum=0):
        self.assertIs(type(value), int, name)
        self.assertGreaterEqual(value, minimum, name)
        return value

    def numbers(self, value, name):
        self.assertIs(type(value), list, name)
        for item in value:
            self.integer(item, name)
        return value

    def fraction(self, value):
        self.assertIs(type(value), str)
        try:
            return Fraction(value)
        except (ValueError, ZeroDivisionError) as error:
            self.fail(f"Invalid rational {value!r}: {error}")

    def check_ratio(self, w):
        lo, hi = self.fraction(w["ratio_lo"]), self.fraction(w["ratio_hi"])
        self.assertTrue(0 <= lo <= hi)
        # For each n, check whether the inclusive interval contains an integer.
        bounds = {n: (ceil(lo * n), floor(hi * n)) for n in range(1, 21)}
        unsat = [n for n, (a, b) in bounds.items() if a > b]
        self.assertTrue(unsat, "not an integer gap")
        self.assertEqual(self.numbers(w["unsat_seats_n"], "unsat_seats_n"), unsat)
        first = next((n for n, (a, b) in bounds.items() if a <= b), None)
        n, d = w["smallest_solvable_n"], w["smallest_solvable_excess_d"]
        if first is None:
            self.assertIsNone(n)
            self.assertIsNone(d)
        else:
            self.assertEqual(self.integer(n, "smallest_solvable_n", 1), first)
            self.integer(d, "smallest_solvable_excess_d")
            self.assertTrue(lo * n <= d <= hi * n, "invalid excess d")
        # Replace the interval by d = 1 only for unsatisfiable n.
        patched = [(1, 1) if n in unsat else pair for n, pair in bounds.items()]
        self.assertIs(w["patch_all_sat_1_to_20"], all(a <= b for a, b in patched))

    def check_lead(self, w):
        cap = self.integer(w["cap_months"], "cap_months", 1)
        lead = self.integer(w["lead_months"], "lead_months", 1)
        # r >= 0 and r + lead <= T iff T >= lead. No allocation based on bounds.
        count = min(cap, lead - 1)
        self.assertGreater(count, 0, "not a lead-time gap")
        months = w["unsat_months"]
        self.assertIs(type(months), list)
        self.assertEqual(len(months), count, "incomplete unsat_months")
        for expected, month in enumerate(months, 1):
            self.assertEqual(self.integer(month, "unsat_months"), expected)

    def check_age(self, w):
        ages = self.numbers(w["eligibility_range"], "eligibility_range")
        self.assertEqual(len(ages), 2)
        lo, hi = ages
        dismissal = self.integer(w["dismissal_threshold"], "dismissal_threshold")
        first = max(lo, dismissal)
        self.assertLessEqual(first, hi, "empty age intersection")
        self.assertEqual(self.integer(w["overlap_age_years"], "overlap_age_years"), first)
        # Patched eligibility requires age < dismissal.
        self.assertIs(w["patch_disjoint_verified"], first > min(hi, dismissal - 1))

    def check_limitation(self, w):
        special = self.integer(w["special_law_days"], "special_law_days")
        general = self.integer(w["admin_reconsideration_law_days"], "general_days", 1)
        self.assertLess(special, general, "empty conflict window")
        for key, expected in (("min_conflict_day", special + 1),
                              ("max_conflict_day", general),
                              ("conflict_window_days", general - special)):
            self.assertEqual(self.integer(w[key], key, 1), expected, key)

    def check_order(self, w):
        submit = self.integer(w["submit_days"], "submit_days", 1)
        objection = self.integer(w["objection_days"], "objection_days", 1)
        self.assertLess(submit, objection, "empty objection window")
        self.assertIs(w["clash_sat"], True)
        self.assertEqual(self.integer(w["first_post_submit_objection_day"],
                                      "first_post_submit_objection_day", 1), submit + 1)

    def check_finding(self, row):
        kind, cls = row["kind"], row["defect_class"]
        if kind not in KINDS and cls not in (B, D):
            return None
        self.assertIn(kind, KINDS, "unknown B/D finding kind")
        expected_class, status, checker = KINDS[kind]
        self.assertEqual(cls, expected_class)
        self.assertEqual(row["family"], "logic")
        self.assertEqual(row["z3_status"], status)
        w = json.loads(row["z3_witness"])
        self.assertIs(type(w), dict)
        getattr(self, checker)(w)
        return kind

    def check_findings(self, rows):
        self.assertIs(type(rows), list)
        seen = set()
        for row in rows:
            self.assertIs(type(row), dict)
            try:
                kind = self.check_finding(row)
            except (AssertionError, KeyError, TypeError, ValueError) as error:
                self.fail(f"finding {row.get('id', '?')}: {error}")
            if kind is not None:
                seen.add(kind)
        self.assertEqual(seen, set(KINDS), "missing discrete witness kinds")

    def test_committed_findings(self):
        self.check_findings(json.loads(FINDINGS.read_text(encoding="utf-8"))["findings"])

    def row(self, kind, witness):
        cls, status, _ = KINDS[kind]
        return dict(kind=kind, defect_class=cls, z3_status=status, family="logic",
                    z3_witness=json.dumps(witness))

    def cases(self):
        return {
            "integer-unsat": dict(ratio_lo="1/10", ratio_hi="1/5", unsat_seats_n=[1, 2, 3, 4],
                                  smallest_solvable_n=5, smallest_solvable_excess_d=1,
                                  patch_all_sat_1_to_20=True),
            "deadline-unsat": dict(cap_months=60, lead_months=6, unsat_months=[1, 2, 3, 4, 5]),
            "age-boundary-overlap": dict(eligibility_range=[25, 65], dismissal_threshold=65,
                                         overlap_age_years=65, patch_disjoint_verified=True),
            "period-limitation-clash": dict(special_law_days=15, admin_reconsideration_law_days=60,
                                            min_conflict_day=16, max_conflict_day=60,
                                            conflict_window_days=45),
            "deadline-ordering-gap": dict(submit_days=7, objection_days=10, clash_sat=True,
                                          first_post_submit_objection_day=8),
        }

    def test_valid_boundaries(self):
        cases = self.cases()
        self.check_findings([self.row(k, w) for k, w in cases.items()])
        variants = [
            ("integer-unsat", dict(ratio_lo="1/21", ratio_hi="1/21", unsat_seats_n=list(range(1, 21)),
                                  smallest_solvable_n=None, smallest_solvable_excess_d=None)),
            ("integer-unsat", dict(ratio_lo="1/3", ratio_hi="1/3",
                                  unsat_seats_n=[n for n in range(1, 21) if n % 3],
                                  smallest_solvable_n=3)),
            ("integer-unsat", dict(ratio_lo="1/20", ratio_hi="1/20", unsat_seats_n=list(range(1, 20)),
                                  smallest_solvable_n=20)),
            ("deadline-unsat", dict(cap_months=10**100)),
            ("deadline-unsat", dict(cap_months=2, unsat_months=[1, 2])),
            ("deadline-unsat", dict(cap_months=1, lead_months=2, unsat_months=[1])),
            ("age-boundary-overlap", dict(dismissal_threshold=20, overlap_age_years=25)),
            ("age-boundary-overlap", dict(dismissal_threshold=60, overlap_age_years=60)),
            ("period-limitation-clash", dict(special_law_days=59, min_conflict_day=60,
                                            conflict_window_days=1)),
            ("deadline-ordering-gap", dict(objection_days=8)),
        ]
        for kind, changes in variants:
            with self.subTest(kind=kind, changes=changes):
                self.check_finding(self.row(kind, dict(cases[kind], **changes)))

    def test_corrupt_arithmetic(self):
        cases = self.cases()
        mutations = {
            "integer-unsat": [dict(unsat_seats_n=[1, 2, 3]), dict(unsat_seats_n=[1, 2, 3, 4, 6]),
                              dict(smallest_solvable_n=6), dict(smallest_solvable_excess_d=2),
                              dict(patch_all_sat_1_to_20=False), dict(ratio_lo="1/0"),
                              dict(ratio_hi="1/20"), dict(ratio_lo="0"),
                              dict(smallest_solvable_n=None), dict(smallest_solvable_excess_d=None)],
            "deadline-unsat": [dict(unsat_months=[1, 2, 3, 4]), dict(unsat_months=[1, 2, 3, 4, 6]),
                               dict(unsat_months=[1, 2, 3, 3, 5]), dict(cap_months=4),
                               dict(lead_months=1), dict(cap_months=10**100, lead_months=10**100)],
            "age-boundary-overlap": [dict(overlap_age_years=64), dict(dismissal_threshold=66),
                                     dict(eligibility_range=[66, 65]), dict(dismissal_threshold=60),
                                     dict(patch_disjoint_verified=False)],
            "period-limitation-clash": [dict(min_conflict_day=15), dict(max_conflict_day=59),
                                       dict(conflict_window_days=44), dict(special_law_days=60)],
            "deadline-ordering-gap": [dict(first_post_submit_objection_day=7),
                                      dict(first_post_submit_objection_day=9),
                                      dict(objection_days=7), dict(clash_sat=False)],
        }
        for kind, changes_list in mutations.items():
            for changes in changes_list:
                with self.subTest(kind=kind, changes=changes), self.assertRaises(AssertionError):
                    self.check_finding(self.row(kind, dict(cases[kind], **changes)))

    def test_strict_numeric_types(self):
        for kind, witness in self.cases().items():
            for key, value in witness.items():
                if type(value) is int:
                    invalid = [float(value), True]
                elif type(value) is list:
                    invalid = [[float(value[0]), *value[1:]], [True, *value[1:]]]
                elif type(value) is bool:
                    invalid = [1, 1.0]
                else:
                    continue
                for bad in invalid:
                    with self.subTest(kind=kind, key=key, bad=bad), self.assertRaises(AssertionError):
                        self.check_finding(self.row(kind, dict(witness, **{key: bad})))

    def test_category_mapping_and_coverage(self):
        rows = [self.row(k, w) for k, w in self.cases().items()]
        for row in rows:
            for changes in (dict(defect_class="other"), dict(kind="unknown"),
                            dict(defect_class=D if row["defect_class"] == B else B),
                            dict(z3_status="unknown"), dict(family="unknown")):
                with self.subTest(kind=row["kind"], changes=changes), self.assertRaises(AssertionError):
                    self.check_finding(dict(row, **changes))
        unrelated = dict(kind="future-kind", defect_class="future-class", z3_witness="invalid JSON")
        self.assertIsNone(self.check_finding(unrelated))
        self.check_findings(rows + [unrelated])
        for subset in ([], *(rows[:i] + rows[i + 1:] for i in range(len(rows)))):
            with self.assertRaises(AssertionError):
                self.check_findings(subset + [unrelated])
        with self.assertRaisesRegex(AssertionError, "finding sample-id:"):
            self.check_findings([dict(rows[0], id="sample-id", z3_witness="{}")])


if __name__ == "__main__":
    unittest.main()
