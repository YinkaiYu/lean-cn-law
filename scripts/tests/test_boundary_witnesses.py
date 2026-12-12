"""Independent integer checks for the original Z3 witness generators."""
from bisect import bisect_left
import unittest
from unittest.mock import patch

try:
    import z3
except ModuleNotFoundError as exc:
    if exc.name != "z3":
        raise
    z3 = None
else:
    from scripts import search_boundaries as search


# Notice 30 monthly table, expressed as annual upper bounds in fen.
LIMITS = (3_600_000, 14_400_000, 30_000_000, 42_000_000, 66_000_000, 96_000_000)
RATES = (3, 10, 20, 25, 30, 35, 45)


def net_fen(gross):
    bracket = bisect_left(LIMITS, gross)
    # Derive one month's quick deduction from successive marginal rate changes.
    deduction = sum(LIMITS[i] // 12 * (RATES[i + 1] - RATES[i]) // 100
                    for i in range(bracket))
    return gross - gross * RATES[bracket] // 100 + deduction


class BonusWitnessTests(unittest.TestCase):
    def assert_inversions(self, actual):
        # Within a bracket one extra fen increases tax by at most one fen.
        expected = [n for n in LIMITS if net_fen(n + 1) < net_fen(n)]
        self.assertEqual(len(expected), 6)
        self.assertEqual(actual, expected)

    def test_reject_incomplete_extra_and_duplicate_witnesses(self):
        points = list(LIMITS)
        self.assert_inversions(points)
        for bad in (points[:-1], [0] + points, points + points[-1:]):
            with self.subTest(witnesses=bad), self.assertRaises(AssertionError):
                self.assert_inversions(bad)

    @unittest.skipIf(z3 is None, "requires z3-solver")
    def test_all_adjacent_inversions(self):
        self.assert_inversions(search.bonus_witnesses())

    @unittest.skipIf(z3 is None, "requires z3-solver")
    def test_exact_net_at_transitions_and_inside_each_bracket(self):
        for limit in LIMITS:
            for gross in range(limit - 1, limit + 3):
                with self.subTest(gross=gross):
                    actual = z3.simplify(search.bonus_net(z3.IntVal(gross)))
                    self.assertEqual(actual.as_long(), net_fen(gross))
            self.assertLessEqual(net_fen(limit - 1), net_fen(limit))
            self.assertLessEqual(net_fen(limit + 1), net_fen(limit + 2))


@unittest.skipIf(z3 is None, "requires z3-solver")
class SearchTests(unittest.TestCase):
    def test_minimum_contested_vote(self):
        # Exhaust all smaller triples in lexicographic order, including ties.
        candidates = [
            (members, attending, yes)
            for members in range(1, 5)
            for attending in range(members + 1)
            for yes in range(attending)
            if attending >= (2 * members + 2) // 3
            and attending // 2 < yes <= members // 2
        ]
        self.assertEqual(candidates, [(4, 3, 2)])
        self.assertEqual(search.vote_witness(), candidates[0])

    def test_unknown_does_not_finish_partial_enumeration(self):
        solver = z3.Solver()
        check = solver.check

        def statuses():
            yield check()
            yield z3.unknown

        with (
            patch.object(z3, "Solver", return_value=solver),
            patch.object(solver, "check", side_effect=statuses()),
            patch.object(solver, "reason_unknown", return_value="interrupted"),
            self.assertRaisesRegex(RuntimeError, "interrupted"),
        ):
            search.bonus_witnesses()
