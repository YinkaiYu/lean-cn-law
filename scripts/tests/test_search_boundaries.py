import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
SCRIPT = HERE.parent / "search_boundaries.py"
FIXTURE = HERE / "fixtures/boundaries.json"
sys.path.insert(0, str(HERE.parent))
if importlib.util.find_spec("z3"):
    import search_boundaries as search


@unittest.skipUnless(importlib.util.find_spec("z3"), "install scripts/search-requirements.txt")
class BatchTest(unittest.TestCase):
    def setUp(self):
        self.rules = json.loads(FIXTURE.read_text(encoding="utf-8"))

    def test_repeatable_cli(self):
        command = [sys.executable, SCRIPT, "--batch", FIXTURE]
        output = subprocess.check_output(command)
        self.assertEqual(output, subprocess.check_output(command))
        rows = json.loads(output)
        self.assertEqual([r["index"] for r in rows], list(range(4)))
        self.assertEqual([r["input"] for r in rows], self.rules)
        self.assertEqual([r["status"] for r in rows],
                         ["counterexample", "counterexample", "no_counterexample", "insufficient"])
        self.assertEqual(rows[0]["witness"], {"members": 4, "attending": 3, "yes": 2})
        self.assertEqual(rows[1]["witness"], {"gross_fen": 3600000})

    def test_unknown_does_not_stop_batch(self):
        check = search.z3.Optimize.check
        calls = 0

        def incomplete(query):
            nonlocal calls
            calls += 1
            return search.z3.unknown if calls == 1 else check(query)

        with patch.object(search.z3.Optimize, "check", incomplete):
            rows = search.search_batch(self.rules)
        self.assertEqual([r["status"] for r in rows],
                         ["unknown", "counterexample", "no_counterexample", "insufficient"])

    def test_edition_checked_once_per_batch(self):
        vote, bonus = self.rules[:2]
        for failure in ({"side_effect": FileNotFoundError}, {"return_value": b"changed"}):
            with patch.object(Path, "read_bytes", **failure) as read:
                rows = search.search_batch([vote, vote, bonus])
                read.assert_called_once()
            self.assertEqual([r["status"] for r in rows],
                             ["insufficient", "insufficient", "counterexample"])
        with patch.object(Path, "read_bytes") as read:
            search.search_batch([dict(vote, unit=None)])
            read.assert_not_called()

    def test_invalid_material(self):
        vote, bonus = self.rules[:2]
        bad = [dict(vote, domain=[0, 3]), dict(bonus, domain=[1, 1]),
               dict(bonus, domain=[True, 2]), dict(vote, condition="other"),
               dict(bonus, source="other"), dict(vote, model="other"), None,
               {k: v for k, v in vote.items() if k != "condition"}]
        self.assertTrue(all(r["status"] == "insufficient" for r in search.search_batch(bad)))
        rows = search.search_batch([dict(vote, domain=[4, 4]), dict(vote, domain=[1, 3])])
        self.assertEqual([r["status"] for r in rows], ["counterexample", "no_counterexample"])

    def test_invalid_files(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "input.json"
            for data in ('[{"a":1,"a":2}]', '[0.5]', '[NaN]', '[]', '{}'):
                path.write_text(data, encoding="utf-8")
                result = subprocess.run([sys.executable, SCRIPT, "--batch", path], capture_output=True)
                self.assertEqual(result.returncode, 2)
                self.assertFalse(result.stdout)
