import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from replay_dispatch_capital import EVENT, LAW, OLD, replay


class DispatchCapitalTest(unittest.TestCase):
    def test_cutover(self):
        result = replay()
        self.assertEqual(result, replay())
        self.assertEqual(result["status"], "compared")
        self.assertEqual(result["inputs_fen"], [49999999, 50000000, 50000001, 199999999, 200000000, 200000001])
        old, new = result["rows"]
        self.assertEqual((old["date"], old["edition"], old["minimum_fen"]), ("2013-06-30", OLD, 50000000))
        self.assertEqual((new["date"], new["edition"], new["minimum_fen"]), ("2013-07-01", LAW, 200000000))
        self.assertEqual(old["meets_minimum"], [False, True, True, True, True, True])
        self.assertEqual(new["meets_minimum"], [False, False, False, False, True, True])

    def test_missing_or_changed_evidence(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            corpus = root / "corpus"
            corpus.mkdir()
            for name in ("manifest.json", "edition_events.json", OLD + ".md", LAW + ".md"):
                shutil.copyfile(ROOT / "corpus" / name, corpus / name)
            self.assertEqual(replay(root), replay())
            path = corpus / "edition_events.json"
            events = json.loads(path.read_text(encoding="utf-8"))
            event = next(e for e in events if e["event_id"] == EVENT)
            others = [c for c in event["changes"] if c["from"][0][1] != 57]
            for data in ([], [event, event], [dict(event, changes=others)],
                         [dict(event, effective="2012-12-28")], [dict(event, source_url="")]):
                path.write_text(json.dumps(data), encoding="utf-8")
                result = replay(root)
                self.assertEqual(result["status"], "insufficient")
                self.assertNotIn("rows", result)
            path.write_text(json.dumps(events), encoding="utf-8")
            (corpus / (OLD + ".md")).write_bytes(b"changed")
            self.assertEqual(replay(root)["status"], "insufficient")
            (corpus / (OLD + ".md")).unlink()
            self.assertEqual(replay(root)["status"], "insufficient")
