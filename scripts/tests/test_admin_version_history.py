"""Offline version-history invariants using temporary copies of the committed lock."""

from __future__ import annotations

from copy import deepcopy
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import admin_reg_catalog as arc  # noqa: E402


class AdminVersionHistoryTests(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.lock_path = Path(tmp.name) / "lock.json"
        self.lock = json.loads(arc.LOCK_PATH.read_bytes())
        instruments = self.lock["instruments"]
        self.single = next(i for i in instruments if len(i["versions"]) == 1)
        self.multi = next(i for i in instruments
                          if i["status"] == "in_force" and len(i["versions"]) >= 3)
        self.repeal = next(i for i in instruments
                           if any(v["kind"] == "repeal" for v in i["versions"]))

    def verify(self) -> dict:
        self.lock_path.write_bytes(arc.encode_json_bytes(self.lock))
        return arc.verify_committed_artifacts(lock_path=self.lock_path)

    def reject(self, inst: dict, location: str, field: str) -> None:
        with self.assertRaises(ValueError) as cm:
            self.verify()
        self.assertIn(f"{inst['path']} {location}", str(cm.exception))
        self.assertIn(field, str(cm.exception))

    def test_committed_copy(self) -> None:
        self.assertEqual(self.verify(), self.lock)

    def test_status_mismatches(self) -> None:
        repeal_idx = next(j for j, v in enumerate(self.repeal["versions"])
                          if v["kind"] == "repeal")
        cases = (
            (self.multi, 0, "in_force"),
            (self.multi, len(self.multi["versions"]) - 1, "amended"),
            (self.repeal, repeal_idx, "in_force"),
        )
        for inst, idx, bad in cases:
            with self.subTest(path=inst["path"], idx=idx), patch.dict(
                inst["versions"][idx], version_status=bad
            ):
                self.reject(inst, f"versions[{idx}]", "version_status")

    def test_count_and_list_structure(self) -> None:
        for field, values in (
            ("version_count", [True, 1.0, 0, "1", None]),
            ("versions", [None, {}, ""]),
        ):
            for bad in values:
                with self.subTest(field=field, bad=bad), patch.dict(self.single, {field: bad}):
                    self.reject(self.single, field, field)
            with patch.dict(self.single):
                del self.single[field]
                self.reject(self.single, field, field)

    def test_event_structure_and_fields(self) -> None:
        for bad in (None, [], "event"):
            with self.subTest(event=bad), patch.dict(self.single, versions=[bad]):
                self.reject(self.single, "versions[0]", "object")
        event = self.single["versions"][0]
        for field, values in (
            ("kind", [None, 0, [], "correction"]),
            ("commit", [None, 1, "a" * 39, "a" * 41, "A" * 40, "g" * 40, "a" * 40 + "\n"]),
            ("version_status", [None, [], "invalid"]),
        ):
            for bad in values:
                with self.subTest(field=field, bad=bad), patch.dict(event, {field: bad}):
                    self.reject(self.single, "versions[0]", field)
            with patch.dict(event):
                del event[field]
                self.reject(self.single, "versions[0]", field)

    def test_duplicate_commit(self) -> None:
        versions = self.multi["versions"]
        versions[1]["commit"] = versions[0]["commit"]
        self.reject(self.multi, "versions[1]", "duplicate commit")

    def test_cross_directory_commit(self) -> None:
        self.single["versions"][0]["commit"] = self.multi["versions"][0]["commit"]
        self.assertEqual(self.verify(), self.lock)

    def test_local_history_boundaries(self) -> None:
        inst = deepcopy(self.multi)
        versions = inst["versions"]
        versions[0].update(kind="repeal", version_status="repealed", author_date="9999-12-31")
        versions[1]["kind"] = ""
        versions[-1].update(kind="repeal", version_status="repealed")
        arc._verify_version_history(inst)
        arc._verify_version_history(dict(inst, versions=[], version_count=0))
