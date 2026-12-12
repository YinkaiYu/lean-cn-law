#!/usr/bin/env python3
"""Offline regression tests for commit-trailer ISO date parsing."""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import china_law_mirror as clm  # noqa: E402


CASES = (
    ("2024-02-29", "2024-02-29"),
    ("2000-02-29", "2000-02-29"),
    ("  2024-02-29  ", "2024-02-29"),
    ("2024-02-29（经核定）", "2024-02-29"),
    ("2024-02-29 (verified)", "2024-02-29"),
    ("2024-02-29\t原定2025-01-01", "2024-02-29"),
    ("2024-02-29施行", "2024-02-29"),
    ("2024-02-290", ""),
    ("12024-02-29", ""),
    ("2024-02-29０", ""),
    ("未知（原定2024-02-29）", ""),
    ("原定 2024-02-29", ""),
    ("2023-02-29", ""),
    ("1900-02-29", ""),
    ("2024-04-31", ""),
    ("2024-13-01", ""),
    ("2024-01-00", ""),
    ("0000-01-01", ""),
    ("2024-2-29", ""),
    ("2024-02-30（改为2024-02-29）", ""),
    ("2024-02-290（改为2024-02-29）", ""),
    ("未知", ""),
    ("", ""),
    (" \t ", ""),
)


class CommitTrailerDateTests(unittest.TestCase):
    def test_date_helper(self) -> None:
        for raw, expected in CASES:
            with self.subTest(raw=raw):
                self.assertEqual(clm._try_iso_date(raw), expected)

    def _check_trailer(self, trailer: str, field: str) -> None:
        for raw, expected in CASES:
            with self.subTest(trailer=trailer, raw=raw):
                result = clm.parse_commit_trailers(
                    f"测试条例\n\nKind: enactment\n{trailer}: {raw}\n"
                )
                self.assertEqual(result[field], expected)
                if field != "adopted":
                    self.assertEqual(result[field + "_raw"], raw.strip())
                self.assertEqual(result["subject"], "测试条例")
                self.assertEqual(result["kind"], "enactment")

    def test_promulgated(self) -> None:
        self._check_trailer("Promulgated", "promulgated")

    def test_in_force(self) -> None:
        self._check_trailer("In-force", "in_force")

    def test_adopted(self) -> None:
        self._check_trailer("Adopted", "adopted")

    def test_mixed_trailers_and_evidence(self) -> None:
        result = clm.parse_commit_trailers(
            "测试条例\n\n"
            "Promulgated:  2024-02-29（公布）  \n"
            "In-force: 未知（原定2024-02-29）\n"
            "Adopted: 2024-02-28\n"
            "In-force-evidence: 原始证据 2024-02-29\n"
            "Act-path: 法律/甲\nAct-path: 法律/乙\n"
        )
        self.assertEqual(result["promulgated"], "2024-02-29")
        self.assertEqual(result["promulgated_raw"], "2024-02-29（公布）")
        self.assertEqual(result["in_force"], "")
        self.assertEqual(result["in_force_raw"], "未知（原定2024-02-29）")
        self.assertEqual(result["adopted"], "2024-02-28")
        self.assertNotIn("adopted_raw", result)
        self.assertEqual(result["in_force_evidence"], "原始证据 2024-02-29")
        self.assertEqual(result["act_paths"], ["法律/甲", "法律/乙"])

    def test_missing_trailers_do_not_use_subject_date(self) -> None:
        result = clm.parse_commit_trailers("2024-02-29: 测试条例\n")
        for field in ("promulgated", "in_force", "adopted",
                      "promulgated_raw", "in_force_raw"):
            with self.subTest(field=field):
                self.assertEqual(result[field], "")


if __name__ == "__main__":
    unittest.main()
