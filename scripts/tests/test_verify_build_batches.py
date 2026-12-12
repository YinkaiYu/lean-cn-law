#!/usr/bin/env python3
"""Cross-platform tests for the Windows Lean build command budget."""

from __future__ import annotations

import subprocess
import sys
import unittest
from contextlib import ExitStack
from pathlib import Path, PureWindowsPath
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import verify  # noqa: E402


def command_units(cmd: list[str]) -> int:
    return len(subprocess.list2cmdline(cmd).encode("utf-16-le")) // 2 + 1


class BuildBatchTests(unittest.TestCase):
    def setUp(self) -> None:
        # Do not change the process-wide os.name (pathlib depends on it).
        stack = ExitStack()
        self.addCleanup(stack.close)
        self.platform = SimpleNamespace(name="nt")
        stack.enter_context(patch.object(verify, "os", self.platform))
        stack.enter_context(patch.object(verify, "ROOT", PureWindowsPath("C:/Example User/\U0001f600/repo")))
        self.run = stack.enter_context(patch.object(verify, "run_cmd"))

    def assert_batches(self, modules: list[str]) -> list[list[str]]:
        batches = []
        for call in self.run.call_args_list:
            cmd = call.args[0]
            self.assertLessEqual(command_units(cmd), 32767)
            targets = cmd[-1].split(" && lake build ", 1)[1].split()
            self.assertTrue(targets)
            self.assertEqual(cmd, verify.lean_cmd("lake build " + " ".join(targets)))
            batches.append(targets)
        self.assertEqual([target for batch in batches for target in batch], ["cnlaw-audit", *modules])
        return batches

    def test_long_inventory_preserves_every_explicit_target(self) -> None:
        modules = [f"CnLaw.Semantics.CivilCommercial.Contracts.Fixture_{i:04d}" for i in range(844)]
        modules.append("CnLaw.Orphan")
        original = modules.copy()
        self.assertGreater(command_units(verify.lean_cmd("lake build cnlaw-audit " + " ".join(modules))), 32767)
        verify.build_project_modules(modules)
        self.assertGreater(len(self.assert_batches(original)), 1)
        self.assertEqual(modules, original)

    def test_exact_limit_includes_wrapper_utf16_and_nul(self) -> None:
        prefix = verify.lean_cmd("lake build cnlaw-audit")
        serialized = subprocess.list2cmdline(prefix)
        self.assertIn('\\"/mnt/c/Example User/\U0001f600/repo\\"', serialized)
        self.assertEqual(command_units(prefix), len(serialized) + 2)
        target = "M" * (32767 - command_units(prefix) - 1)
        for module, expected in ((target, 1), (target + "M", 2)):
            with self.subTest(extra=len(module) - len(target)):
                self.run.reset_mock()
                verify.build_project_modules([module])
                self.assertEqual(len(self.assert_batches([module])), expected)
                if expected == 1:
                    self.assertEqual(command_units(self.run.call_args.args[0]), 32767)

    def test_single_target_limit_and_overflow(self) -> None:
        target = "M" * (32767 - command_units(verify.lean_cmd("lake build")) - 1)
        verify.build_project_modules([target])
        self.assertEqual(self.assert_batches([target]), [["cnlaw-audit"], [target]])
        self.assertEqual(command_units(self.run.call_args.args[0]), 32767)
        self.run.reset_mock()
        with self.assertRaisesRegex(RuntimeError, "Windows command-line limit"):
            verify.build_project_modules([target + "M"])
        self.run.assert_not_called()

    def test_empty_inventory(self) -> None:
        verify.build_project_modules([])
        self.assertEqual(self.assert_batches([]), [["cnlaw-audit"]])

    def test_failed_batch_stops_later_builds(self) -> None:
        modules = [letter * 17000 for letter in "ABC"]
        self.run.side_effect = ["", RuntimeError("batch failed")]
        with self.assertRaisesRegex(RuntimeError, "batch failed"):
            verify.build_project_modules(modules)
        self.assertEqual(self.run.call_count, 2)
        self.assertEqual(self.run.call_args_list[0].args[0], verify.lean_cmd("lake build cnlaw-audit " + modules[0]))
        self.assertEqual(self.run.call_args_list[1].args[0], verify.lean_cmd("lake build " + modules[1]))

    def test_non_windows_keeps_original_single_command(self) -> None:
        self.platform.name = "posix"
        for modules in ([], ["M" * 40000, "CnLaw.Orphan"]):
            with self.subTest(count=len(modules)):
                self.run.reset_mock()
                verify.build_project_modules(modules)
                self.run.assert_called_once_with(verify.lean_cmd("lake build cnlaw-audit " + " ".join(modules)))


if __name__ == "__main__":
    unittest.main()
