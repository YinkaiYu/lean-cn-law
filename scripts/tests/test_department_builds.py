"""Regression tests for the department build artifact checks."""

import sys
import unittest
from pathlib import Path
from tempfile import TemporaryDirectory

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from check_department_builds import check_department_artifacts  # noqa: E402


class DepartmentArtifactTests(unittest.TestCase):
    def setUp(self) -> None:
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.oleans = Path(directory.name) / ".lake/build/lib/lean"
        self.pilot = self._touch("CnLaw/Generated/Social/LaborContractLaw.olean")
        self._touch("CnLaw/Kernel/Basic.olean")

    def _touch(self, module: str) -> Path:
        artifact = self.oleans / module
        artifact.parent.mkdir(parents=True, exist_ok=True)
        artifact.touch()
        return artifact

    def test_accepts_pilot_and_shared_kernel(self) -> None:
        check_department_artifacts(self.oleans, "CnLawSocialLaw")

    def test_rejects_pilot_and_nonpilot_modules_from_other_departments(self) -> None:
        for module in (
            "CnLaw/Generated/Criminal/CriminalLawGeneral.olean",
            "CnLaw/Generated/Economic/IncomeTaxImpl.olean",
            "CnLaw/Generated/CivilCommercial/CompanyLaw/Part001.olean",
            "CnLaw/Generated/Administrative/AdministrativePenaltyLaw.olean",
            "CnLaw/Semantics/Procedural/LaborArbitration/AwardEffect.olean",
        ):
            artifact = self._touch(module)
            with self.subTest(module=module):
                with self.assertRaises(RuntimeError) as raised:
                    check_department_artifacts(self.oleans, "CnLawSocialLaw")
                self.assertEqual(str(raised.exception), f"CnLawSocialLaw: unexpected .olean at {Path(module)}")
            artifact.unlink()

    def test_allows_own_shards_and_shared_modules(self) -> None:
        self.pilot.unlink()
        for module in (
            "CnLaw/Generated/CivilCommercial/CivilCodeContracts.olean",
            "CnLaw/Generated/CivilCommercial/CivilCodeContracts/Part001.olean",
            "CnLaw/Semantics/Shared/ComparisonConditions.olean",
            "CnLaw/Generated/Social/LaborContractLaw.ilean",
        ):
            self._touch(module)
        check_department_artifacts(self.oleans, "CnLawCivilCommercialLaw")

    def test_rejects_foreign_shard_without_its_root(self) -> None:
        shard = Path("CnLaw/Generated/CivilCommercial/CivilCodeContracts/Part001.olean")
        artifact = self.oleans / shard
        artifact.parent.mkdir(parents=True)
        artifact.touch()

        with self.assertRaises(RuntimeError) as raised:
            check_department_artifacts(self.oleans, "CnLawSocialLaw")

        self.assertEqual(str(raised.exception), f"CnLawSocialLaw: unexpected .olean at {shard}")
