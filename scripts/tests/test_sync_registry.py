"""Unit tests for scripts/sync_registry.py."""

from __future__ import annotations

import json
import pathlib
import sys
import tempfile
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import sync_registry  # noqa: E402


class SyncRegistryTests(unittest.TestCase):
    def test_discover_cnlaw_modules_excludes_axiom_audit_and_part_shards(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            base = pathlib.Path(tmp)
            for rel in (
                "CnLaw/Kernel/Basic.lean",
                "CnLaw/Kernel/Norm.lean",
                "CnLaw/Generated/CompanyLaw.lean",
                "CnLaw/Generated/CompanyLaw/Part001.lean",
                "CnLaw/CivilCode.lean",
                "CnLaw/Semantics/Bankruptcy.lean",
                "CnLaw/AxiomAudit.lean",
            ):
                p = base / rel
                p.parent.mkdir(parents=True, exist_ok=True)
                p.write_text("-- stub\n", encoding="utf-8")

            mods = sync_registry.discover_cnlaw_modules(base)
            self.assertEqual(
                mods,
                [
                    "CnLaw.Kernel.Basic",
                    "CnLaw.Kernel.Norm",
                    "CnLaw.Generated.CompanyLaw",
                    "CnLaw.CivilCode",
                    "CnLaw.Semantics.Bankruptcy",
                ],
            )

    def test_replace_marker_block_is_idempotent(self) -> None:
        doc = "Intro\n<!-- status:start -->\nold\n<!-- status:end -->\nOutro\n"
        out1 = sync_registry.replace_marker_block(
            doc, sync_registry.STATUS_START, sync_registry.STATUS_END, "new table", "test.md"
        )
        out2 = sync_registry.replace_marker_block(
            out1, sync_registry.STATUS_START, sync_registry.STATUS_END, "new table", "test.md"
        )
        self.assertEqual(out1, out2)
        self.assertIn("new table", out1)
        self.assertNotIn("old", out1)

    def test_historical_refs_use_located_audit_total(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            root = pathlib.Path(tmp)
            for rel in ("corpus/manifest.json", "results/summary.json", "CnLaw/AxiomAudit.lean"):
                path = root / rel
                path.parent.mkdir()
                path.write_text("{}" if path.suffix == ".json" else "", encoding="utf-8")
            audit = root / "reports" / "skeleton_audit.json"
            audit.parent.mkdir()
            for count in (0, 3):
                with self.subTest(count=count):
                    totals = {"located_historical_refs": count, "resolved_refs": 8, "external_refs": 1}
                    audit.write_text(json.dumps({"totals": totals}), encoding="utf-8")
                    metrics = sync_registry.collect_live_metrics(root)
                    self.assertEqual(metrics["historical_refs"], count)

    def test_live_repository_metrics_parse_cleanly(self) -> None:
        metrics = sync_registry.collect_live_metrics(ROOT)
        self.assertGreaterEqual(metrics["corpora_count"], 70)
        self.assertGreaterEqual(metrics["distinct_national_laws"], 15)
        self.assertGreaterEqual(metrics["numbered_articles"], 3500)
        self.assertGreaterEqual(metrics["audited_theorems"], 1700)
        self.assertEqual(sync_registry.render_progress_bar(1.0), "██████████")
        self.assertEqual(sync_registry.render_progress_bar(0.0), "░░░░░░░░░░")
        self.assertEqual(sync_registry.render_progress_bar(0.03), "█░░░░░░░░░")
        zh_block = sync_registry.render_readme_summary_zh(metrics)
        en_block = sync_registry.render_readme_summary_en(metrics)
        self.assertIn("全国法律体系全网体检", zh_block)
        self.assertIn("漏洞发现与法学复核", zh_block)
        self.assertIn("National Statute System Audit", en_block)
        self.assertIn("Findings & Legal Review", en_block)


if __name__ == "__main__":
    unittest.main()
