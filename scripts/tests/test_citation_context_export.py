#!/usr/bin/env python3
"""Tests for the deterministic citation-context export."""

from __future__ import annotations

import hashlib
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from io import StringIO
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import export_citation_contexts as exporter  # noqa: E402


def write_corpus(root: Path, name: str, text: str) -> tuple[str, str]:
    path = root / "corpus" / name
    path.parent.mkdir(parents=True, exist_ok=True)
    data = text.encode("utf-8")
    path.write_bytes(data)
    return f"corpus/{name}", hashlib.sha256(data).hexdigest()


def entry(corpus_id: str, local_file: str, sha256: str, title: str = "测试法", **extra) -> dict:
    row = {
        "id": corpus_id,
        "local_file": local_file,
        "title_zh": title,
        "sha256": sha256,
    }
    row.update(extra)
    return row


def write_manifest(root: Path, corpora: list, historical: list | None = None) -> Path:
    manifest = {"corpora": corpora}
    if historical:
        manifest["historical_editions"] = historical
    path = root / "corpus" / "manifest.json"
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(manifest, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    return path


SYNTHETIC = """# 测试法

<!-- INFO END -->

第一条 为了实施《中华人民共和国证券法》，制定本法。

第二条 本法未规定的事项，适用其他规定。
"""


class CitationContextExportTests(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)

    def tearDown(self) -> None:
        self.tmp.cleanup()

    def test_hit_and_miss(self) -> None:
        local_file, sha = write_corpus(self.root, "demo.md", SYNTHETIC)
        manifest = write_manifest(self.root, [entry("demo_law", local_file, sha)])
        report = exporter.build_report(manifest)
        self.assertEqual(report["totals"]["corpora_scanned"], 1)
        self.assertEqual(report["totals"]["citations"], 1)
        citation = report["citations"][0]
        self.assertEqual(citation["citing_law_id"], "demo_law")
        self.assertEqual(citation["citing_title_zh"], "测试法")
        self.assertEqual(citation["article"], "1")
        self.assertEqual(citation["paragraph"], 1)
        self.assertEqual(citation["line_no"], 5)
        self.assertEqual(citation["cited_title"], "中华人民共和国证券法")
        self.assertEqual(citation["context_before"], "第一条 为了实施")
        self.assertEqual(citation["context_after"], "，制定本法。")
        self.assertEqual(citation["source_file"], "corpus/demo.md")

    def test_context_is_truncated_to_forty_characters(self) -> None:
        prefix = "甲" * 60
        suffix = "乙" * 60
        text = (
            "# 测试法\n\n<!-- INFO END -->\n\n"
            f"第一条 {prefix}《中华人民共和国证券法》{suffix}\n"
        )
        local_file, sha = write_corpus(self.root, "demo.md", text)
        manifest = write_manifest(self.root, [entry("demo_law", local_file, sha)])
        citation = exporter.build_report(manifest)["citations"][0]
        self.assertEqual(citation["context_before"], "甲" * exporter.CONTEXT_CHARS)
        self.assertEqual(citation["context_after"], "乙" * exporter.CONTEXT_CHARS)

    def test_preamble_citation_has_no_article(self) -> None:
        text = (
            "# 测试法\n\n<!-- INFO END -->\n\n"
            "根据《中华人民共和国证券法》制定本规定。\n"
        )
        local_file, sha = write_corpus(self.root, "demo.md", text)
        manifest = write_manifest(self.root, [entry("demo_law", local_file, sha)])
        citation = exporter.build_report(manifest)["citations"][0]
        self.assertIsNone(citation["article"])
        self.assertIsNone(citation["paragraph"])

    def test_historical_editions_are_excluded(self) -> None:
        current_file, current_sha = write_corpus(self.root, "current.md", SYNTHETIC)
        historical_file, historical_sha = write_corpus(
            self.root,
            "old.md",
            "# 测试法（旧版）\n\n<!-- INFO END -->\n\n第一条 依据《历史版本法律》。\n",
        )
        manifest = write_manifest(
            self.root,
            [entry("demo_law", current_file, current_sha)],
            [entry("demo_law_old", historical_file, historical_sha, historical_edition_of="demo_law")],
        )
        report = exporter.build_report(manifest)
        titles = {citation["cited_title"] for citation in report["citations"]}
        self.assertIn("中华人民共和国证券法", titles)
        self.assertNotIn("历史版本法律", titles)
        self.assertEqual(report["totals"]["corpora_scanned"], 1)

    def test_historical_file_is_not_required_to_exist(self) -> None:
        current_file, current_sha = write_corpus(self.root, "current.md", SYNTHETIC)
        manifest = write_manifest(
            self.root,
            [entry("demo_law", current_file, current_sha)],
            [entry("demo_law_old", "corpus/missing-old.md", "0" * 64)],
        )
        report = exporter.build_report(manifest)
        self.assertEqual(report["totals"]["citations"], 1)

    def test_output_is_deterministic_and_sorted(self) -> None:
        first_file, first_sha = write_corpus(self.root, "b.md", SYNTHETIC)
        second_file, second_sha = write_corpus(
            self.root,
            "a.md",
            "# 另一法\n\n<!-- INFO END -->\n\n第一条 依据《中华人民共和国劳动法》。\n",
        )
        entries = [
            entry("b_law", first_file, first_sha),
            entry("a_law", second_file, second_sha, title="另一法"),
        ]
        forward = exporter.render_report(
            exporter.build_report(write_manifest(self.root, entries))
        )
        backward = exporter.render_report(
            exporter.build_report(write_manifest(self.root, list(reversed(entries))))
        )
        self.assertEqual(forward, backward)
        report = json.loads(forward)
        keys = [
            (c["citing_law_id"], c["article"], c["line_no"], c["cited_title"])
            for c in report["citations"]
        ]
        self.assertEqual(keys, sorted(keys, key=lambda k: (k[0], -1 if k[1] is None else int(k[1].split("_")[0]), k[2], k[3])))

    def test_check_mode(self) -> None:
        local_file, sha = write_corpus(self.root, "demo.md", SYNTHETIC)
        manifest = write_manifest(self.root, [entry("demo_law", local_file, sha)])
        report_path = self.root / "reports" / "citation_contexts.json"
        args = ["--manifest", str(manifest), "--report", str(report_path)]

        with redirect_stdout(StringIO()):
            self.assertEqual(exporter.main(args), 0)
        self.assertTrue(report_path.exists())
        self.assertTrue(report_path.read_bytes().endswith(b"\n"))

        with redirect_stdout(StringIO()):
            self.assertEqual(exporter.main(args + ["--check"]), 0)

        report_path.write_text(
            report_path.read_text(encoding="utf-8").replace("证券法", "证券法 "),
            encoding="utf-8",
        )
        with redirect_stderr(StringIO()):
            self.assertEqual(exporter.main(args + ["--check"]), 1)

        report_path.unlink()
        with redirect_stderr(StringIO()):
            self.assertEqual(exporter.main(args + ["--check"]), 1)

    def test_bad_manifest_json(self) -> None:
        manifest = self.root / "corpus" / "manifest.json"
        manifest.parent.mkdir(parents=True)
        manifest.write_text("{not json", encoding="utf-8")
        with self.assertRaises(exporter.ExportError):
            exporter.build_report(manifest)
        with redirect_stderr(StringIO()):
            self.assertEqual(exporter.main(["--manifest", str(manifest)]), 1)

    def test_missing_manifest_field(self) -> None:
        local_file, sha = write_corpus(self.root, "demo.md", SYNTHETIC)
        bad_entry = entry("demo_law", local_file, sha)
        del bad_entry["sha256"]
        manifest = write_manifest(self.root, [bad_entry])
        with self.assertRaisesRegex(exporter.ExportError, "sha256"):
            exporter.build_report(manifest)

    def test_missing_corpus_file(self) -> None:
        local_file, sha = write_corpus(self.root, "demo.md", SYNTHETIC)
        manifest = write_manifest(self.root, [entry("demo_law", local_file, sha)])
        (self.root / local_file).unlink()
        with self.assertRaisesRegex(exporter.ExportError, "Missing corpus file"):
            exporter.build_report(manifest)

    def test_sha256_mismatch(self) -> None:
        local_file, sha = write_corpus(self.root, "demo.md", SYNTHETIC)
        manifest = write_manifest(self.root, [entry("demo_law", local_file, sha)])
        (self.root / local_file).write_text(SYNTHETIC + "\n", encoding="utf-8")
        with self.assertRaisesRegex(exporter.ExportError, "sha256 mismatch"):
            exporter.build_report(manifest)
        with redirect_stderr(StringIO()):
            self.assertEqual(exporter.main(["--manifest", str(manifest)]), 1)

    def test_parse_failure(self) -> None:
        local_file, sha = write_corpus(
            self.root, "reply.md", "没有元数据标记的批复正文。\n"
        )
        manifest = write_manifest(
            self.root, [entry("reply", local_file, sha, format="unnumbered_reply")]
        )
        with self.assertRaisesRegex(exporter.ExportError, "Failed to parse"):
            exporter.build_report(manifest)

    def test_real_corpus_includes_securities_law(self) -> None:
        report = exporter.build_report(exporter.DEFAULT_MANIFEST)
        titles = {citation["cited_title"] for citation in report["citations"]}
        self.assertIn("中华人民共和国证券法", titles)
        manifest = json.loads(
            exporter.DEFAULT_MANIFEST.read_text(encoding="utf-8")
        )
        self.assertEqual(
            report["totals"]["corpora_scanned"], len(manifest["corpora"])
        )
        self.assertGreater(report["totals"]["citations"], 0)


if __name__ == "__main__":
    unittest.main()
