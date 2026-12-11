"""Tests for the deterministic documentation link audit."""

import hashlib
import io
import json
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import audit_doc_links as audit


CORPUS_TEXT = """<!-- INFO START
title: Synthetic
INFO END -->
第一章 总则

第一条 合成测试条文。

第二条 另一条合成测试条文。
"""


def write(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(text.encode("utf-8"))


class Fixture:
    """Build a throwaway repository tree with a valid manifest."""

    def __init__(self, base: Path):
        self.root = base
        corpus = "corpus/synthetic.md"
        write(base / corpus, CORPUS_TEXT)
        digest = hashlib.sha256((base / corpus).read_bytes()).hexdigest()
        manifest = {
            "schema_version": "0.1.0",
            "corpora": [
                {
                    "id": "synthetic",
                    "local_file": corpus,
                    "sha256": digest,
                    "norm_level": "nationalLaw",
                }
            ],
        }
        write(base / "corpus/manifest.json", json.dumps(manifest, ensure_ascii=False, indent=2) + "\n")
        for name in audit.ROOT_DOC_FILES:
            write(base / name, "# {}\n".format(name))

    def file(self, rel: str, text: str) -> Path:
        path = self.root / rel
        write(path, text)
        return path


class DocLinkAuditTest(unittest.TestCase):
    def setUp(self):
        self._tmp = TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        Fixture(self.root)

    def file(self, rel: str, text: str) -> Path:
        path = self.root / rel
        write(path, text)
        return path

    def run_cli(self, *args, root=None):
        out, err = io.StringIO(), io.StringIO()
        with redirect_stdout(out), redirect_stderr(err):
            code = audit.main(list(args), root=root or self.root)
        return code, out.getvalue(), err.getvalue()

    def json_report(self):
        """Run ``--json`` into a throwaway path and return the parsed report."""
        json_path = Path(self._tmp.name) / "doc-links-report.json"
        code, _, err = self.run_cli("--json", str(json_path))
        self.assertTrue(json_path.is_file(), err)
        return json.loads(json_path.read_text(encoding="utf-8")), code, err

    # -- good/bad links -----------------------------------------------------

    def test_good_links_pass(self):
        self.file("docs/target.md", "# 标题\n\n## 第二节 Section\n")
        self.file(
            "docs/source.md",
            "[同目录](target.md)\n"
            "[带锚点](target.md#第二节-section)\n"
            "[上级](../README.md)\n"
            "[自锚点](#本地标题)\n\n"
            "## 本地标题\n",
        )
        code, out, err = self.run_cli("--check")
        self.assertEqual(code, 0, err)
        self.assertIn("OK", out)
        self.assertEqual(err, "")

    def test_broken_file_fails_check(self):
        self.file("docs/source.md", "[不存在](missing.md)\n[目录外](../nope/x.md)\n")
        code, _, err = self.run_cli()
        self.assertEqual(code, 1)
        self.assertIn("FAILED", err)
        report, code, _ = self.json_report()
        self.assertEqual(code, 1)
        self.assertEqual(
            [(b["source"], b["line"], b["target"]) for b in report["broken_file"]],
            [
                ("docs/source.md", 1, "missing.md"),
                ("docs/source.md", 2, "../nope/x.md"),
            ],
        )

    def test_broken_anchor_fails_check(self):
        self.file("docs/target.md", "# 已有标题\n")
        self.file("docs/source.md", "[坏锚点](target.md#不存在)\n[好锚点](target.md#已有标题)\n")
        code, _, err = self.run_cli("--check")
        self.assertEqual(code, 1)
        self.assertIn("broken anchor", err)
        report, code, _ = self.json_report()
        self.assertEqual(code, 1)
        anchors = report["broken_anchor"]
        self.assertEqual(len(anchors), 1)
        self.assertEqual(anchors[0]["anchor"], "不存在")

    # -- parsing edge cases -------------------------------------------------

    def test_line_anchor_not_treated_as_heading(self):
        self.file("docs/data.txt", "a\nb\n")
        self.file("docs/source.md", "[行](data.txt#L2)\n")
        code, _, err = self.run_cli("--check")
        self.assertEqual(code, 0, err)
        report, _, _ = self.json_report()
        self.assertEqual(report["broken_anchor"], [])

    def test_duplicate_heading_slug_matches_github(self):
        self.file("docs/target.md", "# Same\n## Same\n")
        self.file("docs/source.md", "[二](target.md#same-1)\n")
        code, _, err = self.run_cli("--check")
        self.assertEqual(code, 0, err)
        report, _, _ = self.json_report()
        self.assertEqual(report["broken_anchor"], [])

    def test_code_blocks_and_inline_code_ignored(self):
        self.file(
            "docs/source.md",
            "```markdown\n[围栏](missing-in-fence.md)\n```\n"
            "~~~\n[波浪](missing-in-tilde.md)\n~~~\n"
            "行内 `[代码](missing-inline.md)` 链接。\n"
            "[真实](missing-real.md)\n",
        )
        code, _, err = self.run_cli("--check")
        self.assertEqual(code, 1)
        report, _, _ = self.json_report()
        self.assertEqual([b["target"] for b in report["broken_file"]], ["missing-real.md"])

    def test_external_links_skipped(self):
        self.file(
            "docs/source.md",
            "[https](https://example.com/x)\n"
            "[mail](mailto:a@example.com)\n"
            "[paseo](paseo://task/1)\n"
            "[tel](tel:+100)\n"
            "[data](data:text/plain,hi)\n",
        )
        code, _, err = self.run_cli("--check")
        self.assertEqual(code, 0, err)
        report, _, _ = self.json_report()
        self.assertEqual(report["broken_file"], [])
        self.assertEqual(
            [s["scheme"] for s in report["skipped_external"]],
            ["https", "mailto", "paseo", "tel", "data"],
        )

    # -- determinism and path shape -----------------------------------------

    def test_json_is_deterministic(self):
        self.file("docs/b.md", "[x](missing-b.md)\n")
        self.file("docs/a.md", "[y](missing-a.md)\n")
        first_path = self.root / "out1.json"
        second_path = self.root / "out2.json"
        self.run_cli("--json", str(first_path))
        self.run_cli("--json", str(second_path))
        first = first_path.read_bytes()
        second = second_path.read_bytes()
        self.assertEqual(first, second)
        self.assertTrue(first.endswith(b"\n"))
        self.assertNotIn(b"\r", first)
        self.assertNotIn(b"\\u", first)

    def test_out_of_root_path_is_relative_and_stable(self):
        self.file("docs/source.md", "[越界](../../outside-missing.md)\n")
        report, code, _ = self.json_report()
        self.assertEqual(code, 1)
        resolved = report["broken_file"][0]["resolved"]
        self.assertFalse(resolved.startswith("/"))
        self.assertEqual(resolved, "../outside-missing.md")

        other_tmp = TemporaryDirectory()
        self.addCleanup(other_tmp.cleanup)
        other_root = Path(other_tmp.name) / "nested" / "repo"
        Fixture(other_root)
        write(other_root / "docs/source.md", "[越界](../../outside-missing.md)\n")
        out = Path(other_tmp.name) / "report.json"
        other_code, _, err = self.run_cli("--json", str(out), root=other_root)
        self.assertEqual(other_code, 1, err)
        other_report = json.loads(out.read_text(encoding="utf-8"))
        self.assertEqual(other_report["broken_file"][0]["resolved"], resolved)

    # -- scope --------------------------------------------------------------

    def test_all_docs_pages_are_scanned(self):
        self.file("docs/defs-engine.md", "[absent](missing-zh.md)\n")
        self.file("docs/en/defs-engine.md", "[absent](missing-en.md)\n")
        code, _, err = self.run_cli("--check")
        self.assertEqual(code, 1)
        report, _, _ = self.json_report()
        sources = {b["source"] for b in report["broken_file"]}
        self.assertEqual(sources, {"docs/defs-engine.md", "docs/en/defs-engine.md"})

    def test_default_doc_files_include_every_page(self):
        self.file("docs/section-heading-index.md", "")
        self.file("docs/en/section-heading-index.md", "")
        self.file("docs/STATUS.md", "")
        self.file("docs/en/STATUS.md", "")
        names = [p.relative_to(self.root).as_posix() for p in audit.default_doc_files(self.root)]
        self.assertIn("docs/section-heading-index.md", names)
        self.assertIn("docs/en/section-heading-index.md", names)
        self.assertIn("docs/STATUS.md", names)
        self.assertIn("docs/en/STATUS.md", names)


class CorpusValidationTest(unittest.TestCase):
    def setUp(self):
        self._tmp = TemporaryDirectory()
        self.addCleanup(self._tmp.cleanup)
        self.root = Path(self._tmp.name)
        Fixture(self.root)

    def manifest(self):
        return json.loads((self.root / "corpus/manifest.json").read_text(encoding="utf-8"))

    def set_manifest(self, data):
        write(self.root / "corpus/manifest.json", json.dumps(data, ensure_ascii=False))

    def test_missing_field_fails(self):
        data = self.manifest()
        del data["corpora"][0]["sha256"]
        self.set_manifest(data)
        with self.assertRaisesRegex(audit.AuditError, "sha256"):
            audit.validate_corpus(self.root)

    def test_missing_file_fails(self):
        (self.root / "corpus/synthetic.md").unlink()
        with self.assertRaisesRegex(audit.AuditError, "missing file"):
            audit.validate_corpus(self.root)

    def test_checksum_mismatch_fails(self):
        write(self.root / "corpus/synthetic.md", CORPUS_TEXT + "\n篡改\n")
        with self.assertRaisesRegex(audit.AuditError, "sha256 mismatch"):
            audit.validate_corpus(self.root)

    def test_parse_failure_fails(self):
        bad = "not a statute at all\n"
        write(self.root / "corpus/synthetic.md", bad)
        digest = hashlib.sha256(bad.encode("utf-8")).hexdigest()
        data = self.manifest()
        data["corpora"][0]["sha256"] = digest
        self.set_manifest(data)
        with self.assertRaisesRegex(audit.AuditError, "parse failed"):
            audit.validate_corpus(self.root)

    def test_duplicate_id_fails(self):
        data = self.manifest()
        data["corpora"].append(dict(data["corpora"][0]))
        self.set_manifest(data)
        with self.assertRaisesRegex(audit.AuditError, "duplicate corpus id"):
            audit.validate_corpus(self.root)

    def test_valid_manifest_passes(self):
        result = audit.validate_corpus(self.root)
        self.assertEqual(result["current_corpora"], 1)


if __name__ == "__main__":
    unittest.main()
