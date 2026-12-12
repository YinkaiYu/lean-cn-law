"""Offline consumer tests: synthetic law text is explicitly marked as a fixture.

Optional real acceptance (no generation/import from PR #1012 here):
NORM_REVIEW_GAPS=/path/gaps.json NORM_REVIEW_MIRROR=/path/china-law \
python -B -m unittest discover -s scripts/tests -p test_national_norm_review.py -v
"""

from collections import Counter
import copy
from hashlib import sha256
import json
import os
from pathlib import Path
import random
import shutil
import subprocess
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from national_norm_review import ROOT, ReviewError, build_packet, read_json
from statute_catalog import read_decision, read_instrument


SCRIPT = ROOT / "scripts/national_norm_review.py"


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


class NormReviewTest(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.mirror = self.root / "mirror"
        self.mirror.mkdir()
        self.git("init", "-q")
        self.git("config", "user.name", "Synthetic fixture")
        self.git("config", "user.email", "fixture@example.invalid")
        self.paths = ["法律/人工规则", "决定/2020/人工决定.md", "法律/人工全文"]
        self.write("法律/人工规则/README.md", "# 人工规则\n(the last from 2020-01-01)\n")
        self.article_three = ("# 第三条\n\n  首款（人工夹具）。  \n\n"
                              "第二款（人工夹具）：\n（一）第一项。\n1.第一子项。\n（二）第二项。\n\n"
                              "尾款（人工夹具）。\n")
        self.write("法律/人工规则/第003条.md", self.article_three)
        self.write("法律/人工规则/第003条之一.md", "# 第三条之一\n\n增设条（人工夹具）。\n")
        self.write("法律/人工规则/第010条.md", "第十条 首款（人工夹具）。\n\n尾款（人工夹具）。\n")
        self.write("决定/2020/人工决定.md", '---\ntitle: "人工决定"\nin_force: "2020-01-01"\n---\n'
                   "# 人工合成决定\n\n第一段（人工夹具）。\n\n第二段（人工夹具）。\n")
        self.write("法律/人工全文/README.md", "# 人工全文\n(the last from 2020-01-01)\n")
        self.write("法律/人工全文/全文.md", "# 人工合成全文\n\n第一段（人工夹具）。\n\n第二段（人工夹具）。\n")
        self.commit_sources()
        self.catalog = {"commit": self.head, "instruments": self.inventory()}
        self.index = {
            "pinned_mirror_commit": self.head, "as_of_date": "2026-12-12",
            "totals": {"live_statutes": 3, "articles_and_bodies": 5, "paragraphs": 10},
            "statutes": [self.law("a", self.paths[0], "人工规则", 3, 6, False),
                         self.law("b", self.paths[1], "人工决定", 1, 2, True),
                         self.law("c", self.paths[2], "人工全文", 1, 2, True)],
        }
        self.report = {
            "pinned_mirror_commit": self.head, "as_of_date": "2026-12-12",
            "totals": {"statutes": 3, "units": 5, "empty_units": 0, "paragraphs": 10,
                       "items": 3, "norms": 4, "whole_units": 3, "whole_paragraphs": 5,
                       "partial_units": 2, "partial_paragraphs": 2, "missing_paragraphs": 7},
            "gaps": [self.gap("a", 3, 0, 2, "partial", "法律/人工规则/第003条.md", 1),
                     self.gap("a", 3, 1, 1, "whole", "法律/人工规则/第003条之一.md", 1),
                     self.gap("a", 10, 0, 1, "whole", "法律/人工规则/第010条.md", 1),
                     self.gap("a", 10, 0, 2, "whole", "法律/人工规则/第010条.md", 1),
                     self.gap("b", 0, 0, 2, "partial", "决定/2020/人工决定.md", 7),
                     self.gap("c", 0, 0, 1, "whole", "法律/人工全文/全文.md", 3),
                     self.gap("c", 0, 0, 2, "whole", "法律/人工全文/全文.md", 3)],
        }

    def git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.mirror), *args], stderr=subprocess.PIPE).decode().strip()

    def write(self, relative, text):
        path = self.mirror / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(text.encode("utf-8"))

    def commit_sources(self):
        # All paths belong to this temporary synthetic fixture; never stage a repository-wide glob.
        files = sorted(p.relative_to(self.mirror).as_posix() for base in ("法律", "决定")
                       for p in (self.mirror / base).rglob("*") if p.is_file())
        self.git("add", "--", *files)
        self.git("commit", "-qm", "Synthetic source fixture")
        self.head = self.git("rev-parse", "HEAD")

    def inventory(self):
        rows = []
        for relative in self.paths:
            path = self.mirror / relative
            rows.append(read_decision(self.mirror, path) if path.is_file() else
                        read_instrument(self.mirror, path, sorted(path.iterdir())))
        return rows

    def law(self, law_id, path, title, articles, paragraphs, body):
        source = next(s for s in self.catalog["instruments"] if s["path"] == path)
        return {"law_id": law_id, "title_zh": title, "short_title": title, "mirror_path": path,
                "sha256": source["sha256"], "effective_date": "2020-01-01", "article_count": articles,
                "paragraph_count": paragraphs, "is_unnumbered_body": body}

    def gap(self, law_id, article, suffix, paragraph, kind, source, line):
        title = next(s["title_zh"] for s in self.index["statutes"] if s["law_id"] == law_id)
        return {"law_id": law_id, "title_zh": title,
                "section_id": f"{law_id}#" + (f"art{article}" + (f"_{suffix}" if suffix else "") if article else "body"),
                "article": article, "suffix": suffix, "paragraph": paragraph,
                "kind": kind, "source": source, "unit_line": line}

    def refresh_pins(self):
        self.commit_sources()
        self.report["pinned_mirror_commit"] = self.index["pinned_mirror_commit"] = self.catalog["commit"] = self.head
        self.catalog["instruments"] = self.inventory()
        for law in self.index["statutes"]:
            law["sha256"] = next(s["sha256"] for s in self.catalog["instruments"] if s["path"] == law["mirror_path"])

    def cli(self, report=None, index=None, catalog=None, raw=None):
        paths = {"gaps": self.report if report is None else report,
                 "index": self.index if index is None else index,
                 "catalog": self.catalog if catalog is None else catalog}
        for name, value in paths.items():
            (self.root / f"{name}.json").write_bytes(raw if name == "gaps" and raw is not None else encoded(value))
        return subprocess.run([sys.executable, "-B", str(SCRIPT), str(self.root / "gaps.json"),
                               "--mirror", str(self.mirror), "--index", str(self.root / "index.json"),
                               "--mirror-catalog", str(self.root / "catalog.json")], capture_output=True)

    def packet(self):
        result = self.cli()
        self.assertEqual(result.returncode, 0, result.stderr.decode())
        self.assertEqual(result.stderr, b"")
        return json.loads(result.stdout)

    def assert_rejected(self, code, **kwargs):
        result = self.cli(**kwargs)
        self.assertEqual(result.returncode, 2, result.stderr.decode())
        self.assertEqual(result.stdout, b"", "must not publish a partial review packet")
        self.assertIn(f"[{code}]", result.stderr.decode())
        self.assertNotIn("Traceback", result.stderr.decode())

    def test_exact_paragraph_items_context_provenance_and_blank_review(self):
        packet = self.packet()
        self.assertEqual(packet["task_count"], len(self.report["gaps"]))
        row = packet["tasks"][0]
        self.assertEqual(row["task_id"], "a#art3/p2")
        self.assertEqual(row["source"]["unit_line"], 1)
        self.assertEqual((row["source"]["start_line"], row["source"]["end_line"]), (5, 8))
        self.assertEqual(row["paragraph_text"], "第二款（人工夹具）：\n（一）第一项。\n1.第一子项。\n（二）第二项。")
        self.assertEqual(row["source_excerpt"], "".join(self.article_three.splitlines(keepends=True)[4:8]))
        self.assertEqual(row["context"]["source_text"], self.article_three)
        self.assertEqual([p["paragraph"] for p in row["context"]["paragraphs"]], [1, 2, 3])
        self.assertEqual(row["source"]["file_sha256"], sha256(self.article_three.encode()).hexdigest())
        self.assertIn(self.head, row["source"]["mirror_url"])
        self.assertTrue(row["source"]["mirror_url"].endswith("#L5-L8"))
        for task in packet["tasks"]:
            self.assertEqual(task["review"], {"status": "unreviewed", "decision": None, "reason": "", "reviewer": "", "reviewed_at": ""})

    def test_first_paragraph_on_heading_suffix_and_two_unnumbered_layouts(self):
        rows = {r["task_id"]: r for r in self.packet()["tasks"]}
        self.assertEqual(rows["a#art10/p1"]["paragraph_text"], "首款（人工夹具）。")
        self.assertEqual(rows["a#art10/p1"]["source_excerpt"], "第十条 首款（人工夹具）。\n")
        self.assertEqual(rows["a#art3_1/p1"]["suffix"], 1)
        self.assertEqual(rows["b#body/p2"]["source"]["start_line"], 9)
        self.assertEqual(rows["c#body/p2"]["source"]["start_line"], 5)

    def test_numeric_order_reversed_rows_and_repeated_cli_are_byte_identical(self):
        original = self.cli()
        self.assertEqual(original.returncode, 0, original.stderr)
        self.assertEqual(original.stdout, self.cli().stdout)
        reversed_report = copy.deepcopy(self.report)
        reversed_report["gaps"].reverse()
        self.assertEqual(original.stdout, self.cli(report=reversed_report).stdout)
        reversed_index = copy.deepcopy(self.index)
        reversed_index["statutes"].reverse()
        reversed_catalog = copy.deepcopy(self.catalog)
        reversed_catalog["instruments"].reverse()
        self.assertEqual(original.stdout, self.cli(report=reversed_report, index=reversed_index, catalog=reversed_catalog).stdout)
        random.Random(1497).shuffle(reversed_report["gaps"])
        self.assertEqual(original.stdout, self.cli(report=reversed_report).stdout)
        positions = [(r["law_id"], r["article"], r["suffix"], r["paragraph"]) for r in json.loads(original.stdout)["tasks"]]
        self.assertEqual(positions, sorted(positions))
        self.assertLess(positions.index(("a", 3, 1, 1)), positions.index(("a", 10, 0, 1)))

    def test_duplicate_rows_and_conflicting_group_metadata_are_rejected(self):
        doc = copy.deepcopy(self.report)
        doc["gaps"].append(copy.deepcopy(doc["gaps"][0]))
        self.assert_rejected("duplicate_input", report=doc)
        for key, value in (("kind", "partial"), ("unit_line", 2), ("source", "法律/人工规则/第003条.md")):
            with self.subTest(key=key):
                doc = copy.deepcopy(self.report)
                doc["gaps"][3][key] = value
                self.assert_rejected("ambiguous_input", report=doc)

    def test_truncated_json_duplicate_keys_and_invalid_constants_are_rejected(self):
        self.assert_rejected("invalid_json", raw=encoded(self.report)[:-5])
        self.assert_rejected("duplicate_input", raw=b'{"gaps":[],"gaps":[]}')
        self.assert_rejected("invalid_input", raw=b'{"gaps": NaN}')
        self.assert_rejected("invalid_json", raw=b'\xef\xbb\xbf{}')
        self.assert_rejected("invalid_json", raw=b'\xff')

    def test_missing_fields_and_wrong_container_types_are_explicit(self):
        for field in ("totals", "gaps", "as_of_date", "pinned_mirror_commit"):
            doc = copy.deepcopy(self.report)
            del doc[field]
            with self.subTest(field=field):
                self.assert_rejected("incomplete_input", report=doc)
        for value in (None, {}, "gaps"):
            doc = copy.deepcopy(self.report)
            doc["gaps"] = value
            self.assert_rejected("invalid_input", report=doc)
        doc = copy.deepcopy(self.report)
        doc["gaps"][0] = None
        self.assert_rejected("invalid_input", report=doc)

    def test_boolean_negative_fractional_and_text_positions_are_not_integers(self):
        for field in ("article", "suffix", "paragraph", "unit_line"):
            for value in (True, -1, 1.5, "2"):
                with self.subTest(field=field, value=value):
                    doc = copy.deepcopy(self.report)
                    doc["gaps"][0][field] = value
                    self.assert_rejected("invalid_input", report=doc)
        for field in ("paragraph", "unit_line"):
            doc = copy.deepcopy(self.report)
            doc["gaps"][0][field] = 0
            self.assert_rejected("invalid_input", report=doc)

    def test_total_truncation_and_each_declared_total_are_checked(self):
        doc = copy.deepcopy(self.report)
        doc["gaps"].pop()
        self.assert_rejected("count_mismatch", report=doc)
        for key in self.report["totals"]:
            if key == "norms":
                value = self.report["totals"]["items"] - 1
            elif key == "empty_units":
                value = self.report["totals"]["units"]
            else:
                value = self.report["totals"][key] + 1
            doc = copy.deepcopy(self.report)
            doc["totals"][key] = value
            with self.subTest(key=key):
                self.assert_rejected("count_mismatch", report=doc)

    def test_whole_cannot_be_truncated_even_with_adjusted_totals(self):
        doc = copy.deepcopy(self.report)
        doc["gaps"].pop(3)
        doc["totals"]["whole_paragraphs"] -= 1
        doc["totals"]["missing_paragraphs"] -= 1
        doc["totals"]["items"] += 1
        self.assert_rejected("kind_mismatch", report=doc)

    def test_partial_cannot_list_all_siblings(self):
        doc = copy.deepcopy(self.report)
        for row in doc["gaps"]:
            if row["law_id"] == "c":
                row["kind"] = "partial"
        doc["totals"]["whole_units"] -= 1
        doc["totals"]["partial_units"] += 1
        doc["totals"]["whole_paragraphs"] -= 2
        doc["totals"]["partial_paragraphs"] += 2
        self.assert_rejected("kind_mismatch", report=doc)

    def test_title_identity_article_source_and_line_mismatches(self):
        cases = [("title_zh", "另一版", "version_mismatch"),
                 ("law_id", "missing", "position_mismatch"),
                 ("section_id", "a#art4", "position_mismatch"),
                 ("paragraph", 99, "position_mismatch"),
                 ("unit_line", 5, "position_mismatch"),
                 ("source", "法律/人工规则/第010条.md", "position_mismatch"),
                 ("source", "法律/其他/第003条.md", "position_mismatch"),
                 ("kind", "unknown", "invalid_input")]
        for field, value, code in cases:
            doc = copy.deepcopy(self.report)
            doc["gaps"][0][field] = value
            with self.subTest(field=field, value=value):
                self.assert_rejected(code, report=doc)
        doc = copy.deepcopy(self.report)
        doc["gaps"][0].update(article=99, section_id="a#art99")
        self.assert_rejected("position_mismatch", report=doc)

    def test_cross_version_commit_and_date_mismatch(self):
        doc = copy.deepcopy(self.report)
        doc["pinned_mirror_commit"] = "f" * 40
        self.assert_rejected("version_mismatch", report=doc)
        doc = copy.deepcopy(self.report)
        doc["as_of_date"] = "2026-12-11"
        self.assert_rejected("version_mismatch", report=doc)
        doc["as_of_date"] = "2026-02-30"
        self.assert_rejected("invalid_input", report=doc)
        self.report["pinned_mirror_commit"] = self.index["pinned_mirror_commit"] = self.catalog["commit"] = "f" * 40
        self.assert_rejected("version_mismatch")

    def test_duplicate_index_and_catalog_entries_are_ambiguous(self):
        index = copy.deepcopy(self.index)
        index["statutes"].append(copy.deepcopy(index["statutes"][0]))
        self.assert_rejected("duplicate_input", index=index)
        catalog = copy.deepcopy(self.catalog)
        catalog["instruments"].append(copy.deepcopy(catalog["instruments"][0]))
        self.assert_rejected("duplicate_input", catalog=catalog)

    def test_missing_catalog_digest_and_index_digest_disagreement(self):
        catalog = copy.deepcopy(self.catalog)
        catalog["instruments"].pop(0)
        self.assert_rejected("source_missing", catalog=catalog)
        catalog = copy.deepcopy(self.catalog)
        catalog["instruments"][0]["sha256"] = "0" * 64
        self.assert_rejected("version_mismatch", catalog=catalog)

    def test_modified_source_rejected_and_committed_truncation_fails_digest(self):
        self.write("法律/人工规则/第003条.md", "# 第三条\n\n截断（人工夹具）。\n")
        self.assert_rejected("modified_source")
        self.commit_sources()
        self.report["pinned_mirror_commit"] = self.index["pinned_mirror_commit"] = self.catalog["commit"] = self.head
        self.assert_rejected("source_digest_mismatch")

    def test_missing_local_source_and_no_network_fallback(self):
        files = [p.relative_to(self.mirror).as_posix() for p in (self.mirror / self.paths[0]).iterdir()]
        self.git("update-index", "--skip-worktree", "--", *files)
        shutil.rmtree(self.mirror / self.paths[0])
        self.assert_rejected("source_missing")

    def test_full_decision_metadata_is_bound_to_commit_despite_index_flags(self):
        relative = "决定/2020/人工决定.md"
        path = self.mirror / relative
        original = path.read_text(encoding="utf-8").replace(
            'title: "人工决定"', 'title: "人工决定"\nsource_url: "https://example.invalid/original"')
        self.write(relative, original)
        self.refresh_pins()
        self.report["gaps"][4]["unit_line"] += 1
        self.assertEqual(self.cli().returncode, 0)
        changed = original.replace("example.invalid/original", "example.invalid/altered")
        for flag, undo in (("--skip-worktree", "--no-skip-worktree"),
                           ("--assume-unchanged", "--no-assume-unchanged")):
            with self.subTest(flag=flag):
                self.git("update-index", flag, "--", relative)
                self.write(relative, changed)
                self.assertEqual(self.git("status", "--porcelain"), "")
                # The legacy catalog/body fingerprint is unchanged, but displayed
                # YAML is no longer the document named by the fixed commit URL.
                self.assertEqual(self.inventory(), self.catalog["instruments"])
                self.assert_rejected("source_digest_mismatch")
                self.write(relative, original)
                self.git("update-index", undo, "--", relative)

    def test_missing_local_git_blob_is_diagnosed_without_using_unpinned_text(self):
        relative = "决定/2020/人工决定.md"
        oid = self.git("rev-parse", f"HEAD:{relative}")
        (self.mirror / ".git/objects" / oid[:2] / oid[2:]).unlink()
        self.assert_rejected("mirror_unavailable")

    def test_duplicate_article_in_trusted_fixture_is_rejected(self):
        self.write("法律/人工规则/第3条.md", self.article_three)
        self.refresh_pins()
        self.assert_rejected("ambiguous_source")

    def test_missing_article_position_even_when_digest_matches(self):
        self.write("法律/人工规则/第003条.md", self.article_three.replace("\n尾款（人工夹具）。", ""))
        self.refresh_pins()
        self.assert_rejected("position_mismatch")

    def test_symlink_sources_and_noncanonical_paths_fail_closed(self):
        for value in (".", "/法律/人工规则/第003条.md", "法律/../人工规则/第003条.md", "法律//人工规则/第003条.md", "法律\\人工规则\\第003条.md"):
            doc = copy.deepcopy(self.report)
            doc["gaps"][0]["source"] = value
            self.assert_rejected("invalid_input", report=doc)
        source = self.mirror / "法律/人工规则/第003条.md"
        outside = self.root / "outside.md"
        outside.write_bytes(source.read_bytes())
        source.unlink()
        source.symlink_to(outside)
        self.assert_rejected("modified_source")

    def test_no_truncation_of_long_original_and_appendix_is_context_only(self):
        long_text = "人工夹具原文。" * 1000
        text = f"第十条 {long_text}\n\n尾款（人工夹具）。\n\n附录\n附录文字（人工夹具）。\n"
        self.write("法律/人工规则/第010条.md", text)
        self.refresh_pins()
        rows = {r["task_id"]: r for r in self.packet()["tasks"]}
        self.assertEqual(rows["a#art10/p1"]["paragraph_text"], long_text)
        self.assertEqual(rows["a#art10/p2"]["source"]["end_line"], 3)
        self.assertEqual(rows["a#art10/p2"]["context"]["source_text"], text)
        self.assertNotIn("附录", rows["a#art10/p2"]["paragraph_text"])

    def test_empty_gap_list_has_no_implicit_completed_reviews(self):
        doc = copy.deepcopy(self.report)
        doc["gaps"] = []
        doc["totals"].update(whole_units=0, whole_paragraphs=0, partial_units=0,
                             partial_paragraphs=0, missing_paragraphs=0, items=10, norms=10)
        result = self.cli(report=doc)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertEqual(json.loads(result.stdout)["tasks"], [])
        self.assertEqual(json.loads(result.stdout)["task_count"], 0)


@unittest.skipUnless(os.environ.get("NORM_REVIEW_GAPS") and os.environ.get("NORM_REVIEW_MIRROR"),
                     "requires existing #1012 output and pinned local mirror; never regenerates them")
class RealGapAcceptanceTest(unittest.TestCase):
    def test_actual_whole_partial_bijection_reverse_repeat_and_household_paragraph(self):
        report = read_json(Path(os.environ["NORM_REVIEW_GAPS"]))
        index = read_json(ROOT / "reports/national_300_skeleton_index.json")
        catalog = read_json(ROOT / "corpus/catalog/mirror_8cfb75c.json")
        mirror = Path(os.environ["NORM_REVIEW_MIRROR"])
        packet = build_packet(report, index, catalog, mirror)
        key = lambda row: (row["law_id"], row["article"], row["suffix"], row["paragraph"], row["kind"])
        self.assertEqual(Counter(map(key, report["gaps"])), Counter(map(key, packet["tasks"])))
        self.assertEqual(packet["task_count"], report["totals"]["missing_paragraphs"])
        for kind in ("whole", "partial"):
            selected = [r for r in packet["tasks"] if r["kind"] == kind]
            self.assertEqual(len(selected), report["totals"][kind + "_paragraphs"])
            self.assertEqual(len({r["section_id"] for r in selected}), report["totals"][kind + "_units"])
        reverse = copy.deepcopy(report)
        reverse["gaps"].reverse()
        self.assertEqual(encoded(packet), encoded(build_packet(reverse, index, catalog, mirror)))
        self.assertEqual(encoded(packet), encoded(build_packet(report, index, catalog, mirror)))
        selected = [r for r in packet["tasks"] if key(r)[:4] == ("cn_04_001", 3, 0, 2)]
        self.assertEqual(len(selected), 1)
        row = selected[0]
        raw = (mirror / row["source"]["file"]).read_text(encoding="utf-8")
        lines = raw.splitlines()
        matches = [i + 1 for i, line in enumerate(lines) if line.startswith("城市和设有公安派出所的镇")]
        self.assertEqual(len(matches), 1)
        self.assertEqual(row["source"]["start_line"], matches[0])
        self.assertEqual(row["paragraph_text"], lines[matches[0] - 1])
        self.assertNotEqual(row["source"]["unit_line"], row["source"]["start_line"])
        self.assertEqual(row["context"]["source_text"], raw)
        self.assertIsNone(row["review"]["decision"])


if __name__ == "__main__":
    unittest.main()
