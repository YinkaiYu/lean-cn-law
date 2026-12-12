"""Read-only regressions for the committed catalog and in-memory counterexamples."""

from collections import Counter
import io
import json
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import numeric_rule_trace as trace


class NumericRuleTraceTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = json.loads(trace.INDEX.read_text(encoding="utf-8"))
        cls.sources = trace.load_sources(cls.index)
        cls.lines = trace.CATALOG.read_text(encoding="utf-8").splitlines()
        cls.rows = list(map(json.loads, cls.lines))
        cls.sample = [r for r in cls.rows if (r["law_id"], r["article"], r["para"], r["kind"])
                      == ("cn_03_002", "51", 1, "penalty")]
        cls.meta = next(m for m in cls.index["statutes"] if m["law_id"] == "cn_03_002")

    def query(self, *args, status=0):
        with patch.object(trace, "load_sources", return_value=self.sources), patch.object(sys, "stdout") as out:
            out.buffer = io.BytesIO()
            self.assertEqual(trace.main(args), status)
            return json.loads(out.buffer.getvalue())

    def test_entire_catalog_matches_original_lines_in_either_order(self):
        forward, errors = trace.trace(self.lines, self.sources)
        self.assertEqual(errors, [])
        backward, errors = trace.trace(reversed(self.lines), self.sources)
        self.assertEqual(errors, [])
        self.assertEqual(len(forward), len(self.rows))
        self.assertEqual(forward.keys(), backward.keys())
        for key, record in forward.items():
            line, = record["catalog_lines"]
            self.assertEqual(record["rule"], self.rows[line - 1])
            self.assertEqual(backward[key], dict(record, catalog_lines=[len(self.lines) + 1 - line]))
        groups = Counter((r["law_id"], r["article"], r["para"], r["kind"]) for r in self.rows)
        multiple = [n for n in groups.values() if n > 1]
        self.assertEqual(self.query("--check"), dict(diagnostics=[], distinct_rules=len(forward),
                         multi_rule_groups=len(multiple), rules_in_multi_groups=sum(multiple)))

    def test_trademark_penalties_round_trip_with_full_content_and_edition(self):
        args = ("--law-id", "cn_03_002", "--article", "51", "--para", "1", "--kind", "penalty")
        hits = self.query(*args)["matches"]
        self.assertEqual(len({r["amt"] for r in self.sample}), 2)
        self.assertCountEqual([hit["rule"] for hit in hits], self.sample)
        self.assertEqual(len({hit["rule_id"] for hit in hits}), 2)
        for hit in hits:
            source = hit["source"]
            self.assertEqual(source["pinned_mirror_commit"], self.index["pinned_mirror_commit"])
            self.assertEqual(source["source_file"], "法律/商标法/第051条.md")
            self.assertEqual(source["article_line"], 1)
            for k in ("mirror_path", "module", "sha256", "effective_date"):
                self.assertEqual(source[k], self.meta[k])
            self.assertEqual(self.query("--rule-id", hit["rule_id"])["matches"], [hit])
        ambiguous = self.query(*args, "--unique", status=1)
        self.assertEqual(ambiguous["diagnostics"], [{"code": "ambiguous_position"}])
        self.assertEqual(ambiguous["matches"], hits)
        self.assertEqual(self.query("--rule-id", "0" * 64, status=1)["diagnostics"], [{"code": "not_found"}])

    def test_real_sharded_suffix_and_both_unnumbered_layouts(self):
        for law, article, ending in (("cn_08_001", "120_1", "/第120条之一.md"),
                                     ("cn_02_008", "0", "/全文.md"), ("cn_02_010", "0", "")):
            with self.subTest(law=law):
                hits = self.query("--law-id", law, "--article", article)["matches"]
                self.assertCountEqual([m["rule"] for m in hits],
                                      [r for r in self.rows if r["law_id"] == law and r["article"] == article])
                for hit in hits:
                    source = hit["source"]
                    self.assertEqual(source["source_file"], source["mirror_path"] + ending)

    def test_all_fields_and_version_contribute_to_identity(self):
        original = self.sample[0]
        edition, _ = trace.locate(original, self.sources)
        key = trace.rule_id(original, edition)
        changes = dict(who="A", what="B", quote=original["quote"] + "C", cond=["D"], exc=["E"],
                       amt="F", when="G", kind="duty")
        variants = [original, *(dict(original, **{k: v}) for k, v in changes.items())]
        records, errors = trace.trace(map(json.dumps, variants), self.sources)
        self.assertEqual(errors, [])
        self.assertEqual(len(records), len(variants))
        for field, value in (("sha256", "a" * 64), ("effective_date", "2000-01-01"),
                             ("pinned_mirror_commit", "b" * 40), ("mirror_path", "test")):
            self.assertNotEqual(trace.rule_id(original, dict(edition, **{field: value})), key)

    def test_duplicate_keeps_all_lines_despite_json_formatting(self):
        first, other = self.sample
        reordered = json.dumps(dict(reversed(first.items())), separators=(",", ":"), ensure_ascii=False)
        records, errors = trace.trace([json.dumps(first), json.dumps(other), reordered], self.sources)
        self.assertEqual(len(records), 2)
        duplicate, = errors
        self.assertEqual(duplicate["code"], "duplicate_rule")
        self.assertEqual(duplicate["catalog_lines"], [1, 3])
        self.assertEqual(records[duplicate["rule_id"]]["catalog_lines"], [1, 3])
        with patch.object(trace, "rule_id", return_value="collision"), self.assertRaisesRegex(ValueError, "ambiguous"):
            trace.trace(map(json.dumps, self.sample), self.sources)

    def test_missing_or_malformed_fields_and_unknown_sources_never_match(self):
        sample = self.sample[0]
        for field in sample:
            bad = {k: v for k, v in sample.items() if k != field}
            self.assertEqual(trace.trace([json.dumps(bad)], self.sources),
                             ({}, [dict(code="missing_field", field=f"rule.{field}", catalog_line=1)]))
        cases = [
            (dict(para=True), "invalid_integer"), (dict(para=0), "invalid_integer"),
            (dict(para=2), "unknown_paragraph"), (dict(article="999999"), "unknown_article"),
            (dict(law_id="missing"), "unknown_source"), (dict(title_zh="wrong"), "source_mismatch"),
            (dict(department="wrong"), "source_mismatch"), (dict(quote=" "), "invalid_string"),
            (dict(amt=2.5), "invalid_string"), (dict(cond=[None]), "invalid_string"),
            (dict(exc=""), "expected_list"), (dict(kind="wrong"), "unknown_kind"),
            (dict(extra=1), "unknown_field"),
        ]
        lines = [json.dumps(dict(sample, **changes)) for changes, _ in cases]
        records, errors = trace.trace(lines + ['{"kind":"duty","kind":"right"}', "{", json.dumps(sample)], self.sources)
        self.assertEqual([e["code"] for e in errors], [code for _, code in cases] + ["duplicate_key", "invalid_json"])
        self.assertEqual(next(iter(records.values()))["catalog_lines"], [len(lines) + 3])
        self.assertEqual(trace.trace([], self.sources), ({}, [dict(code="empty_catalog")]))

    def test_catalog_batch_must_agree_with_the_skeleton_and_physical_row_count(self):
        coverage = json.loads(trace.COVERAGE.read_text(encoding="utf-8"))
        for field, value in (("pinned_mirror_commit", "a" * 40), ("as_of_date", "2000-01-01")):
            with self.assertRaisesRegex(ValueError, field):
                trace.trace_export(dict(self.index, **{field: value}), coverage, self.lines)
        with patch.object(trace, "load_sources", return_value=self.sources):
            _, errors = trace.trace_export(self.index, coverage, self.lines[:-1])
            self.assertEqual(errors, [dict(code="catalog_line_count_mismatch",
                                           actual=len(self.lines) - 1, expected=len(self.lines))])
            _, errors = trace.trace_export(self.index, coverage, [*self.lines[:-1], self.lines[0]])
            self.assertEqual([d["code"] for d in errors], ["duplicate_rule"])

    def test_unpinned_mismatched_and_ambiguous_evidence_is_rejected(self):
        index = dict(self.index, statutes=[self.meta])
        with self.assertRaisesRegex(ValueError, "ambiguous statute"):
            trace.load_sources(dict(index, statutes=[self.meta, self.meta]))
        with self.assertRaisesRegex(ValueError, "inconsistent national snapshot"):
            trace.load_sources(dict(index, pinned_mirror_commit="a" * 40))
        for change in (dict(sha256=""), dict(sha256="a" * 64), dict(effective_date="2020-02-30"),
                       dict(mirror_path="../test"), dict(mirror_path="other"), dict(module="unknown")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                trace.load_sources(dict(index, statutes=[dict(self.meta, **change)]))

    def test_source_file_and_paragraph_must_come_from_one_unambiguous_sec(self):
        statute = trace.ROOT.joinpath(*self.meta["module"].split(".")).with_suffix(".lean")
        text = statute.read_text(encoding="utf-8")
        sec = next(line for line in text.splitlines() if line.startswith("def s_51 "))
        for replacement in ("", sec + "\n" + sec, sec.replace("第051条.md", "第052条.md"),
                            sec.replace("法律/商标法/第051条.md", ""),
                            sec.replace('("1", .inForce)', '("1", .inForce), ("1", .inForce)')):
            with patch.object(Path, "read_text", return_value=text.replace(sec, replacement)):
                with self.assertRaises(ValueError):
                    trace.read_sections(trace.ROOT, self.meta)


if __name__ == "__main__":
    unittest.main()
