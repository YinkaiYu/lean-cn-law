"""Position-level checks independent of a national Lake build."""

from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

import national_norm_gaps as gaps


class NationalNormGapsTests(unittest.TestCase):
    def setUp(self):
        def section(article, suffix, *paths):
            key = "body" if article == 0 else f"art{article}"
            if suffix:
                key += f"_{suffix}"
            return dict(id="test#" + key, article=article, suffix=suffix,
                        paragraphs=list(paths), source="fixture/" + key + ".md", line=3)

        law = dict(law_id="test", title_zh="位置测试", mirror_path="fixture")
        meta = dict(law, module="CnLawNational.S.Fixture.S001", article_count=4,
                    paragraph_count=5, is_unnumbered_body=False)
        self.index = dict(pinned_mirror_commit="a" * 40, as_of_date="2026-01-01", statutes=[meta])
        self.header = dict(self.index, statutes=1, compiled_statutes=1,
                           units=4, paragraphs=5, items=2, norms=3)
        self.law = dict(law, sections=[
            section(10, 0, "1", "2"), section(2, 1, "1", "2"),
            section(2, 0, "1"), section(3, 0),
        ], items=[["test#art2", ["1", 2]], ["test#art2_1", ["2", 1]]])

    def report(self):
        return gaps.report(self.index, self.header, [self.law])

    def test_numeric_order_partial_suffix_whole_complete_empty_and_multiple_norms(self):
        result = self.report()
        self.assertEqual(
            [(g["section_id"], g["paragraph"], g["kind"]) for g in result["gaps"]],
            [("test#art2_1", 1, "partial"), ("test#art10", 1, "whole"), ("test#art10", 2, "whole")],
        )
        self.assertEqual(result["gaps"][0]["source"], "fixture/art2_1.md")
        self.assertEqual(result["pinned_mirror_commit"], "a" * 40)
        self.assertEqual(result["totals"], dict(
            statutes=1, units=4, empty_units=1, paragraphs=5, items=2, norms=3,
            whole_units=1, whole_paragraphs=2, partial_units=1, partial_paragraphs=1,
            missing_paragraphs=3,
        ))
        self.law["sections"].reverse()
        self.law["items"].reverse()
        self.assertEqual(self.report(), result)

    def test_unnumbered_body_without_items_and_full_coverage(self):
        self.index["statutes"][0].update(article_count=1, paragraph_count=1, is_unnumbered_body=True)
        self.header.update(units=1, paragraphs=1, items=0, norms=0)
        self.law.update(sections=[dict(id="test#body", article=0, suffix=0, paragraphs=["1"],
                                       source="fixture", line=13)], items=[])
        gap, = self.report()["gaps"]
        self.assertEqual((gap["article"], gap["kind"], gap["unit_line"]), (0, "whole", 13))
        self.law["items"] = [["test#body", ["1", 1]]]
        self.header.update(items=1, norms=1)
        self.assertEqual(self.report()["gaps"], [])

    def test_invalid_items_do_not_cancel_out_at_equal_counts(self):
        for item, diagnostic in (
            (["test#art2", ["1", 1]], "Duplicate Item"),
            (["other#art2", ["1", 1]], "orphan Item"),
            (["test#art2_1", ["3", 1]], "orphan Item"),
            (["test#art3", ["1", 1]], "orphan Item"),
            (["test#art2_1", ["2", 0]], "without Norm"),
        ):
            with self.subTest(item=item), self.assertRaisesRegex(ValueError, diagnostic):
                self.law["items"][1] = item
                self.report()

    def test_invalid_structure_metadata_and_incomplete_batches_fail(self):
        for change, diagnostic in (
            (dict(paragraphs=["1", "1"]), "expected paragraph"),
            (dict(source="elsewhere.md"), "invalid source"),
            (dict(suffix=2), "mismatched section"),
            (self.law["sections"][1], "Duplicate section"),
        ):
            law = deepcopy(self.law)
            law["sections"][0].update(change)
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, diagnostic):
                gaps.report(self.index, self.header, [law])
        with self.assertRaisesRegex(ValueError, "expected 1 laws"):
            gaps.report(self.index, self.header, [])
        with self.assertRaisesRegex(ValueError, "pinned_mirror_commit"):
            gaps.report(self.index, dict(self.header, pinned_mirror_commit="b" * 40), [self.law])
        with self.assertRaisesRegex(ValueError, "Compiled norms"):
            gaps.report(self.index, dict(self.header, norms=4), [self.law])
        with self.assertRaisesRegex(ValueError, "Duplicate statute"):
            gaps.report(dict(self.index, statutes=self.index["statutes"] * 2), self.header, [self.law] * 2)

    def test_query_uses_aggregate_constants_and_rejects_bad_identifiers(self):
        statutes = self.index["statutes"]
        query = gaps.lean_query(statutes)
        self.assertIn("CnLawNational.S.Fixture.S001.statute CnLawNational.N.Fixture.S001.items", query)
        for invalid in ("CnLawNational.S.Fixture.S001.Part001", "CnLawNational.S.X.S001\n#eval 0"):
            with self.assertRaisesRegex(ValueError, "invalid statute module"):
                gaps.lean_query([dict(module=invalid)])
        with self.assertRaisesRegex(ValueError, "duplicate module"):
            gaps.lean_query(statutes * 2)
        with self.assertRaisesRegex(ValueError, "missing statutes"):
            gaps.lean_query([])

    def test_cli_fails_with_diagnostic_and_no_partial_json(self):
        failure = subprocess.CompletedProcess([], 1, '{}\nerror: orphan Item\n' + '{}\n' * 2000, "")
        with (patch.object(sys, "argv", ["national_norm_gaps.py"]),
              patch.object(subprocess, "run", return_value=failure),
              redirect_stdout(StringIO()) as output, redirect_stderr(StringIO()) as errors):
            self.assertEqual(gaps.main(), 1)
            self.assertIn("orphan Item", errors.getvalue())
            self.assertEqual(output.getvalue(), "")


if __name__ == "__main__":
    unittest.main()
