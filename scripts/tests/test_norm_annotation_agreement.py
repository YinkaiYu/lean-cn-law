from contextlib import redirect_stdout
from copy import deepcopy
import hashlib
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import norm_annotation_agreement as agreement
from norm_sources import CorpusIndex, Position, Rejection

FIXTURES = Path(__file__).with_name("fixtures") / "norm_annotation_agreement"
SCRIPT = Path(agreement.__file__)


class AnnotationAgreementTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.index = CorpusIndex()
        cls.fixture = [json.loads((FIXTURES / (name + ".json")).read_text(encoding="utf-8"))
                       for name in ("manifest", "left", "right")]

    def documents(self):
        return deepcopy(self.fixture)

    def single(self):
        manifest, left, _ = self.documents()
        manifest["positions"] = [manifest["positions"][3]]
        left["records"] = [left["records"][1]]
        left["records"][0]["rules"] = [left["records"][0]["rules"][0]]
        return manifest, left, deepcopy(left)

    def run_report(self, docs):
        return agreement.reconcile(*docs, self.index)

    def assert_invalid(self, docs, code, label=None):
        result = self.run_report(docs)
        self.assertFalse(result["valid_inputs"])
        self.assertIsNone(result["summary"])
        self.assertEqual(result["positions"], [])
        matches = [d for d in result["diagnostics"] if d["code"] == code
                   and (label is None or d["input"] == label)]
        self.assertTrue(matches, result["diagnostics"])
        return matches

    def test_hand_counted_eight_position_fixture(self):
        docs = self.documents()
        before = deepcopy(docs)
        result = self.run_report(docs)
        self.assertTrue(result["valid_inputs"], result["diagnostics"])
        self.assertEqual(result["summary"], dict(
            manifest_positions=8, comparable_positions=5, agreed_positions=2,
            disagreed_positions=3, incomplete_positions=3,
            left_completed_positions=6, right_completed_positions=6,
            left_only_unannotated_positions=1, right_only_unannotated_positions=1,
            both_unannotated_positions=1,
            agreement_rate=dict(numerator=2, denominator=5)))
        rows = result["positions"]
        self.assertEqual([r["outcome"] for r in rows],
                         ["agree", "incomplete", "incomplete", "agree",
                          "disagree", "disagree", "disagree", "incomplete"])
        self.assertEqual([rows[n]["unannotated_side"] for n in (1, 2, 7)],
                         ["left", "both", "right"])
        self.assertEqual(rows[7]["right"]["origin"], "submitted")
        self.assertEqual(rows[2]["right"]["origin"], "missing")
        self.assertEqual(rows[3]["rule_comparison"]["common_rule_count"], 2)
        self.assertEqual(rows[6]["rule_comparison"]["only_left"], [])
        self.assertEqual(len(rows[6]["rule_comparison"]["only_right"]), 1)
        self.assertEqual(docs, before)

    def test_all_missing_explicit_blank_and_completed_state_pairs(self):
        for a in (None, "unannotated", "no_rules", "rules"):
            for b in (None, "unannotated", "no_rules", "rules"):
                with self.subTest(left=a, right=b):
                    docs = self.single()
                    for doc, state in zip(docs[1:], (a, b)):
                        if state is None:
                            doc["records"] = []
                        else:
                            doc["records"][0]["status"] = state
                            if state != "rules":
                                doc["records"][0]["rules"] = []
                    result = self.run_report(docs)
                    self.assertTrue(result["valid_inputs"])
                    row = result["positions"][0]
                    if a in (None, "unannotated") or b in (None, "unannotated"):
                        self.assertEqual(row["outcome"], "incomplete")
                        self.assertIsNone(row["rule_comparison"])
                        self.assertIsNone(result["summary"]["agreement_rate"])
                    else:
                        self.assertEqual(row["outcome"], "agree" if a == b else "disagree")
                        self.assertEqual(result["summary"]["comparable_positions"], 1)

    def test_empty_manifest_and_nonempty_manifest_without_completed_pairs(self):
        for empty_manifest in (True, False):
            docs = self.documents()
            if empty_manifest:
                docs[0]["positions"] = []
            docs[1]["records"] = []
            docs[2]["records"] = []
            result = self.run_report(docs)
            self.assertTrue(result["valid_inputs"])
            self.assertEqual(result["summary"]["manifest_positions"], 0 if empty_manifest else 8)
            self.assertEqual(result["summary"]["comparable_positions"], 0)
            self.assertIsNone(result["summary"]["agreement_rate"])

    def test_trace_preserves_records_rule_indices_and_pinned_literal_spans(self):
        manifest, left, right = self.documents()
        result = self.run_report((manifest, left, right))
        for row in result["positions"]:
            self.assertEqual(row["source"], manifest["positions"][row["manifest_index"]])
            for label, doc in (("left", left), ("right", right)):
                entry = row[label]
                if entry["origin"] == "submitted":
                    self.assertEqual(entry["record"], doc["records"][entry["record_index"]])
            for span in row["source_spans"]:
                raw = self.index.raw[span["file"]]
                lines = raw.splitlines()
                original_lines = "\n".join(lines[span["start_line"] - 1:span["end_line"]])
                self.assertIn(span["text"], original_lines)
        changed = result["positions"][4]
        self.assertEqual(changed["rule_comparison"]["only_left"][0]["rule_index"], 0)
        self.assertEqual(changed["rule_comparison"]["only_left"][0]["rule"]["cond"],
                         ["condition A"])
        self.assertEqual(changed["rule_comparison"]["only_right"][0]["rule"]["cond"],
                         ["condition B"])

    def test_reordering_annotation_records_preserves_counts_but_tracks_new_indices(self):
        docs = self.documents()
        before = self.run_report(docs)
        docs[1]["records"].reverse()
        docs[2]["records"].reverse()
        after = self.run_report(docs)
        self.assertEqual(before["summary"], after["summary"])
        self.assertEqual([r["outcome"] for r in before["positions"]],
                         [r["outcome"] for r in after["positions"]])
        self.assertEqual(after["positions"][0]["left"]["record_index"], 5)

    def test_provenance_and_documented_defaults_do_not_change_content_identity(self):
        docs = self.single()
        other = docs[2]["records"][0]
        del other["source"]["suffix"]
        rule = other["rules"][0]
        del rule["source"]["suffix"]
        rule.update(model="different submitted label", prompt="different provenance",
                    when="", amt="", scope="", cond=[], exc=[], external_facts=[])
        result = self.run_report(docs)
        self.assertTrue(result["valid_inputs"], result["diagnostics"])
        self.assertEqual(result["summary"]["agreed_positions"], 1)

    def test_every_content_field_can_change_agreement(self):
        values = dict(kind="permission", who="other subject", what="other action",
                      quote="用人单位应当依法建立和完善劳动规章制度", when="different time",
                      amt="different amount", scope="different scope", cond=["condition"],
                      exc=["exception"], external_facts=["external fact"])
        docs = self.single()
        values["refs"] = [self.documents()[0]["positions"][4]]
        for key, value in values.items():
            with self.subTest(field=key):
                docs = self.single()
                docs[2]["records"][0]["rules"][0][key] = value
                result = self.run_report(docs)
                self.assertTrue(result["valid_inputs"], result["diagnostics"])
                self.assertEqual(result["summary"]["disagreed_positions"], 1)

    def test_inner_list_order_and_multiplicity_are_preserved(self):
        for key in ("cond", "exc", "external_facts", "refs"):
            with self.subTest(field=key):
                docs = self.single()
                values = (self.documents()[0]["positions"][4:6] if key == "refs"
                          else ["first", "second"])
                docs[1]["records"][0]["rules"][0][key] = values
                docs[2]["records"][0]["rules"][0][key] = list(reversed(values))
                self.assertEqual(self.run_report(docs)["summary"]["disagreed_positions"], 1)
                docs[2]["records"][0]["rules"][0][key] = values + [values[0]]
                self.assertEqual(self.run_report(docs)["summary"]["disagreed_positions"], 1)

    def test_strings_are_not_trimmed_or_semantically_normalized(self):
        docs = self.single()
        docs[2]["records"][0]["rules"][0]["what"] += " "
        self.assertEqual(self.run_report(docs)["summary"]["disagreed_positions"], 1)

    def test_duplicate_manifest_positions_reject_even_default_suffix_alias(self):
        docs = self.single()
        repeated = deepcopy(docs[0]["positions"][0])
        del repeated["suffix"]
        docs[0]["positions"].append(repeated)
        errors = self.assert_invalid(docs, "duplicate_position", "manifest")
        self.assertEqual(errors[0]["first_position_index"], 0)
        self.assertEqual(errors[0]["position_index"], 1)

    def test_duplicate_records_reject_instead_of_overwriting(self):
        for label in (1, 2):
            for status in ("unannotated", "no_rules", "rules"):
                docs = self.single()
                second = deepcopy(docs[label]["records"][0])
                second["status"] = status
                if status != "rules":
                    second["rules"] = []
                docs[label]["records"].append(second)
                errors = self.assert_invalid(docs, "duplicate_record")
                self.assertEqual(errors[0]["first_record_index"], 0)
                self.assertEqual(errors[0]["record_index"], 1)
                docs[label]["records"].reverse()
                self.assert_invalid(docs, "duplicate_record")

    def test_duplicate_rules_reject_even_with_different_provenance_and_defaults(self):
        docs = self.single()
        duplicate = deepcopy(docs[1]["records"][0]["rules"][0])
        duplicate.update(model="other", prompt="other", cond=[], when="")
        del duplicate["source"]["suffix"]
        docs[1]["records"][0]["rules"].append(duplicate)
        errors = self.assert_invalid(docs, "duplicate_rule", "left")
        self.assertEqual(errors[0]["first_rule_index"], 0)
        self.assertEqual(errors[0]["rule_index"], 1)

    def test_invalid_extra_record_suppresses_previously_perfect_agreement(self):
        docs = self.single()
        self.assertEqual(self.run_report(docs)["summary"]["agreement_rate"],
                         dict(numerator=1, denominator=1))
        extra = deepcopy(docs[1]["records"][0])
        extra.update(source=self.documents()[0]["positions"][0], status="no_rules", rules=[])
        docs[1]["records"].append(extra)
        errors = self.assert_invalid(docs, "out_of_manifest", "left")
        self.assertEqual(errors[0]["record"], extra)

    def test_document_and_rule_dates_must_match_manifest(self):
        for label in (1, 2):
            docs = self.single()
            docs[label]["as_of"] = "2025-09-02"
            self.assert_invalid(docs, "date_mismatch")
            docs = self.single()
            docs[label]["records"][0]["rules"][0]["as_of"] = "2025-09-02"
            self.assert_invalid(docs, "date_mismatch")
        for date in ("2025-02-29", "20250901", None, 20250901):
            docs = self.single()
            docs[0]["as_of"] = date
            self.assert_invalid(docs, "invalid_date" if isinstance(date, str) else "invalid_string")

    def test_wrong_versions_cannot_bypass_validation_with_no_rules(self):
        for target in ("manifest", "record", "rule", "reference"):
            docs = self.single()
            if target == "manifest":
                source = docs[0]["positions"][0]
            elif target == "record":
                row = docs[1]["records"][0]
                row.update(status="no_rules", rules=[])
                source = row["source"]
            elif target == "rule":
                source = docs[1]["records"][0]["rules"][0]["source"]
            else:
                source = deepcopy(docs[0]["positions"][0])
                docs[1]["records"][0]["rules"][0]["refs"] = [source]
            source["sha256"] = "0" * 64
            self.assert_invalid(docs, "wrong_snapshot")

    def test_manifest_and_no_rule_positions_must_be_effective_at_date(self):
        docs = self.single()
        docs[0]["as_of"] = "2000-01-01"
        self.assert_invalid(docs, "not_yet_effective", "manifest")
        docs = self.single()
        law = "labor_dispute_interp1"
        source = dict(corpus=law, sha256=self.index.meta[law]["sha256"],
                      article=32, path=[1])
        docs[0]["positions"] = [source]
        self.assert_invalid(docs, "no_longer_effective", "manifest")
        docs = self.single()
        docs[1]["records"][0].update(source=source, status="no_rules", rules=[])
        self.assert_invalid(docs, "no_longer_effective", "left")

    def test_valid_historical_snapshot_is_not_current_snapshot(self):
        docs = self.single()
        old = self.index.meta["labor_contract_law_2007"]
        for doc in docs:
            doc["as_of"] = "2013-06-30"
        docs[0]["positions"][0].update(corpus=old["id"], sha256=old["sha256"])
        for doc in docs[1:]:
            row = doc["records"][0]
            row["source"].update(corpus=old["id"], sha256=old["sha256"])
            row.update(status="no_rules", rules=[])
        self.assertTrue(self.run_report(docs)["valid_inputs"])
        docs[2]["records"][0]["source"] = self.single()[0]["positions"][0]
        self.assert_invalid(docs, "not_yet_effective", "right")

    def test_complete_source_path_is_used_without_parent_grouping(self):
        docs = self.single()
        base = deepcopy(docs[0]["positions"][0])
        base.update(article=14, path=[2])
        child = {**base, "path": [2, 3]}
        docs[0]["positions"] = [base, child]
        for doc in docs[1:]:
            doc["records"] = [dict(source=p, status="no_rules", rules=[])
                              for p in (base, child)]
        result = self.run_report(docs)
        self.assertTrue(result["valid_inputs"])
        self.assertEqual(result["summary"]["manifest_positions"], 2)
        docs[1]["records"] = [docs[1]["records"][0]]
        result = self.run_report(docs)
        self.assertEqual(result["summary"]["comparable_positions"], 1)
        self.assertEqual(result["positions"][1]["outcome"], "incomplete")

    def test_nested_rule_source_must_equal_its_declared_manifest_unit(self):
        docs = self.single()
        docs[1]["records"][0]["rules"][0]["source"]["path"] = []
        self.assert_invalid(docs, "source_mismatch", "left")

    def test_unknown_corpus_missing_path_boolean_indices_and_bad_quotes(self):
        for field, value, code in (("corpus", "not-a-corpus", "unknown_corpus"),
                                   ("article", 99999, "missing_path"),
                                   ("suffix", 999, "missing_path"),
                                   ("path", [True], "invalid_integer"),
                                   ("path", [0], "invalid_integer"),
                                   ("path", [1, 999], "missing_path")):
            docs = self.single()
            docs[0]["positions"][0][field] = value
            self.assert_invalid(docs, code, "manifest")
        docs = self.single()
        docs[1]["records"][0]["rules"][0]["quote"] = "incorrect quotation"
        errors = self.assert_invalid(docs, "quote_mismatch", "left")
        self.assertEqual(errors[0]["record_index"], 0)
        self.assertEqual(errors[0]["rule_index"], 0)
        self.assertIn("rules[0]", errors[0]["field"])

    def test_status_and_rule_collection_must_be_consistent(self):
        for status, rules, code in (("rules", [], "status_rules_mismatch"),
                                     ("no_rules", [1], "status_rules_mismatch"),
                                     ("unannotated", [1], "status_rules_mismatch"),
                                     ("done", [], "unknown_status"),
                                     ("no_rules", None, "expected_list")):
            docs = self.single()
            docs[1]["records"][0].update(status=status, rules=rules)
            self.assert_invalid(docs, code, "left")

    def test_missing_unknown_and_mistyped_fields_reject(self):
        for location in ("document", "record", "rule"):
            for mode in ("missing", "extra"):
                docs = self.single()
                obj = docs[1]
                key = "schema"
                if location in ("record", "rule"):
                    obj = obj["records"][0]
                    key = "status"
                if location == "rule":
                    obj = obj["rules"][0]
                    key = "model"
                if mode == "missing":
                    del obj[key]
                else:
                    obj["unexpected"] = True
                self.assert_invalid(docs, "missing_field" if mode == "missing" else "unknown_field")
        docs = self.single()
        docs[1]["records"][0] = 3
        self.assert_invalid(docs, "expected_object")
        docs = self.single()
        docs[1]["records"][0]["rules"] = [None]
        self.assert_invalid(docs, "expected_object")

    def test_parse_rejects_duplicate_keys_non_json_numbers_and_bad_encoding(self):
        cases = [(b'{"a":1,"a":2}', "duplicate_key"),
                 (b'{"records":[{"status":"rules","status":"no_rules"}]}', "duplicate_key"),
                 (b'{"n":NaN}', "invalid_json"), (b'{"n":Infinity}', "invalid_json"),
                 (b'{"n":1e309}', "invalid_number"), (b'{"n":1.0}', "invalid_number"),
                 (b'\xff', "invalid_json"), (b'\xef\xbb\xbf{}', "invalid_json"),
                 (b'{', "invalid_json"), (b'[' * 2000, "invalid_json")]
        for data, code in cases:
            with self.subTest(data=data[:60]), self.assertRaises(Rejection) as catch:
                agreement.parse_document(data)
            self.assertEqual(catch.exception.code, code)

    def test_cli_is_reproducible_and_pins_input_bytes(self):
        args = [sys.executable, str(SCRIPT),
                *(str(FIXTURES / (name + ".json")) for name in ("manifest", "left", "right"))]
        first = subprocess.run(args, capture_output=True, check=False)
        second = subprocess.run(args, capture_output=True, check=False)
        self.assertEqual(first.returncode, 0, first.stderr)
        self.assertEqual(first.stdout, second.stdout)
        self.assertEqual(first.stderr, b"")
        result = json.loads(first.stdout)
        self.assertEqual(result["summary"]["agreement_rate"], dict(numerator=2, denominator=5))
        for name in ("manifest", "left", "right"):
            path = FIXTURES / (name + ".json")
            self.assertEqual(result["inputs"][name]["sha256"],
                             hashlib.sha256(path.read_bytes()).hexdigest())

    def test_parser_depth_boundary_is_iterative(self):
        depth = agreement.MAX_INPUT_DEPTH
        allowed = b"[" * depth + b"0" + b"]" * depth
        self.assertIsInstance(agreement.parse_document(allowed), list)
        with self.assertRaises(Rejection) as catch:
            agreement.parse_document(b"[" + allowed + b"]")
        self.assertEqual(catch.exception.code, "input_too_deep")

    def test_cli_rejects_deep_invalid_records_before_encoding_diagnostics(self):
        with tempfile.TemporaryDirectory() as temp:
            paths = [Path(temp) / (n + ".json") for n in ("manifest", "left", "right")]
            docs = self.single()
            for path, doc in zip(paths, docs):
                path.write_text(json.dumps(doc), encoding="utf-8")
            for depth in (32, 992, 997, 2000):
                # Construct bytes without relying on this test's encoder recursion
                # limit. The record's unknown field must never crash the reporter.
                bad = deepcopy(docs[1])
                bad["records"][0]["unexpected"] = "DEPTH_PLACEHOLDER"
                raw = json.dumps(bad).encode().replace(
                    b'"DEPTH_PLACEHOLDER"', b"[" * depth + b"0" + b"]" * depth)
                paths[1].write_bytes(raw)
                with self.subTest(depth=depth):
                    result = subprocess.run([sys.executable, str(SCRIPT), *map(str, paths)],
                                            capture_output=True, check=False)
                    self.assertEqual(result.returncode, 2, result.stderr)
                    self.assertEqual(result.stderr, b"")
                    report = json.loads(result.stdout)
                    self.assertIsNone(report["summary"])
                    self.assertEqual(report["positions"], [])
                    self.assertEqual(report["diagnostics"][0]["input"], "left")
                    self.assertIn(report["diagnostics"][0]["code"],
                                  ("input_too_deep", "invalid_json"))
                    self.assertEqual(report["inputs"]["left"]["sha256"],
                                     hashlib.sha256(raw).hexdigest())

    def test_cli_errors_return_json_without_partial_scores_or_traceback(self):
        with tempfile.TemporaryDirectory() as temp:
            paths = [Path(temp) / (n + ".json") for n in ("manifest", "left", "right")]
            for path, doc in zip(paths, self.single()):
                path.write_text(json.dumps(doc), encoding="utf-8")
            for bad in (b'{"duplicate":1,"duplicate":2}', b'\xff'):
                paths[1].write_bytes(bad)
                result = subprocess.run([sys.executable, str(SCRIPT), *map(str, paths)],
                                        capture_output=True, check=False)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stderr, b"")
                report = json.loads(result.stdout)
                self.assertFalse(report["valid_inputs"])
                self.assertIsNone(report["summary"])
                self.assertEqual(report["diagnostics"][0]["input"], "left")
            paths[1].unlink()
            out = io.StringIO()
            with redirect_stdout(out):
                self.assertEqual(agreement.main(list(map(str, paths))), 2)
            self.assertEqual(json.loads(out.getvalue())["diagnostics"][0]["code"], "io_error")

    def test_invalid_unicode_diagnostic_remains_serializable(self):
        with tempfile.TemporaryDirectory() as temp:
            paths = [Path(temp) / (n + ".json") for n in ("manifest", "left", "right")]
            docs = self.single()
            docs[1]["records"][0]["rules"][0]["who"] = "\ud800"
            for path, doc in zip(paths, docs):
                path.write_text(json.dumps(doc), encoding="utf-8")
            result = subprocess.run([sys.executable, str(SCRIPT), *map(str, paths)],
                                    capture_output=True, check=False)
            self.assertEqual(result.returncode, 2, result.stderr)
            report = json.loads(result.stdout)
            self.assertIsNone(report["summary"])
            self.assertEqual(report["diagnostics"][0]["code"], "invalid_unicode")

    def test_corpus_integrity_failure_suppresses_report(self):
        paths = [str(FIXTURES / (n + ".json")) for n in ("manifest", "left", "right")]
        out = io.StringIO()
        with patch.object(agreement, "CorpusIndex", side_effect=ValueError("checksum mismatch")):
            with redirect_stdout(out):
                self.assertEqual(agreement.main(paths), 2)
        result = json.loads(out.getvalue())
        self.assertIsNone(result["summary"])
        self.assertEqual(result["diagnostics"][0]["code"], "invalid_corpus")


if __name__ == "__main__":
    unittest.main()
