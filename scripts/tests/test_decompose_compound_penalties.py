"""Offline #1496 acceptance tests; synthetic examples are not statutory quotes."""

from __future__ import annotations

import copy
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import decompose_compound_penalties as subject  # noqa: E402


def encoded(record, ending="\n"):
    return (json.dumps(record, ensure_ascii=False) + ending).encode("utf-8")


def synthetic(*, amount=None, quote=None, condition="未经许可复制作品且同时损害公共利益"):
    """Complete artificial context for the Art. 53 numeric pattern, not a repair
    of the real catalog row and not a quotation of the entire Copyright Law.
    """
    amount = amount or (
        "违法经营额五万元以上的，可以并处违法经营额一倍以上五倍以下的罚款；"
        "没有违法经营额、违法经营额难以计算或者不足五万元的，可以并处二十五万元以下的罚款"
    )
    return {"law_id": "synthetic_1496", "title_zh": "合成测试，非法律原文",
            "department": "测试", "article": "1", "para": 1, "kind": "penalty",
            "who": "合成行为人", "what": "合成罚款", "amt": amount, "when": "",
            "cond": [condition], "exc": [],
            "quote": quote or condition + "的，" + amount + "。",
            "fixture_kind": "synthetic_complete_context_not_catalog_repair"}


def compare(atom, value):
    # Test the extracted comparison data only; production has no case selector.
    return {"lt": value < atom["amount_fen"], "le": value <= atom["amount_fen"],
            "ge": value >= atom["amount_fen"]}[atom["operator"]]


class CompoundPenaltiesTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = subject.DEFAULT_INPUT.read_bytes()
        cls.records = [json.loads(line) for line in cls.data.split(b"\n") if line]
        cls.patent = next(row for row in cls.records
                          if (row["law_id"], row["article"], row["kind"]) ==
                          ("cn_03_003", "68", "penalty"))
        cls.copyright = next(row for row in cls.records
                             if (row["law_id"], row["article"], row["kind"]) ==
                             ("cn_03_004", "53", "penalty"))

    def pending(self, record, reason=None):
        before = copy.deepcopy(record)
        result = subject.transform(record)
        self.assertEqual(result["status"], "needs_review")
        self.assertEqual(result["branches"], [])
        self.assertIsNone(result["context"])
        self.assertFalse(result["solver_eligible"])
        self.assertEqual(record, before)
        if reason:
            self.assertIn(reason, result["reasons"])
        return result

    def test_real_patent68_keeps_unqualified_multiplier_and_inclusive_trigger(self):
        result = subject.transform(self.patent)
        self.assertEqual(result["status"], "decomposed")
        multiple, fixed = result["branches"]
        self.assertEqual(multiple["basis"], "违法所得")
        self.assertEqual(multiple["trigger"], {"kind": "not_stated", "text": ""})
        self.assertEqual(multiple["bounds"], {
            "unit": "multiple", "lower": None, "lower_inclusive": None,
            "upper": {"numerator": 5, "denominator": 1}, "upper_inclusive": True})
        self.assertEqual(multiple["modality_text"], "可以处")
        absent, small = fixed["trigger"]["alternatives"]
        self.assertEqual(absent["kind"], "absence")
        self.assertEqual((small["basis"], small["operator"], small["amount_fen"]),
                         ("违法所得", "le", 5_000_000))
        self.assertEqual(fixed["bounds"]["upper"], 25_000_000)
        self.assertIsNone(fixed["bounds"]["lower"])
        self.assertIn("no_selection_or_priority", result["context"]["relationship"])
        self.assertFalse(result["solver_eligible"])
        self.assertEqual(result["context"]["conditions"], ["假冒专利"])
        self.assertEqual(result["context"]["after"], "；构成犯罪的，依法追究刑事责任。")

    def test_real_copyright53_stays_wholly_pending_despite_complete_amount(self):
        self.assertTrue(self.copyright["cond"][0].endswith("未经许可播放、"))
        self.assertTrue(self.copyright["quote"].endswith("："))
        self.pending(self.copyright, "incomplete_or_referenced_conditions")
        row, = subject.catalog(encoded(self.copyright))
        self.assertEqual(row["record"], self.copyright)
        self.assertEqual(row["record"]["exc"],
                         ["本法另有规定的除外", "法律、行政法规另有规定的除外"])

    def test_complete_synthetic_copyright_pattern_has_distinct_base_and_threshold(self):
        result = subject.transform(synthetic())
        self.assertEqual(result["status"], "decomposed")
        multiple, fixed = result["branches"]
        self.assertEqual(multiple["basis"], "违法经营额")
        self.assertEqual(multiple["bounds"]["lower"], {"numerator": 1, "denominator": 1})
        self.assertEqual(multiple["bounds"]["upper"], {"numerator": 5, "denominator": 1})
        threshold, = multiple["trigger"]["alternatives"]
        self.assertEqual((threshold["operator"], threshold["amount_fen"]), ("ge", 5_000_000))
        absent, incalculable, small = fixed["trigger"]["alternatives"]
        self.assertEqual([absent["kind"], incalculable["kind"]], ["absence", "incalculable"])
        self.assertEqual(small["operator"], "lt")
        self.assertEqual(small["amount_fen"], 5_000_000)
        self.assertEqual(fixed["bounds"]["upper"], 25_000_000)
        self.assertEqual([branch["modality_text"] for branch in result["branches"]],
                         ["可以并处", "可以并处"])
        self.assertIn("同时损害公共利益", result["context"]["conditions"][0])

    def test_one_fen_threshold_boundaries_are_not_interchanged(self):
        patent = subject.transform(self.patent)["branches"][1]["trigger"]["alternatives"][1]
        copyright = subject.transform(synthetic())["branches"]
        large = copyright[0]["trigger"]["alternatives"][0]
        small = copyright[1]["trigger"]["alternatives"][-1]
        for value, expected in ((4_999_999, (True, False, True)),
                                (5_000_000, (True, True, False)),
                                (5_000_001, (False, True, False))):
            with self.subTest(value=value):
                self.assertEqual(tuple(compare(x, value) for x in (patent, large, small)), expected)

    def test_unknown_amount_is_not_the_express_incalculable_condition(self):
        record = synthetic()
        record["amt"] = record["amt"].replace("难以计算", "尚未查明")
        record["quote"] = record["quote"].replace("难以计算", "尚未查明")
        self.pending(record, "unsupported_or_incomplete_amt")

    def test_exact_fractions_decimals_and_one_fen_money(self):
        for literal in ("1.25", "四分之五"):
            amount = (f"违法所得一元以上的，可以处违法所得{literal}倍以上二倍以下的罚款；"
                      "没有违法所得或者违法所得不足一元的，可以处0.01元以下的罚款")
            result = subject.transform(synthetic(amount=amount))
            self.assertEqual(result["status"], "decomposed")
            multiple, fixed = result["branches"]
            self.assertEqual(multiple["bounds"]["lower"], {"numerator": 5, "denominator": 4})
            self.assertEqual(fixed["bounds"]["upper"], 1)
            self.assertEqual(multiple["trigger"]["alternatives"][0]["amount_fen"], 100)
        self.assertEqual(subject.money_fen("0.000001万"), 1)

    def test_exact_monetary_range_and_reversed_clause_order(self):
        amount = ("没有违法所得或者违法所得不足五万元的，处一万元以上二十五万元以下罚款；"
                  "违法所得五万元以上的，并处违法所得一倍以上五倍以下罚款")
        result = subject.transform(synthetic(amount=amount))
        self.assertEqual(result["status"], "decomposed")
        self.assertEqual([x["kind"] for x in result["branches"]], ["fixed", "multiple"])
        fixed = result["branches"][0]
        self.assertEqual((fixed["bounds"]["lower"], fixed["bounds"]["upper"]),
                         (1_000_000, 25_000_000))

    def test_invalid_or_unrepresentable_numbers_keep_entire_row_pending(self):
        for wrong in ("0.001", "零分之一", "五五", "一百零五", "一万万"):
            record = synthetic()
            record["amt"] = record["amt"].replace("二十五万元", wrong + "元")
            record["quote"] = record["quote"].replace("二十五万元", wrong + "元")
            with self.subTest(wrong=wrong):
                self.pending(record)
        record = synthetic()
        for key in ("amt", "quote"):
            record[key] = record[key].replace("一倍以上五倍", "六倍以上五倍")
        self.pending(record, "invalid_interval")

    def test_no_partial_success_for_extra_consequences_or_base_floors(self):
        for tail in ("；对直接责任人员处一万元以下罚款", "；货值金额不足十万元的，按十万元计算"):
            record = synthetic()
            record["amt"] += tail
            record["quote"] = record["quote"][:-1] + tail + "。"
            self.pending(record, "not_exactly_two_complete_clauses")

    def test_missing_conditions_exceptions_and_time_are_preserved_for_review(self):
        for field, value in (("cond", []), ("cond", ["未经许可复制作品、"]),
                             ("exc", ["法律另有规定的除外"]), ("when", "限期内未改正")):
            with self.subTest(field=field):
                record = synthetic()
                record[field] = value
                self.pending(record)
                row, = subject.catalog(encoded(record))
                self.assertEqual(row["record"][field], value)

    def test_public_interest_cannot_hide_outside_shared_conditions(self):
        record = synthetic()
        record["cond"] = ["未经许可复制作品"]
        self.pending(record, "shared_condition_correspondence_unclear")

    def test_unresolved_list_and_cross_references_are_not_completed(self):
        for condition in ("有下列行为之一", "有前款规定情形", "违反本法第三条规定",
                          "有本款规定情形", "有上述违法行为", "有前述违法行为",
                          "违反本法规定", "有本条规定情形", "有该项规定情形",
                          "有以下行为之一", "有下述行为之一", "有下述违法行为",
                          "有该行为", "有附表所列行为", "有这些违法行为",
                          "未经许可实施以下行为之一", "未经许可实施下述行为",
                          "未经许可从事附表所列活动", "假冒该物品"):
            self.pending(synthetic(condition=condition), "incomplete_or_referenced_conditions")

    def test_unsupported_shared_condition_is_not_certified_by_prefix_equality(self):
        for condition in ("有行为之一", "存在某种违法情形", "符合处罚条件", "实施违法行为",
                          "未经许可从事前一种业务", "未经许可实施列明的行为",
                          "未经许可从事相应活动", "假冒前一种产品",
                          "伪造、变造、买卖相应证件", "未经许可生产食品"):
            self.pending(synthetic(condition=condition), "unsupported_shared_condition")

    def test_list_separator_does_not_turn_bounds_into_or(self):
        for joined in ("违法经营额五万元以上、违法经营额十万元以下",
                       "违法经营额五万元以上、违法经营额不足十万元",
                       "没有违法经营额、违法经营额不足五万元"):
            record = synthetic()
            for field in ("amt", "quote"):
                record[field] = record[field].replace("违法经营额五万元以上的", joined + "的")
            self.pending(record, "ambiguous_trigger_connective")
        record = synthetic()
        for field in ("amt", "quote"):
            record[field] = record[field].replace(
                "违法经营额五万元以上的", "违法经营额五万元以上或者违法经营额一万元以下的")
        result = subject.transform(record)
        self.assertEqual(result["status"], "decomposed")
        self.assertEqual(result["branches"][0]["trigger"]["kind"], "any_of")

    def test_authority_name_cannot_swallow_alternative_sanction_or_advice(self):
        amount = ("处违法所得五倍以下的罚款；没有违法所得或者违法所得不足五万元的，"
                  "处二十五万元以下的罚款")
        for prefix in ("由主管部门责令停业整顿或者由登记机关", "由主管部门建议有关机关",
                       "由负责专利执法的部门建议国务院信息产业主管部门"):
            record = synthetic(amount=amount, condition="假冒专利")
            record["quote"] = "假冒专利的，" + prefix + amount + "。"
            self.pending(record, "unresolved_scope_or_additional_consequence")

    def test_unclosed_context_or_embedded_exception_keeps_whole_row_pending(self):
        for condition in ("未经许可经营（包括甲", "未经许可经营】", "未经许可经营（甲]）"):
            self.pending(synthetic(condition=condition), "incomplete_or_referenced_conditions")
        self.pending(synthetic(condition="未经许可经营（特殊情形除外）"),
                     "exception_scope_requires_review")

    def test_other_real_positive_rows_do_not_borrow_confiscation_basis(self):
        for location, basis, threshold, upper, lower_fen, upper_fen in (
            (("cn_03_019", "29", 1), "违法所得", 30_000_000, 3, 10_000_000, 30_000_000),
            (("cn_05_059", "35", 2), "违法经营额", 5_000_000, 10, 5_000_000, 50_000_000),
        ):
            record, = (row for row in self.records
                       if (row["law_id"], row["article"], row["para"], row["kind"]) ==
                       (*location, "penalty"))
            result = subject.transform(record)
            self.assertEqual(result["status"], "decomposed")
            multiple, fixed = result["branches"]
            self.assertEqual(multiple["basis"], basis)
            self.assertEqual(multiple["trigger"]["alternatives"][0]["amount_fen"], threshold)
            self.assertEqual(multiple["bounds"]["upper"], {"numerator": upper, "denominator": 1})
            self.assertEqual((fixed["bounds"]["lower"], fixed["bounds"]["upper"]),
                             (lower_fen, upper_fen))
            self.assertIn("没收违法所得", result["context"]["before"])

    def test_scope_and_modality_cannot_be_inferred_from_just_numbers(self):
        for insertion in ("情节严重的，", "并非", "曾规定", "由主管部门决定不予处罚，"):
            record = synthetic()
            prefix = record["cond"][0] + "的，"
            record["quote"] = record["quote"].replace(prefix, prefix + insertion)
            self.pending(record)
        record = synthetic()
        record["quote"] = record["quote"].replace("可以并处", "并处", 1)
        self.pending(record, "amt_quote_disagreement")

    def test_quote_and_amount_must_agree_in_condition_base_and_cap(self):
        for before, after in (("五万元以上", "六万元以上"), ("二十五万元以下", "二十万元以下"),
                              ("违法经营额一倍", "违法所得一倍")):
            record = synthetic()
            record["quote"] = record["quote"].replace(before, after)
            self.pending(record)
        record = synthetic()
        for field in ("amt", "quote"):
            record[field] = record[field].replace("没有违法经营额、违法经营额难以计算或者不足",
                                                 "没有违法所得或者违法所得不足")
        self.pending(record, "trigger_basis_or_correspondence_unclear")

    def test_unbound_short_trigger_is_not_assumed_to_share_a_basis(self):
        amount = ("不足五万元的，可以处二十五万元以下罚款；"
                  "违法经营额五万元以上的，可以并处违法经营额一倍以上五倍以下罚款")
        self.pending(synthetic(amount=amount), "trigger_basis_or_correspondence_unclear")

    def test_cannot_extract_from_truncated_quote_or_extra_fine(self):
        for ending in ("", "：", "……。"):
            record = synthetic()
            record["quote"] = record["quote"][:-1] + ending
            self.pending(record, "incomplete_or_referenced_conditions")
        record = synthetic()
        record["quote"] = record["quote"][:-1] + "；处一百元罚款。"
        self.pending(record, "quote_clause_correspondence_unclear")

    def test_lexical_filter_is_only_a_candidate_filter(self):
        for record in (dict(self.patent, kind="right"), dict(self.patent, amt="五倍以下"),
                       dict(self.patent, amt="二十五万元以下")):
            result = subject.transform(record)
            self.assertEqual(result["status"], "not_candidate")
            self.assertFalse(result["candidate"])
            self.assertEqual(result["branches"], [])

    def test_spans_reconstruct_complete_quote_without_changing_original(self):
        for record in (self.patent, synthetic()):
            before = copy.deepcopy(record)
            result = subject.transform(record)
            context, branches = result["context"], result["branches"]
            self.assertEqual(context["before"] + branches[0]["quote_span"]["text"] +
                             context["between"] + branches[1]["quote_span"]["text"] +
                             context["after"], record["quote"])
            for branch in branches:
                for field in ("amt", "quote"):
                    location = branch[field + "_span"]
                    self.assertEqual(record[field][location["start"]:location["end"]], location["text"])
            self.assertEqual(record, before)

    def test_all_catalog_lines_conserved_including_duplicates_and_pending(self):
        rows = subject.catalog(self.data)
        summary = subject.reconcile(self.data, rows)
        # Upstream can regenerate the catalog; reconcile the actual input,
        # without treating the issue's original 6,895-row snapshot as a limit.
        candidates = [record["kind"] == "penalty" and "倍" in record["amt"]
                      and "元" in record["amt"] for record in self.records]
        self.assertEqual(summary["rows"], len(self.records))
        self.assertEqual(summary["candidates"], sum(candidates))
        self.assertEqual(summary["not_candidate"], len(self.records) - sum(candidates))
        self.assertEqual(summary["decomposed"] + summary["needs_review"], sum(candidates))
        self.assertEqual([row["candidate"] for row in rows], candidates)
        self.assertGreater(summary["decomposed"], 0)
        self.assertGreater(summary["needs_review"], 0)
        self.assertEqual([row["record"] for row in rows], self.records)
        self.assertEqual([row["line"] for row in rows], list(range(1, len(self.records) + 1)))
        self.assertEqual(b"".join(row["raw_line"].encode() for row in rows), self.data)
        self.assertTrue(all(not row["solver_eligible"] for row in rows))
        for row in rows:
            if row["status"] != "decomposed":
                self.assertEqual(row["branches"], [])
        duplicate = encoded(self.patent) * 2
        pair = subject.catalog(duplicate)
        self.assertEqual([row["line"] for row in pair], [1, 2])
        self.assertEqual(pair[0]["line_sha256"], pair[1]["line_sha256"])
        self.assertTrue(subject.reconcile(duplicate, pair)["conservation"])

    def test_raw_line_retains_crlf_no_final_newline_and_unicode_separator(self):
        record = synthetic()
        record["extra"] = "\u2028\u2029"
        data = encoded(record, "\r\n") + encoded(self.patent, "")
        rows = subject.catalog(data)
        self.assertEqual(len(rows), 2)
        self.assertTrue(rows[0]["raw_line"].endswith("\r\n"))
        self.assertFalse(rows[1]["raw_line"].endswith("\n"))
        self.assertEqual(rows[0]["record"]["extra"], "\u2028\u2029")
        self.assertTrue(subject.reconcile(data, rows)["conservation"])
        self.assertEqual(subject.catalog(b""), [])

    def test_reconciliation_detects_dropped_reordered_or_modified_rows(self):
        data = encoded(self.patent) + encoded(synthetic())
        rows = subject.catalog(data)
        for altered in (rows[:1], rows[::-1]):
            with self.assertRaises(ValueError):
                subject.reconcile(data, altered)
        altered = copy.deepcopy(rows)
        altered[0]["record"]["exc"] = ["silently changed"]
        with self.assertRaises(ValueError):
            subject.reconcile(data, altered)

    def test_invalid_json_and_schema_are_reported_with_physical_line(self):
        invalid = [b"\n", b"{}\n", b"[]\n", b'{"x":1,"x":2}\n', b'{"x":NaN}\n',
                   b"\xef\xbb\xbf" + encoded(self.patent), b"\xff\n"]
        invalid.extend(encoded(dict(self.patent, **changes))
                       for changes in ({"para": True}, {"cond": "unknown"}, {"amt": 5}))
        for bad in invalid:
            with self.subTest(bad=bad[:60]), self.assertRaisesRegex(ValueError, "line 2:"):
                subject.catalog(encoded(self.patent) + bad)

    def test_cli_full_catalog_is_deterministic_and_does_not_modify_input(self):
        command = [sys.executable, str(ROOT / "scripts/decompose_compound_penalties.py")]
        first = subprocess.run(command, cwd=ROOT, capture_output=True, check=True)
        second = subprocess.run(command, cwd=ROOT, capture_output=True, check=True)
        self.assertEqual(first.stdout, second.stdout)
        self.assertEqual(first.stderr, b"")
        check = subprocess.run(command + ["--check"], cwd=ROOT, capture_output=True, check=True)
        summary = json.loads(check.stdout)
        self.assertEqual(summary["output_sha256"], hashlib.sha256(first.stdout).hexdigest())
        self.assertTrue(summary["deterministic"])
        self.assertTrue(summary["conservation"])
        self.assertEqual(subject.DEFAULT_INPUT.read_bytes(), self.data)
        self.assertEqual(len(first.stdout.split(b"\n")) - 1, len(self.records))

    def test_cli_failure_emits_no_partial_success_and_input_is_read_only(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "catalog.jsonl"
            data = encoded(self.patent) + b'{"bad":}\n'
            path.write_bytes(data)
            result = subprocess.run([sys.executable, str(ROOT / "scripts/decompose_compound_penalties.py"),
                                     "--input", str(path)], cwd=directory, capture_output=True)
            self.assertEqual(result.returncode, 2)
            self.assertEqual(result.stdout, b"")
            self.assertIn(b"line 2:", result.stderr)
            self.assertEqual(path.read_bytes(), data)


if __name__ == "__main__":
    unittest.main()
