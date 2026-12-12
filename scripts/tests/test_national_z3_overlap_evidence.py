"""Inclusive boundary overlap requires evidence for both local branches."""

from __future__ import annotations

import importlib.util
import json
import sys
import unittest
from fractions import Fraction
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
import national_z3_sweep as z3s  # noqa: E402

HAS_Z3 = importlib.util.find_spec("z3") is not None
CULTURE = (
    "违法所得五千元以上的，并处违法所得两倍以上五倍以下罚款；"
    "没有违法所得或者违法所得五千元以下的，可以处一万元以下的罚款；"
)
IIT = (
    "（四）财产租赁所得，每次收入不超过四千元的，减除费用八百元；"
    "四千元以上的，减除百分之二十的费用，其余额为应纳税所得额。"
)
CULTURE_KEY = ("公共文化服务保障法", "cn_04_064", 62)
IIT_KEY = ("个人所得税法", "cn_05_002", 6)


class LocalEvidenceTests(unittest.TestCase):
    def test_comparison_spans_must_belong_to_pair(self) -> None:
        prefix = "费用五千元以上的，登记；费用五千元以下的，登记。\n"
        full = prefix + CULTURE
        args = (*CULTURE_KEY[:2], "62", "yuan", Fraction(5000), full)
        comps = []
        for op, token in ((">=", "五千元以上"), ("<=", "五千元以下")):
            for offset in (0, len(prefix)):
                start = full.index(token, offset)
                comps.append((op, "yuan", Fraction(5000), start, start + len(token), token))
        self.assertEqual(z3s._inclusive_overlap_evidence(*args, comps), [comps[1], comps[3]])
        self.assertIsNone(z3s._inclusive_overlap_evidence(*args, comps[:1] + comps[2:]))


@unittest.skipUnless(HAS_Z3, "install scripts/search-requirements.txt")
class InclusiveOverlapTests(unittest.TestCase):
    def scan(self, key, *paragraphs):
        title, law_id, ano = key
        art = SimpleNamespace(source_file=f"法律/{title}/第{ano:03d}条.md", paragraphs=[
            SimpleNamespace(para_no=i, text=text, items=[])
            for i, text in enumerate(paragraphs, 1)
        ])
        statute = SimpleNamespace(short_title=title, department="fixture", articles={ano: art})
        meta = {title: {"law_id": law_id, "effective_date": "2000-01-01",
                        "mirror_path": f"法律/{title}"}}
        catalog = dict(numeric_catalog_rows=0, numeric_catalog_laws=0,
                       numeric_catalog_article_keys=set(), tension_candidates_rows=0,
                       tension_period_pairs_screened=0)
        loader = SimpleNamespace(load_live_300_complete=lambda _: [statute])
        with patch.dict(sys.modules, {"build_national_skeleton": loader}), patch.multiple(
            z3s, load_index_map=lambda: meta, load_semantic_audit_records=lambda: [],
            load_catalog_stats=lambda: catalog,
        ):
            result = z3s.run_national_z3_sweep(Path("unused"))
        return ([f for f in result["findings"] if f["kind"] == "boundary-overlap"],
                result["summary"]["continuous_overlaps_filtered"])

    def test_low_level_evidence(self) -> None:
        for lo, hi, lm, hm, conflict, continuous in (
            (None, None, "", "", False, False),
            (None, None, "discretionary", "mandatory", False, False),
            (None, 5, "discretionary", "mandatory", False, False),
            (5, None, "mandatory", "discretionary", False, False),
            (5, 5, "", "", False, False),
            (5, 5, "mandatory", "", False, False),
            (5, 5, "mandatory", "mandatory", False, True),
            (5, 5, "discretionary", "mandatory", True, False),
            (5, 7, "mandatory", "mandatory", True, False),
            (5, 7, "", "", True, False),
        ):
            with self.subTest(lo=lo, hi=hi, lm=lm, hm=hm):
                result = z3s.z3_solve_boundary_overlap(
                    Fraction(10), lo_val_at_thr=lo, hi_val_at_thr=hi,
                    lo_modality=lm, hi_modality=hm,
                )
                self.assertEqual(result, dict(overlap_sat=True, witness="10",
                    continuous_harmless=continuous, substantive_conflict=conflict,
                    patch_verified=True))

    def test_existing_models(self) -> None:
        rows, continuous = self.scan(CULTURE_KEY, CULTURE)
        self.assertEqual(len(rows), 1)
        self.assertEqual(continuous, [])
        row = rows[0]
        self.assertEqual(row["words"], CULTURE)
        self.assertEqual(row["z3_status"], "sat_counterexample")
        self.assertEqual(row["basis"], "proved")
        self.assertEqual(row["id"], z3s.canonical_finding_id(
            "z3|class_c_ovl|cn_04_064|art62|yuan|5000"))
        witness = json.loads(row["z3_witness"])
        self.assertEqual(sorted(witness["matched_tokens"]), ["五千元以上", "五千元以下"])
        self.assertEqual(witness["branch_modalities"], ["mandatory", "discretionary"])
        self.assertEqual(witness["overlap_value"], "5000")
        self.assertTrue(witness["patch_disjoint_verified"])
        self.assertEqual(self.scan(IIT_KEY, IIT), ([], [{
            "law": "个人所得税法", "article": "6", "threshold": "4000元",
            "reason": "Z3 证明两分支在 4,000 元处输出恒等（4000-800 = 4000×80% = 3,200 元），属无害连续重叠，自动滤除。",
        }]))

    def test_unrelated_equal_values_do_not_change_valid_finding(self) -> None:
        base = self.scan(CULTURE_KEY, CULTURE)
        extra = "费用五千元以上的，书面登记；费用五千元以下的，书面登记。"
        actual = self.scan(CULTURE_KEY, extra, CULTURE, extra)
        self.assertEqual(json.dumps(actual, ensure_ascii=False), json.dumps(base, ensure_ascii=False))

    def test_unproved_pairs_are_not_findings_or_continuity(self) -> None:
        for key, paragraphs in (
            (("测试法", "fixture", 1), ("期限十日以上的，书面登记；期限十日以下的，书面登记。",)),
            (CULTURE_KEY, ("期限五千日以上的，登记；期限五千日以下的，登记。",)),
            ((CULTURE_KEY[0], "wrong", 62), (CULTURE,)),
            (("测试法", CULTURE_KEY[1], 62), (CULTURE,)),
            ((CULTURE_KEY[0], CULTURE_KEY[1], 63), (CULTURE,)),
            (CULTURE_KEY, ("费用五千元以上的，登记；费用五千元以下的，登记。另可以处一万元罚款，并处两倍罚款。",)),
            (CULTURE_KEY, (CULTURE.replace("两倍", "三倍"),)),
            (CULTURE_KEY, (CULTURE.replace("可以处", "应当处"),)),
            (CULTURE_KEY, (CULTURE.replace("可以处一万元以下的罚款；", "书面登记；"),)),
            (CULTURE_KEY, tuple(CULTURE.split("；", 1))),
            (CULTURE_KEY, ("非" + CULTURE,)),
            (IIT_KEY, (IIT.replace("八百元", "九百元"),)),
            (IIT_KEY, (IIT.replace("百分之二十", "百分之三十"),)),
            (IIT_KEY, (IIT.replace("减除费用八百元", "书面登记"),)),
            (IIT_KEY, (IIT.replace("财产租赁所得", "其他所得"),)),
            ((IIT_KEY[0], "wrong", 6), (IIT,)),
        ):
            with self.subTest(key=key, paragraphs=paragraphs):
                self.assertEqual(self.scan(key, *paragraphs), ([], []))


if __name__ == "__main__":
    unittest.main()
