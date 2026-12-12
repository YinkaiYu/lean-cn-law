"""Offline regression tests for the two-sided national evidence lookup."""
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
import national_tension_evidence as query


VERSION = {"pinned_mirror_commit": "a" * 40, "as_of_date": "2026-12-12"}
LAW = dict(law_id="test", title_zh="测试", sha256="b" * 64, effective_date="2020-01-01")
SKELETON = dict(VERSION, statutes=[dict(LAW, department="test")])
A = dict(article="12_1", para=2, kind="duty", what="行为甲", quote="引文甲")
B = dict(article="12", para=2, kind="prohibition", what="行为乙", quote="引文乙")
PAIR = dict(law_id="test", title_zh="测试", department="test", actor="主体",
            norm_a=A, norm_b=B, shared_bigrams=["行为"], overlap_score=1)


def item(norm, *conditions):
    loc = dict(law_id="test", article=norm["article"], path="2", idx=1, line_no=8, source_file="test.md")
    rules = [dict(kind=norm["kind"], who="主 体", what=norm["what"], quote=norm["quote"],
                  cond=[cond], exc=["例外"], when="期限", amt="数额", scope="范围", refs=[])
             for cond in conditions]
    return dict(location=loc, rules=rules)


def lookup(*items):
    coverage = dict(VERSION, totals=dict(statutes_total=1, paragraphs_covered=len(items),
                                        norms_compiled=sum(len(i["rules"]) for i in items)))
    return query.build_index(SKELETON, coverage, iter([VERSION, LAW, *items]))


class EvidenceTests(unittest.TestCase):
    def test_multiple_rules_same_paragraph_and_reversal(self):
        a = item(A, "乙", "甲")
        a["rules"].append(dict(a["rules"][0], quote="引文甲附加"))
        b = item(B, "丙")
        row = query.evidence(PAIR, *lookup(a, b))
        a["rules"].reverse()
        self.assertEqual(row, query.evidence(PAIR, *lookup(b, a)))
        self.assertEqual(row["evidence_a"]["status"], "ambiguous")
        self.assertCountEqual([m["cond"] for m in row["evidence_a"]["matches"]], [["甲"], ["乙"]])
        self.assertEqual(row["evidence_b"]["status"], "unique")
        match, = row["evidence_b"]["matches"]
        self.assertEqual(match, dict(b["location"], **b["rules"][0], para=2,
                                     sha256=LAW["sha256"], effective_date=LAW["effective_date"]))

    def test_no_fallback_or_cross_side_inference(self):
        index = lookup(item(A, "甲"), item(B, "乙"))
        for field, value in (("article", "12"), ("para", 1), ("kind", "power"),
                             ("what", "行为乙"), ("quote", "引文")):
            row = query.evidence(dict(PAIR, norm_a=dict(A, **{field: value})), *index)
            self.assertEqual(row["evidence_a"], {"status": "missing", "matches": []})
            self.assertEqual(row["evidence_b"]["status"], "unique")
        for change in (dict(actor="他人"), dict(law_id="other")):
            row = query.evidence(dict(PAIR, **change), *index)
            for side in ("a", "b"):
                self.assertEqual(row["evidence_" + side]["status"], "missing")

    def test_bad_inputs(self):
        index = lookup(item(A, "甲"))
        for change in (dict(norm_a=dict(A, para=True)), dict(overlap_score=float("nan")),
                       dict(pinned_mirror_commit="c" * 40), dict(title_zh="错配")):
            with self.assertRaises(ValueError):
                query.evidence(dict(PAIR, **change), *index)
        with self.assertRaises(ValueError):
            json.loads('{"actor":"a","actor":"b"}', object_pairs_hook=query.distinct_fields)
        with self.assertRaisesRegex(ValueError, "edition"):
            query.build_index(SKELETON, VERSION, iter([dict(VERSION, as_of_date="2000-01-01")]))

    def test_duplicate_or_empty_item_is_not_missing_evidence(self):
        for items in ([item(A)], [item(A, "甲"), item(A, "乙")]):
            with self.assertRaisesRegex(ValueError, "duplicate or empty"):
                lookup(*items)

    def test_id_includes_unprojected_metadata(self):
        index = lookup(item(A, "甲"))
        row = query.evidence(PAIR, *index)
        raw = json.dumps(PAIR, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)
        self.assertEqual(row["candidate_id"], sha256(raw.encode("utf-8")).hexdigest())
        self.assertNotEqual(row["candidate_id"], query.evidence(dict(PAIR, extra="甲"), *index)["candidate_id"])
        self.assertEqual(row["norm_a"], A)
        self.assertEqual(row["norm_b"], B)


@unittest.skipUnless((ROOT / ".lake/build/lib/lean/CnLawNational.olean").is_file(),
                     "run lake build CnLawNational for the full offline regression")
class NationalTests(unittest.TestCase):
    def test_both_ends_and_reversed_candidate_file(self):
        command = [sys.executable, query.__file__]
        lines = query.CANDIDATES.read_bytes().splitlines(keepends=True)
        output = subprocess.check_output(command)
        with TemporaryDirectory() as tmp:
            reverse = Path(tmp) / "reverse.jsonl"
            reverse.write_bytes(b"".join(reversed(lines)))
            self.assertTrue(output == subprocess.check_output([*command, reverse]))

        originals = {}
        for candidate in map(json.loads, lines):
            raw = json.dumps(candidate, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)
            originals[sha256(raw.encode("utf-8")).hexdigest()] = candidate
        self.assertEqual(len(originals), len(lines))
        rows = list(map(json.loads, output.splitlines()))
        self.assertEqual([r["candidate_id"] for r in rows], sorted(originals))
        positions = set()
        for row in rows:
            original = originals[row["candidate_id"]]
            self.assertEqual({k: row[k] for k in original}, original)
            for side in ("a", "b"):
                evidence = row["evidence_" + side]
                self.assertEqual(evidence["status"], "unique")
                match, = evidence["matches"]
                endpoint = original["norm_" + side]
                self.assertEqual({k: match[k] for k in endpoint}, endpoint)
                self.assertEqual((match["law_id"], match["who"]), (original["law_id"], original["actor"]))
                self.assertTrue({"cond", "exc", "when", "scope", "amt", "refs"} <= match.keys())
                self.assertTrue(match["source_file"] and match["line_no"] > 0)
                positions.add((match["section_id"], match["para"]))
        self.assertTrue({("cn_08_001#art276_1", 3), ("cn_05_001#body", 25),
                         ("cn_05_001#body", 21)} <= positions)


if __name__ == "__main__":
    unittest.main()
