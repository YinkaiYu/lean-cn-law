#!/usr/bin/env python3
"""Unit tests for Phase 2 State Council administrative regulations static audit (`scripts/admin_reg_batch_audit.py`).

Covers:
  - All 5 fault families (`refToInactive` incl. enactment clause, cross-tier upper-law `danglingRef`
    article & paragraph, `designationGap` / `duplicateDesignation`, `punctuation` incl. mixed-paren
    coalescing, `staleName`, and cross-tier `conflictingDefinition` with non-greedy term capture)
  - Anti-false-positive filters (repeal clauses, `本条例施行前` transitional clauses, `劳动合同法`,
    `军队生态环境保护部门`, ASCII `1)` list markers, and 1980s `para.items[1:]` `前款` guard)
  - Unnumbered `全文.md` regulation scanning
  - Lean 4 certificate generation (both unchunked <= 32 and chunked > 32 with right-associated
    `list_all_append`, `DanglingParaWitness`, zero `sorry`/`maxRecDepth`, and `sync_registry` scanner parity)
  - Offline verification of committed Phase 2 deliverables (`verify_committed_artifacts`)
"""

from __future__ import annotations

import csv
import io
import json
import sys
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest import mock

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

import admin_reg_batch_audit as arba  # noqa: E402
import national_batch_audit as nba  # noqa: E402
import sync_registry as sr  # noqa: E402
from parsers import Article, Paragraph  # noqa: E402


def _make_upper_law(short: str, texts: dict[int, list[str]]) -> nba.StatuteRecord:
    arts = {
        n: Article(
            law_id=short,
            article_no=n,
            header_raw=f"第{n}条",
            paragraphs=[Paragraph(para_no=idx + 1, text=t, line_no=idx + 1) for idx, t in enumerate(paras)],
            open_texture=[],
            source_file=f"法律/{short}/第{n:03d}条.md",
            line_no=1,
        )
        for n, paras in texts.items()
    }
    return nba.StatuteRecord(
        serial=1,
        department="民法商法",
        title=f"中华人民共和国{short}",
        short_title=short,
        mirror_path=f"法律/{short}",
        catalog_effective="2025-01-01",
        catalog_repeal="",
        mirror_effective="2025-01-01",
        date_source="readme",
        repealed_in_mirror=False,
        sha256="0" * 64,
        articles=arts,
    )


def _make_admin_reg(
    short: str,
    texts: dict[int, list[tuple[str, list[str]]]],
    *,
    is_unnumbered: bool = False,
    duplicate_articles: list[tuple[Article, Article]] | None = None,
) -> arba.AdminRegRecord:
    arts = {
        n: Article(
            law_id=short,
            article_no=n,
            header_raw=f"第{n}条" if n != 0 else "全文",
            paragraphs=[
                Paragraph(
                    para_no=0 if is_unnumbered or n == 0 else idx + 1,
                    text=ptxt,
                    items=list(pitems),
                    line_no=idx + 1,
                )
                for idx, (ptxt, pitems) in enumerate(paras)
            ],
            open_texture=[],
            source_file=f"行政法规/{short}/{'全文.md' if is_unnumbered else f'第{n:03d}条.md'}",
            line_no=1,
        )
        for n, paras in texts.items()
    }
    return arba.AdminRegRecord(
        path=f"行政法规/{short}",
        title=short,
        short_title=short,
        status="in_force",
        reconciliation_reason="official_match_exact_effective",
        effective="2025-01-01",
        promulgated="2025-01-01",
        issuer="国务院",
        doc_no="",
        has_full_text=is_unnumbered,
        has_pending_amendment=False,
        body_sha256="1" * 64,
        articles=arts,
        duplicate_articles=list(duplicate_articles or []),
        is_unnumbered=is_unnumbered,
    )


class AdminRegStaticAuditTests(unittest.TestCase):
    def test_all_fault_families_and_cross_tier_checks(self) -> None:
        upper = [
            _make_upper_law(
                "著作权法",
                {
                    1: ["为了保护文学、艺术和科学作品作者的著作权，制定本法。"],
                    16: ["使用改编、翻译已有作品而产生的作品进行出版，应当取得著作权人许可。"],
                },
            ),
            _make_upper_law(
                "台湾同胞投资保护法",
                {
                    2: [
                        "台湾同胞投资适用本法。",
                        "本法所称台湾同胞投资是指台湾同胞在大陆举办企业等投资活动。",
                    ]
                },
            ),
        ]
        reg1 = _make_admin_reg(
            "测试实施条例",
            {
                1: [("为了规范测试工作，根据《中华人民共和国固体废物污染环境防治法》，制定本条例。", [])],
                2: [("本实施条例所称台湾同胞投资是指台湾地区的公司等作为投资者在大陆的投资。", [])],
                # Skip art 3 -> designationGap (2 -> 4)
                4: [("依照《著作权法》第十六条第二款及《著作权法》第九十九条办理。", [])],
                5: [("（一)违反本条例第九十九条规定的，由工商行政管理部门处罚。", [])],
            },
        )
        faults, stats = arba.audit_admin_regs([reg1], upper, dict(nba.REPEALED_STATUTES))
        kinds = [f["kind"] for f in faults]

        self.assertEqual(kinds.count("refToInactive"), 1)
        self.assertEqual(kinds.count("designationGap"), 1)
        self.assertEqual(kinds.count("punctuation"), 1)  # coalesced mixed parens
        self.assertEqual(kinds.count("staleName"), 1)
        self.assertEqual(kinds.count("conflictingDefinition"), 1)
        self.assertEqual(kinds.count("danglingRef"), 3)  # upper para + upper art + self art

        enact_fault = next(f for f in faults if f["kind"] == "refToInactive")
        self.assertTrue(enact_fault["proof_meta"]["in_enactment_clause"])
        self.assertIn("【制定依据】", enact_fault["explanation"])

        def_fault = next(f for f in faults if f["kind"] == "conflictingDefinition")
        # Non-greedy term regex must capture "台湾同胞投资", NOT "台湾同胞投资是"
        self.assertIn("「台湾同胞投资」", def_fault["words"])
        self.assertNotIn("「台湾同胞投资是」", def_fault["words"])

        self.assertEqual(stats["enactment_repealed_hits"], 1)

    def test_anti_false_positive_filters_and_unnumbered_fulltext(self) -> None:
        upper = [_make_upper_law("劳动合同法", {46: ["用人单位应当向劳动者支付经济补偿。"]})]
        reg = _make_admin_reg(
            "反误报测试规定",
            {
                1: [("本条例自施行之日起，《中华人民共和国合同法》同时废止。", [])],
                2: [("本条例施行前依照《中华人民共和国继承法》订立的协议继续有效。", [])],
                3: [("用人单位应当依照劳动合同法第四十六条履行义务。", [])],
                4: [("军队生态环境保护部门依法监督，1) 应当书面备案。", [])],
                5: [(
                    "进入水域的船舶应当遵守：",
                    [
                        "(一)提前申报；",
                        "(二)按时报告；",
                        "(三)前款所报时间如有变化，应当随时报告。",
                    ],
                )],
            },
        )
        # Unnumbered 全文.md regulation still scanned for refToInactive
        unnumbered_reg = _make_admin_reg(
            "无条号全文通知",
            {0: [("外商投资企业应适用《中华人民共和国营业税暂行条例》。", [])]},
            is_unnumbered=True,
        )

        faults, stats = arba.audit_admin_regs([reg, unnumbered_reg], upper, dict(nba.REPEALED_STATUTES))
        # Only the unnumbered regulation's 营业税暂行条例 ref should remain
        self.assertEqual([f["short_title"] for f in faults], ["无条号全文通知"])
        self.assertEqual([f["kind"] for f in faults], ["refToInactive"])
        self.assertGreaterEqual(stats["filter_stats"].get("repeal_declaration_filtered", 0), 1)
        self.assertGreaterEqual(stats["filter_stats"].get("transitional_ref_filtered", 0), 1)
        self.assertGreaterEqual(stats["filter_stats"].get("ascii_list_paren_filtered", 0), 1)

    def test_lean_certificate_generation_unchunked_and_chunked(self) -> None:
        registry = {
            "合同法": {"full": "中华人民共和国合同法", "repealed_on": "2021-01-01", "repealed_int": 20210101, "by": "民法典"}
        }
        stats = {
            "mirror_directories_total": 716,
            "lock_status_counts": {"in_force": 584, "amended": 15, "repealed": 99, "undetermined": 18},
            "live_admin_regs_scanned": 584,
            "total_articles_scanned": 22177,
        }
        # 5 witnesses -> chunk_size=32 emits unchunked, chunk_size=2 emits right-associated chunks
        faults = [
            {
                "id": f"fid{i}",
                "kind": "refToInactive",
                "basis": "proved",
                "proof_meta": {"type": "repealed_statute", "source_statute": f"测试条例{i}", "target_statute": "合同法"},
            }
            for i in range(5)
        ] + [
            {
                "id": "dp1",
                "kind": "danglingRef",
                "basis": "proved",
                "proof_meta": {
                    "type": "dangling_para",
                    "source_statute": "地方志工作条例",
                    "target_statute": "著作权法",
                    "target_art": "16",
                    "target_para": 2,
                    "actual_paras": 1,
                },
            }
        ]

        lean_small = arba.generate_lean_certificate(faults, stats, registry, chunk_size=32)
        self.assertNotIn("repealedCitationWitnesses_chunk_0", lean_small)
        self.assertIn("DanglingParaWitness", lean_small)
        self.assertIn("theorem all_dangling_para_verified", lean_small)

        lean_chunked = arba.generate_lean_certificate(faults, stats, registry, chunk_size=2)
        self.assertIn("repealedCitationWitnesses_chunk_0", lean_chunked)
        self.assertIn("repealedCitationWitnesses_chunk_2", lean_chunked)
        self.assertIn("list_all_append h0 (list_all_append h1 (h2))", lean_chunked)
        for token in ("sorry", "admit", "native_decide", "maxRecDepth"):
            self.assertNotIn(token, lean_chunked)

        # Public theorem scanner must match EXPECTED_THEOREMS and ignore `private theorem list_all_append`
        scanned = sr.scan_public_theorems_in_source(lean_chunked)
        self.assertEqual(sorted(scanned), sorted(f"{arba.LEAN_MODULE}.{t}" for t in arba.EXPECTED_THEOREMS))

    def test_parse_admin_reg_articles_fulltext_fallback(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            d = mirror / "行政法规" / "示范全文通知"
            d.mkdir(parents=True)
            (d / "全文.md").write_text(
                "<!-- INFO END -->\n\n# 示范全文通知\n\n一、关于税种问题\n本通知适用《中华人民共和国营业税暂行条例》。\n",
                encoding="utf-8",
                newline="\n",
            )
            art_map, dups, is_unnumbered, _ = arba._parse_admin_reg_articles(mirror, d, "示范全文通知")
            self.assertTrue(is_unnumbered)
            self.assertEqual(dups, [])
            self.assertIn(0, art_map)
            matching_paras = [p for p in art_map[0].paragraphs if "营业税暂行条例" in p.text]
            self.assertEqual(len(matching_paras), 1)
            self.assertEqual(matching_paras[0].para_no, 0)
            self.assertEqual(matching_paras[0].line_no, 6)

            reg = arba.AdminRegRecord(
                path="行政法规/示范全文通知",
                title="示范全文通知",
                short_title="示范全文通知",
                status="in_force",
                reconciliation_reason="official_match_exact_effective",
                effective="1994-01-01",
                promulgated="1994-01-01",
                issuer="国务院",
                doc_no="",
                has_full_text=True,
                has_pending_amendment=False,
                body_sha256="2" * 64,
                articles=art_map,
                duplicate_articles=dups,
                is_unnumbered=True,
            )
            faults, stats = arba.audit_admin_regs([reg], [], dict(nba.REPEALED_STATUTES))
            self.assertEqual(len(faults), 1)
            self.assertEqual(stats["unnumbered_text_lines_scanned"], 2)
            self.assertEqual(stats["total_paragraphs_scanned"], 0)

            stub_mutation = {"total_seeded": 0, "total_caught": 0, "overall_recall": 1.0}
            csv_bytes, jsonl_bytes, *_ = arba.build_exports_payload(
                faults, stats, stub_mutation, dict(nba.REPEALED_STATUTES)
            )
            csv_rows = list(csv.DictReader(io.StringIO(csv_bytes.decode("utf-8"))))
            jsonl_rows = [json.loads(line) for line in jsonl_bytes.decode("utf-8").splitlines() if line.strip()]
            self.assertEqual(csv_rows[0]["citation"], "《示范全文通知》全文（第6行）")
            self.assertEqual(jsonl_rows[0]["citation"], "《示范全文通知》全文（第6行）")
            self.assertNotRegex(csv_rows[0]["citation"], r"全文第\d+款")
            self.assertTrue(csv_rows[0]["official_url"].endswith("/行政法规/示范全文通知/全文.md#L6"))

    def test_in_range_missing_dangling_art_is_mechanical_and_witness_audit_fail_closed(self) -> None:
        upper = [_make_upper_law("测试上位法", {1: ["第一条。"], 3: ["第三条。"]})]
        reg = _make_admin_reg(
            "缺号测试条例",
            {1: [("依照《测试上位法》第二条及《测试上位法》第九条办理。", [])]},
        )
        faults, stats = arba.audit_admin_regs([reg], upper, {})
        by_target = {f["proof_meta"]["target_art"]: f for f in faults if f["kind"] == "danglingRef"}
        self.assertEqual(set(by_target), {"2", "9"})
        self.assertEqual(by_target["2"]["basis"], "mechanical")
        self.assertEqual(by_target["9"]["basis"], "proved")

        stub_mutation = {"total_seeded": 0, "total_caught": 0, "overall_recall": 1.0}
        csv_bytes, _, _, _, lean_bytes = arba.build_exports_payload(faults, stats, stub_mutation, {})
        csv_rows = {r["id"]: r for r in csv.DictReader(io.StringIO(csv_bytes.decode("utf-8")))}
        self.assertEqual(csv_rows[by_target["2"]["id"]]["basis"], "mechanical")
        self.assertEqual(csv_rows[by_target["2"]["id"]]["lean_decl"], "")
        self.assertEqual(csv_rows[by_target["9"]["id"]]["basis"], "proved")
        self.assertEqual(
            csv_rows[by_target["9"]["id"]]["lean_decl"],
            "CnLaw.Generated.AdminRegAudit.all_dangling_out_of_range_verified",
        )

        # Missing proved ID in Lean witness list must fail closed
        fake_proved_row = dict(csv_rows[by_target["2"]["id"]])
        fake_proved_row["basis"] = "proved"
        fake_proved_row["lean_decl"] = "CnLaw.Generated.AdminRegAudit.all_dangling_out_of_range_verified"
        with self.assertRaisesRegex(ValueError, "missing from Lean witness list for"):
            arba.verify_rows_against_lean_witnesses([fake_proved_row], lean_bytes.decode("utf-8"))

        # Fake paragraph citation on unnumbered 全文 must fail closed
        bad_citation_row = dict(csv_rows[by_target["2"]["id"]])
        bad_citation_row["citation"] = "《测试》全文第9款"
        with self.assertRaisesRegex(ValueError, "Fabricated unnumbered paragraph citation found"):
            arba.verify_rows_against_lean_witnesses([bad_citation_row], lean_bytes.decode("utf-8"))

    def test_conflicting_definition_order_independent(self) -> None:
        upper = [
            _make_upper_law(
                "测试定义上位法",
                {2: ["本法所称重点排污单位，是指纳入重点排污单位名录的企业。"]},
            )
        ]
        reg_same = _make_admin_reg(
            "甲相同定义条例",
            {
                1: [("第一条为了规范行为，制定本条例。", [])],
                2: [("本条例所称重点排污单位，是指纳入重点排污单位名录的企业。", [])],
            },
        )
        reg_diff = _make_admin_reg(
            "乙差异定义条例",
            {
                1: [("第一条为了规范行为，制定本条例。", [])],
                2: [("本条例所称重点排污单位，是指年排放污染物超过法定标准的企业。", [])],
            },
        )

        faults_ab, stats_ab = arba.audit_admin_regs([reg_same, reg_diff], upper, {})
        faults_ba, stats_ba = arba.audit_admin_regs([reg_diff, reg_same], upper, {})
        self.assertEqual(len(faults_ab), 1)
        self.assertEqual(len(faults_ba), 1)
        self.assertEqual(stats_ab["cross_tier_divergent_terms"], 1)
        self.assertEqual(stats_ba["cross_tier_divergent_terms"], 1)
        self.assertEqual(faults_ab[0]["id"], faults_ba[0]["id"])
        self.assertEqual(faults_ab[0]["citation"], faults_ba[0]["citation"])
        self.assertEqual(faults_ab[0]["short_title"], "乙差异定义条例")

    def test_seeded_mutation_exact_expected_id_intersection_rejects_collateral_masking(self) -> None:
        regs = [
            _make_admin_reg(
                f"合成基准条例{i:02d}",
                {
                    n: [(
                        "依照本条例第十条的规定执行。" if n == 1 else f"第{n}条测试条文内容。",
                        [],
                    )]
                    for n in range(1, 17)
                },
            )
            for i in range(50)
        ]
        clean = arba.run_seeded_mutation_benchmark(regs, [], dict(nba.REPEALED_STATUTES))
        self.assertEqual(clean["matching_mode"], "exact_expected_id_intersection")
        self.assertEqual(clean["total_seeded"], 250)
        self.assertEqual(clean["total_caught"], 250)
        self.assertEqual(clean["overall_recall"], 1.0)

        # Collateral hits from deleting art 10 (50 extra `本条例第十条` danglingRefs)
        # must NOT mask dropping one injected 9999 fault.
        orig_audit = arba.audit_admin_regs
        dropped_one = False

        def patched_audit(
            admin_regs: list[arba.AdminRegRecord],
            upper_statutes: list[nba.StatuteRecord],
            repealed_registry: dict[str, dict[str, Any]],
        ) -> tuple[list[dict[str, Any]], dict[str, Any]]:
            nonlocal dropped_one
            faults, stats = orig_audit(admin_regs, upper_statutes, repealed_registry)
            if not dropped_one:
                target = next(
                    (
                        f["id"]
                        for f in faults
                        if f["kind"] == "danglingRef"
                        and f["short_title"] == "合成基准条例00"
                        and f["proof_meta"].get("target_art") == "9999"
                    ),
                    None,
                )
                if target is not None:
                    dropped_one = True
                    return [f for f in faults if f["id"] != target], stats
            return faults, stats

        with mock.patch.object(arba, "audit_admin_regs", side_effect=patched_audit):
            masked = arba.run_seeded_mutation_benchmark(regs, [], dict(nba.REPEALED_STATUTES))

        self.assertEqual(masked["by_kind"]["danglingRef"]["caught"], 49)
        self.assertEqual(masked["total_caught"], 249)
        self.assertLess(masked["overall_recall"], 1.0)

    def test_duplicate_designation_detected_before_dict_dedup(self) -> None:
        with tempfile.TemporaryDirectory() as tmp:
            mirror = Path(tmp)
            d = mirror / "行政法规" / "重复条号条例"
            d.mkdir(parents=True)
            (d / "全文.md").write_text(
                "<!-- INFO END -->\n"
                "# 重复条号条例\n"
                "第一条 第一条正文。\n"
                "第二条 第一处第二条正文。\n"
                "第三条 第三条正文。\n"
                "第二条 第二处第二条正文。\n",
                encoding="utf-8",
                newline="\n",
            )
            art_map, dups, is_unnumbered, _ = arba._parse_admin_reg_articles(mirror, d, "重复条号条例")
            self.assertFalse(is_unnumbered)
            self.assertEqual(len(dups), 1)
            self.assertIn("第一处第二条正文", art_map[2].full_text)
            self.assertEqual(dups[0][0].line_no, 4)
            self.assertEqual(dups[0][1].line_no, 6)

            reg = arba.AdminRegRecord(
                path="行政法规/重复条号条例",
                title="重复条号条例",
                short_title="重复条号条例",
                status="in_force",
                reconciliation_reason="official_match_exact_effective",
                effective="2025-01-01",
                promulgated="2025-01-01",
                issuer="国务院",
                doc_no="",
                has_full_text=True,
                has_pending_amendment=False,
                body_sha256="3" * 64,
                articles=art_map,
                duplicate_articles=dups,
                is_unnumbered=False,
            )
            faults, _ = arba.audit_admin_regs([reg], [], {})
            dup_faults = [f for f in faults if f["kind"] == "duplicateDesignation"]
            self.assertEqual(len(dup_faults), 1)
            self.assertEqual(dup_faults[0]["basis"], "mechanical")
            self.assertIn("全文.md:4", dup_faults[0]["explanation"])
            self.assertIn("全文.md:6", dup_faults[0]["explanation"])

    def test_lean_witness_verifier_rejects_orphan_chunk_and_tampered_theorem(self) -> None:
        registry = {
            "合同法": {"full": "中华人民共和国合同法", "repealed_on": "2021-01-01", "repealed_int": 20210101, "by": "民法典"}
        }
        stats = {
            "mirror_directories_total": 716,
            "lock_status_counts": {"in_force": 584, "amended": 15, "repealed": 99, "undetermined": 18},
            "live_admin_regs_scanned": 584,
            "total_articles_scanned": 22155,
        }
        reg = _make_admin_reg(
            "分块见证测试条例",
            {i + 1: [("应当适用《中华人民共和国合同法》。", [])] for i in range(5)},
        )
        faults, audit_stats = arba.audit_admin_regs([reg], [], registry)
        self.assertEqual(len(faults), 5)
        stub_mutation = {"total_seeded": 0, "total_caught": 0, "overall_recall": 1.0}
        csv_bytes, *_ = arba.build_exports_payload(faults, audit_stats, stub_mutation, registry)
        rows = list(csv.DictReader(io.StringIO(csv_bytes.decode("utf-8"))))

        lean_chunked = arba.generate_lean_certificate(faults, stats, registry, chunk_size=2)
        arba.verify_rows_against_lean_witnesses(rows, lean_chunked)

        orphan_chunk_lean = lean_chunked.replace(
            "def repealedCitationWitnesses : List RepealedCitationWitness := repealedCitationWitnesses_chunk_0 ++ (repealedCitationWitnesses_chunk_1 ++ (repealedCitationWitnesses_chunk_2))",
            "def repealedCitationWitnesses : List RepealedCitationWitness := repealedCitationWitnesses_chunk_0",
        )
        self.assertNotEqual(orphan_chunk_lean, lean_chunked)
        with self.assertRaisesRegex(ValueError, "missing from Lean witness list for"):
            arba.verify_rows_against_lean_witnesses(rows, orphan_chunk_lean)

        tampered_thm_lean = lean_chunked.replace(
            "theorem all_repealed_citations_verified :\n    repealedCitationWitnesses.all",
            "theorem all_repealed_citations_verified :\n    repealedCitationWitnesses_chunk_0.all",
        )
        self.assertNotEqual(tampered_thm_lean, lean_chunked)
        with self.assertRaisesRegex(ValueError, "must quantify over 'repealedCitationWitnesses'"):
            arba.verify_rows_against_lean_witnesses(rows, tampered_thm_lean)

        tampered_pred_lean = lean_chunked.replace(
            "fun w => w.actualParas < w.citedPara",
            "fun _ => true",
        )
        self.assertNotEqual(tampered_pred_lean, lean_chunked)
        with self.assertRaisesRegex(ValueError, "must verify predicate"):
            arba.verify_rows_against_lean_witnesses(rows, tampered_pred_lean)

    def test_self_chain_member_dangling_paragraph_detected_and_counted_once(self) -> None:
        reg_tail_para = _make_admin_reg(
            "链尾款号越界条例",
            {
                1: [("依据本条例第二条、第三条第二款办理。", [])],
                2: [("第二条正文。", [])],
                3: [("第三条仅有第一款。", [])],
            },
        )
        faults1, stats1 = arba.audit_admin_regs([reg_tail_para], [], {})
        self.assertEqual(stats1["total_references_checked"], 2)
        self.assertEqual(len(faults1), 1)
        self.assertEqual(faults1[0]["kind"], "danglingRef")
        self.assertEqual(faults1[0]["basis"], "proved")
        self.assertEqual(faults1[0]["proof_meta"]["type"], "dangling_para")
        self.assertEqual(faults1[0]["proof_meta"]["target_art"], "3")
        self.assertEqual(faults1[0]["proof_meta"]["target_para"], 2)
        self.assertEqual(faults1[0]["proof_meta"]["actual_paras"], 1)

        reg_both_para = _make_admin_reg(
            "链首尾款号条例",
            {
                1: [("依据本条例第二条第一款、第三条第二款办理。", [])],
                2: [("第二条第一款。", [])],
                3: [("第三条仅有第一款。", [])],
            },
        )
        faults2, stats2 = arba.audit_admin_regs([reg_both_para], [], {})
        self.assertEqual(stats2["total_references_checked"], 2)
        self.assertEqual(len(faults2), 1)
        self.assertEqual(faults2[0]["kind"], "danglingRef")
        self.assertEqual(faults2[0]["proof_meta"]["target_art"], "3")
        self.assertEqual(faults2[0]["proof_meta"]["target_para"], 2)

    def test_self_chain_reference_not_double_counted(self) -> None:
        reg_chain_only = _make_admin_reg(
            "链式援引计数条例",
            {
                1: [("依据本条例第二条、第三条办理。", [])],
                2: [("第二条正文。", [])],
                3: [("第三条正文。", [])],
            },
        )
        faults1, stats1 = arba.audit_admin_regs([reg_chain_only], [], {})
        self.assertEqual(faults1, [])
        self.assertEqual(stats1["total_references_checked"], 2)

        reg_chain_and_second = _make_admin_reg(
            "链式与重复援引计数条例",
            {
                1: [("依据本条例第二条、第三条办理；违反本条例第二条的，依法处罚。", [])],
                2: [("第二条正文。", [])],
                3: [("第三条正文。", [])],
            },
        )
        faults2, stats2 = arba.audit_admin_regs([reg_chain_and_second], [], {})
        self.assertEqual(faults2, [])
        self.assertEqual(stats2["total_references_checked"], 3)

    def test_long_definition_differs_past_240_chars(self) -> None:
        prefix = "测" * 250
        upper = [
            _make_upper_law(
                "长定义上位法",
                {2: [f"本法所称特大型设施，是指{prefix}且符合甲标准的设施。"]},
            )
        ]
        reg = _make_admin_reg(
            "长定义行政法规",
            {
                1: [("第一条正文。", [])],
                2: [(f"本条例所称特大型设施，是指{prefix}且符合乙标准的设施。", [])],
            },
        )
        faults, stats = arba.audit_admin_regs([reg], upper, {})
        self.assertEqual(stats["cross_tier_divergent_terms"], 1)
        self.assertEqual([f["kind"] for f in faults], ["conflictingDefinition"])

    def test_upper_law_coverage_disclosure_excludes_decision_files(self) -> None:
        normal_upper = _make_upper_law("普通上位法", {1: ["第一条内容。"]})
        decision_upper = _make_upper_law("某决定文件", {1: ["决定正文。"]})
        decision_upper.is_decision_file = True
        reg = _make_admin_reg("覆盖口径测试条例", {1: [("第一条内容。", [])]})

        faults, stats = arba.audit_admin_regs([reg], [normal_upper, decision_upper], {})
        self.assertEqual(faults, [])
        self.assertEqual(stats["upper_live_statutes_loaded"], 2)
        self.assertEqual(stats["upper_statutes_indexed"], 1)
        self.assertEqual(stats["upper_decision_files_excluded"], 1)


class CommittedPhase2ArtifactsTests(unittest.TestCase):
    def test_committed_phase2_outputs_and_sync_registry_discovery(self) -> None:
        summary = arba.verify_committed_artifacts()
        self.assertEqual(summary["live_admin_regs_scanned"], 584)
        self.assertEqual(summary["unnumbered_admin_regs_scanned"], 22)
        self.assertEqual(summary["unnumbered_text_lines_scanned"], 2379)
        self.assertEqual(summary["upper_live_statutes_loaded"], 300)
        self.assertEqual(summary["upper_statutes_indexed"], 292)
        self.assertEqual(summary["upper_decision_files_excluded"], 8)
        self.assertEqual(summary["total_articles_scanned"], 22155)
        self.assertEqual(summary["total_paragraphs_scanned"], 33156)
        self.assertEqual(summary["total_references_checked"], 2756)
        self.assertEqual(summary["fault_counts_by_basis"], {"mechanical": 476, "proved": 58})
        self.assertEqual(summary["seeded_mutation_recall"]["matching_mode"], "exact_expected_id_intersection")
        self.assertEqual(summary["seeded_mutation_recall"]["overall_recall"], 1.0)
        self.assertEqual(summary["seeded_mutation_recall"]["total_seeded"], 250)
        self.assertEqual(summary["fault_counts_by_kind"]["danglingRef"], 1)
        self.assertGreaterEqual(summary["fault_counts_by_kind"]["refToInactive"], 50)
        self.assertEqual(summary["cross_tier_divergent_terms"], 39)


if __name__ == "__main__":
    unittest.main()
