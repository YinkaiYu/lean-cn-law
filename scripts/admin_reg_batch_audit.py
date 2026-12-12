#!/usr/bin/env python3
"""Full Deterministic Static Audit & Lean 4 Certificate Generator for State Council Administrative Regulations.

Reconciles and scans all `status == "in_force"` State Council administrative regulations
locked in `corpus/catalog/admin_regulations_lock.json` against a pinned read-only checkout
of `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` (Scheme A; zero-LLM).

Cross-checks citations and definitions against 300 live PRC national statutes loaded from
`scripts/national_batch_audit.py` (indexing 292 numbered statutes; excluding 8 `is_decision_file`
NPC Standing Committee decisions/resolutions) and the authoritative repealed registry.

Emits:
  - `results/admin_regs/faults.csv`
  - `results/admin_regs/faults.jsonl`
  - `results/admin_regs/summary.json`
  - `reports/admin_regs_static_audit.md`
  - `CnLaw/Generated/AdminRegAudit.lean`

Usage:
  python scripts/admin_reg_batch_audit.py --mirror <CHECKOUT> --write
  python scripts/admin_reg_batch_audit.py --mirror <CHECKOUT> --check
  python scripts/admin_reg_batch_audit.py --check
"""

from __future__ import annotations

import argparse
import collections
import copy
import csv
from dataclasses import dataclass, field
import json
from pathlib import Path
import re
import sys
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

import admin_reg_catalog as arc  # noqa: E402
from china_law_mirror import (  # noqa: E402
    PINNED_COMMIT,
    encode_json_bytes,
    verify_pinned_mirror,
)
import national_batch_audit as nba  # noqa: E402
from parsers import (  # noqa: E402
    ARTICLE_LABEL,
    ARTICLE_LABEL_RE,
    Article,
    ArticleNumber,
    NUMERAL,
    Paragraph,
    article_label,
    article_parts,
    china_law_article_paths,
    parse_article_label,
    parse_china_law_dir,
    parse_cn_numeral,
    parse_single_markdown,
)

AS_OF_DATE = arc.AS_OF  # "2026-12-12"
AS_OF_INT = int(AS_OF_DATE.replace("-", ""))
CHUNK_SIZE = 32

OUT_RESULTS_DIR = ROOT / "results" / "admin_regs"
OUT_REPORT_PATH = ROOT / "reports" / "admin_regs_static_audit.md"
OUT_LEAN_PATH = ROOT / "CnLaw" / "Generated" / "AdminRegAudit.lean"
CNLAW_ROOT_PATH = ROOT / "CnLaw.lean"
AXIOM_AUDIT_PATH = ROOT / "CnLaw" / "AxiomAudit.lean"

LEAN_MODULE = "CnLaw.Generated.AdminRegAudit"
EXPECTED_THEOREMS = (
    "catalog_partition_sound",
    "repealed_registry_dates_valid",
    "all_repealed_citations_verified",
    "all_dangling_out_of_range_verified",
    "all_dangling_para_verified",
    "all_numbering_gaps_verified",
    "all_punctuation_imbalances_verified",
)

# Extended transitional-clause anti-FP patterns for administrative regulations
ADMIN_TRANSITIONAL_CLAUSE_RE = re.compile(
    nba.TRANSITIONAL_CLAUSE_RE.pattern
    + r"|(?:本(?:条例|办法|规定|细则|规则|实施条例|实施办法|实施细则|暂行条例|暂行办法|暂行规定)(?:施行|实施|发布|公布)前)"
)

ADMIN_DEF_PARA_RE = re.compile(
    r"(?:^|[。；;]\s*)(?P<scope>本(?:法|编|章|节|条|款|决定|规定|条例|办法|细则|规则|实施条例|实施办法|实施细则)|前款)所称(?:的)?\s*"
    r"(?P<term>(?:“[^”\n]{1,30}”|[^“”，,。；;：:！!？?\s\n]{2,20}?))"
    r"(?:(?:[，,]\s*)?(?P<op>是指|包括|指))"
    r"(?P<body>[^。\n]+。?)"
)

_SELF_KEYWORD_PATTERN = (
    r"本(?:条例|办法|规定|细则|规则|实施条例|实施办法|实施细则|暂行条例|暂行办法|暂行规定|法)"
)

_ENACTMENT_SENTENCE_RE = re.compile(
    r"(?:根据|依据|依照|按照|为(?:了)?(?:贯彻|实施|落实|执行|适应)?)"
    r"[^。\n]*?(?:制定|制订)本(?:条例|办法|规定|细则|规则|实施条例|实施办法|实施细则|暂行条例|暂行办法|暂行规定)"
)

_DELETED_PLACEHOLDER_RE = re.compile(r"^(?:第[一二三四五六七八九十百零〇0-9]+条[^\n]*?)?[（(]?(?:已)?删去[）)]?[。.]?$")

# Unbracketed short titles in repealed registry must be guarded to prevent colliding
# with broader active titles (e.g., "道路交通管理条例" inside "中华人民共和国道路交通安全法实施条例").
_UNBRACKETED_PREFIX_GUARD = r"(?<![《「“])(?:依照|依据|根据|适用|违反|按照)(?:中华人民共和国)?"
_UNBRACKETED_SUFFIX_GUARD = r"(?![典理规制律学实施])"

_WITNESS_BLOCK_RE = re.compile(
    r"^def\s+(?P<name>[A-Za-z0-9_]+)\s*:\s*List\s+[A-Za-z0-9_]+\s*:=\s*\[(?P<body>.*?)\][ \t]*$",
    re.MULTILINE | re.DOTALL,
)
_WITNESS_EXPR_DEF_RE = re.compile(
    r"^def\s+(?P<name>[A-Za-z0-9_]+)\s*:\s*List\s+[A-Za-z0-9_]+\s*:=\s*(?P<rhs>.+)$",
    re.MULTILINE,
)
_THEOREM_LIST_RE = re.compile(
    r"^theorem\s+(?P<thm>[A-Za-z0-9_]+)\s*:\s+"
    r"(?P<list_name>[A-Za-z0-9_]+)\.all\s*\((?P<pred>[^\n]+?)\)\s*=\s*true\s*:=\s*by\b",
    re.MULTILINE,
)
_WITNESS_ID_RE = re.compile(r'⟨"([0-9a-f]+)"')

_WITNESS_THEOREM_SPECS: dict[str, tuple[str, str]] = {
    "repealedCitationWitnesses": (
        f"{LEAN_MODULE}.all_repealed_citations_verified",
        "fun w => isRepealedBefore w.targetStatute asOfDay",
    ),
    "danglingOutOfRangeWitnesses": (
        f"{LEAN_MODULE}.all_dangling_out_of_range_verified",
        "fun w => w.targetMaxBase < w.citedBase",
    ),
    "danglingParaWitnesses": (
        f"{LEAN_MODULE}.all_dangling_para_verified",
        "fun w => w.actualParas < w.citedPara",
    ),
    "numberingGapWitnesses": (
        f"{LEAN_MODULE}.all_numbering_gaps_verified",
        "fun w => w.prevBase + 1 < w.nextBase",
    ),
    "punctuationWitnesses": (
        f"{LEAN_MODULE}.all_punctuation_imbalances_verified",
        "fun w => w.leftCount != w.rightCount",
    ),
}
_WITNESS_LIST_TO_DECL = {k: v[0] for k, v in _WITNESS_THEOREM_SPECS.items()}


@dataclass
class AdminRegRecord:
    path: str
    title: str
    short_title: str
    status: str
    reconciliation_reason: str
    effective: str
    promulgated: str
    issuer: str
    doc_no: str
    has_full_text: bool
    has_pending_amendment: bool
    body_sha256: str | None
    statutory_basis: list[dict[str, str]] = field(default_factory=list)
    articles: dict[ArticleNumber, Article] = field(default_factory=dict)
    duplicate_articles: list[tuple[Article, Article]] = field(default_factory=list)
    is_unnumbered: bool = False
    raw_text_full: str = ""


def _unnumbered_body_start_index(lines: list[str]) -> int:
    """Return 0-based line index where unnumbered full-text body begins, preserving file line numbers."""
    for idx, ln in enumerate(lines):
        if "<!-- INFO END -->" in ln:
            return idx + 1
    if lines and lines[0].strip() == "---":
        for idx in range(1, len(lines)):
            if lines[idx].strip() == "---":
                return idx + 1
    return 0


def build_article_map_and_duplicates(
    parsed: list[Article],
) -> tuple[dict[ArticleNumber, Article], list[tuple[Article, Article]]]:
    """Convert parsed articles into a map while capturing duplicate article numbers before overwriting."""
    art_map: dict[ArticleNumber, Article] = {}
    duplicates: list[tuple[Article, Article]] = []
    for art in parsed:
        if art.article_no in art_map:
            duplicates.append((art_map[art.article_no], art))
        else:
            art_map[art.article_no] = art
    return art_map, duplicates


def _parse_admin_reg_articles(
    mirror: Path,
    reg_dir: Path,
    short_title: str,
) -> tuple[dict[ArticleNumber, Article], list[tuple[Article, Article]], bool, str]:
    """Parse numbered per-article directory or full-text markdown into an Article map + duplicates."""
    art_paths = china_law_article_paths(reg_dir)
    if art_paths:
        parsed = parse_china_law_dir(short_title, reg_dir, rel_root=mirror)
        art_map, duplicates = build_article_map_and_duplicates(parsed)
        return art_map, duplicates, False, ""

    full_path = reg_dir / "全文.md"
    if full_path.is_file():
        rel_src = full_path.relative_to(mirror).as_posix()
        raw = full_path.read_text(encoding="utf-8")
        try:
            parsed = parse_single_markdown(short_title, full_path, rel_src)
        except ValueError:
            parsed = []
        if parsed:
            art_map, duplicates = build_article_map_and_duplicates(parsed)
            return art_map, duplicates, False, raw

        lines = raw.splitlines()
        start_idx = _unnumbered_body_start_index(lines)
        paras = [
            Paragraph(para_no=0, text=lines[idx].strip(), line_no=idx + 1)
            for idx in range(start_idx, len(lines))
            if lines[idx].strip() and not lines[idx].strip().startswith("#")
        ]
        art_map = {
            0: Article(
                law_id=short_title,
                article_no=0,
                header_raw="全文",
                paragraphs=paras,
                open_texture=[],
                source_file=rel_src,
                line_no=1,
            )
        }
        return art_map, [], True, raw

    return {}, [], True, ""


def build_repealed_registry(lock: dict[str, Any]) -> dict[str, dict[str, Any]]:
    """Combine national repealed statutes with explicitly confirmed repealed admin regulations."""
    registry: dict[str, dict[str, Any]] = dict(nba.REPEALED_STATUTES)
    for inst in lock.get("instruments", []):
        if inst.get("status") != "repealed":
            continue
        short = inst.get("short_title", "").strip()
        rep_on = (inst.get("repealed_on") or "").strip()
        rep_by = (inst.get("repealed_by") or "").strip()
        if not short or len(short) < 4 or not rep_on or rep_on > AS_OF_DATE or not rep_by:
            continue
        if short in registry:
            continue
        registry[short] = {
            "full": inst["title"],
            "repealed_on": rep_on,
            "repealed_int": int(rep_on.replace("-", "")),
            "by": f"《{rep_by}》" if not rep_by.startswith("《") else rep_by,
        }
    return registry


def load_admin_regs_and_upper_laws(
    mirror: Path,
    *,
    lock_path: Path = arc.LOCK_PATH,
) -> tuple[list[AdminRegRecord], list[nba.StatuteRecord], dict[str, Any], dict[str, dict[str, Any]]]:
    """Verify pinned mirror + lockfile, then load all `in_force` admin regs and 300 live national laws."""
    verify_pinned_mirror(mirror, scopes=("行政法规", "法律", "宪法", "决定"), commit=PINNED_COMMIT)
    lock = arc.verify_committed_artifacts(lock_path=lock_path)

    national_statutes, _ = nba.load_national_310(mirror)
    repealed_registry = build_repealed_registry(lock)

    admin_regs: list[AdminRegRecord] = []
    for inst in lock["instruments"]:
        if inst["status"] != "in_force":
            continue
        reg_dir = mirror / inst["path"]
        if not reg_dir.is_dir():
            raise ValueError(f"Missing mirror directory for in_force regulation: {inst['path']}")
        art_map, duplicate_articles, is_unnumbered, raw_full = _parse_admin_reg_articles(
            mirror, reg_dir, inst["short_title"]
        )
        admin_regs.append(
            AdminRegRecord(
                path=inst["path"],
                title=inst["title"],
                short_title=inst["short_title"],
                status=inst["status"],
                reconciliation_reason=inst["reconciliation_reason"],
                effective=inst["effective"],
                promulgated=inst["promulgated"],
                issuer=inst["issuer"],
                doc_no=inst["doc_no"],
                has_full_text=inst["has_full_text"],
                has_pending_amendment=inst.get("pending_amendment") is not None,
                body_sha256=inst["body_sha256"],
                statutory_basis=inst.get("statutory_basis", []),
                articles=art_map,
                duplicate_articles=duplicate_articles,
                is_unnumbered=is_unnumbered,
                raw_text_full=raw_full,
            )
        )

    return admin_regs, national_statutes, lock, repealed_registry


def _extract_national_definitions(live_laws: list[nba.StatuteRecord]) -> dict[str, list[dict[str, Any]]]:
    """Collect explicit statutory definitions from live national laws for cross-tier comparison."""
    defs_by_term: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)
    for s in live_laws:
        for art_no in sorted(s.articles, key=lambda x: article_parts(x) if x != 0 else (0, 0)):
            art = s.articles[art_no]
            art_lbl = article_label(art_no) if art_no != 0 else "正文"
            for para in art.paragraphs:
                for dm in ADMIN_DEF_PARA_RE.finditer(para.text):
                    term = dm.group("term").strip("“”\"' ")
                    body = dm.group("body").strip()
                    if len(term) >= 2 and term not in nba.TRIVIAL_DEF_TERMS:
                        defs_by_term[term].append({
                            "statute": s.title,
                            "short_title": s.short_title,
                            "citation": f"《{s.short_title}》{art_lbl}第{para.para_no}款",
                            "source_file": art.source_file,
                            "line": para.line_no,
                            "body": body,
                        })
                for item_txt in para.items:
                    im = nba.DEF_ITEM_RE.match(item_txt.strip())
                    if im:
                        term = im.group("term").strip("“”\"' ")
                        body = im.group("body").strip()
                        if len(term) >= 2 and term not in nba.TRIVIAL_DEF_TERMS:
                            defs_by_term[term].append({
                                "statute": s.title,
                                "short_title": s.short_title,
                                "citation": f"《{s.short_title}》{art_lbl}第{para.para_no}款项",
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "body": body,
                            })
    return defs_by_term


def _normalize_def_body(text: str) -> str:
    return re.sub(r"[\s，,。；;、：:“”\"'（）()]", "", text)


def _is_deleted_article(art: Article) -> bool:
    txt = art.full_text.strip()
    return bool(_DELETED_PLACEHOLDER_RE.match(txt))


def _para_id_token(art_no: ArticleNumber, para: Paragraph) -> str:
    return f"line{para.line_no}" if art_no == 0 else str(para.para_no)


def _format_citation(
    short_title: str,
    art_no: ArticleNumber,
    para: Paragraph,
    *,
    item_suffix: str = "",
) -> str:
    if art_no == 0:
        return f"《{short_title}》全文（第{para.line_no}行）"
    return f"《{short_title}》{article_label(art_no)}第{para.para_no}款{item_suffix}"


def audit_admin_regs(
    admin_regs: list[AdminRegRecord],
    upper_statutes: list[nba.StatuteRecord],
    repealed_registry: dict[str, dict[str, Any]],
    *,
    total_mirror_dirs: int = 716,
    lock_status_counts: dict[str, int] | None = None,
) -> tuple[list[dict[str, Any]], dict[str, Any]]:
    """Run all deterministic static checks + anti-FP filters across in-force admin regulations."""
    live_upper_all = [s for s in upper_statutes if not s.repealed_in_mirror]
    excluded_upper_decisions = [s for s in live_upper_all if s.is_decision_file]
    live_upper = [s for s in live_upper_all if not s.is_decision_file]
    upper_lookup: dict[str, nba.StatuteRecord] = {}
    for s in live_upper:
        upper_lookup[s.short_title] = s
        upper_lookup[s.title] = s

    reg_lookup: dict[str, AdminRegRecord] = {}
    for r in admin_regs:
        reg_lookup[r.short_title] = r
        reg_lookup[r.title] = r

    upper_names_sorted = sorted(
        {s.short_title for s in live_upper if len(s.short_title) >= 2},
        key=len,
        reverse=True,
    )
    reg_names_sorted = sorted(
        {r.short_title for r in admin_regs if len(r.short_title) >= 2},
        key=len,
        reverse=True,
    )
    repealed_names_sorted = sorted((n for n in repealed_registry.keys() if n), key=len, reverse=True)
    never_match_re = re.compile(r"(?!x)x")

    if repealed_names_sorted:
        rep_alt = "|".join(re.escape(n) for n in repealed_names_sorted)
        repealed_re = re.compile(r"《(?:中华人民共和国)?(?P<name>" + rep_alt + r")》")
        unbracketed_repealed_re = re.compile(
            _UNBRACKETED_PREFIX_GUARD + r"(?P<name>" + rep_alt + r")" + _UNBRACKETED_SUFFIX_GUARD
        )
    else:
        repealed_re = never_match_re
        unbracketed_repealed_re = never_match_re

    if upper_names_sorted:
        upper_cite_re = re.compile(
            r"《(?:中华人民共和国)?(?P<name>" + "|".join(re.escape(n) for n in upper_names_sorted) + r")》"
            r"(?P<art>" + ARTICLE_LABEL + r")(?:第(?P<para>" + NUMERAL + r")款)?"
        )
    else:
        upper_cite_re = never_match_re

    if reg_names_sorted:
        reg_cite_re = re.compile(
            r"《(?:中华人民共和国)?(?P<name>" + "|".join(re.escape(n) for n in reg_names_sorted) + r")》"
            r"(?P<art>" + ARTICLE_LABEL + r")(?:第(?P<para>" + NUMERAL + r")款)?"
        )
    else:
        reg_cite_re = never_match_re
    chain_item = ARTICLE_LABEL + r"(?:第" + NUMERAL + r"款)?"
    self_chain_re = re.compile(
        _SELF_KEYWORD_PATTERN
        + r"(?P<chain>" + chain_item
        + r"(?:(?:、|和|或者|以及|及|至)" + chain_item + r")+)"
    )
    chain_tok_re = re.compile(r"(?P<art>" + ARTICLE_LABEL + r")(?:第(?P<para>" + NUMERAL + r")款)?")
    self_cite_re = re.compile(
        _SELF_KEYWORD_PATTERN + r"(?P<art>" + ARTICLE_LABEL + r")(?:第(?P<para>" + NUMERAL + r")款)?"
    )
    this_art_para_re = re.compile(r"本条第(" + NUMERAL + r")款")
    prev_para_re = re.compile(r"前款")
    prev_n_para_re = re.compile(r"前(" + NUMERAL + r")款")
    prev_art_re = re.compile(r"前条(?:第(" + NUMERAL + r")款)?")

    upper_defs_by_term = _extract_national_definitions(live_upper)
    admin_defs_by_term: dict[str, list[dict[str, Any]]] = collections.defaultdict(list)

    faults: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    filter_stats: dict[str, int] = collections.Counter()
    total_articles = 0
    total_paragraphs = 0
    unnumbered_text_lines_scanned = 0
    total_checked_refs = 0
    total_admin_defs = 0
    enactment_repealed_hits = 0

    def add_fault(row: dict[str, Any]) -> None:
        fid = row["id"]
        if fid in seen_ids:
            return
        seen_ids.add(fid)
        faults.append(row)

    for r in admin_regs:
        art_map = r.articles
        numbered_keys = sorted((k for k in art_map if k != 0), key=article_parts)
        total_articles += len(numbered_keys)

        # ---- Check 3A: Duplicate article designations captured before dict conversion ----
        for first_art, dup_art in r.duplicate_articles:
            lbl = article_label(dup_art.article_no)
            add_fault({
                "id": nba.stable_fault_id(
                    f"admin-num-dup:{r.short_title}:{dup_art.article_no}:{dup_art.source_file}:{dup_art.line_no}"
                ),
                "family": "numbering",
                "kind": "duplicateDesignation",
                "basis": "mechanical",
                "department": "行政法规",
                "statute": r.title,
                "short_title": r.short_title,
                "citation": f"《{r.short_title}》{lbl}",
                "source_file": dup_art.source_file,
                "line": dup_art.line_no,
                "words": dup_art.paragraphs[0].text[:120] if dup_art.paragraphs else "",
                "target_citation": f"{first_art.source_file}:{first_art.line_no}",
                "explanation": (
                    f"条号{lbl}在同一行政法规中重复出现："
                    f"首次出现于 {first_art.source_file}:{first_art.line_no}，"
                    f"重复出现于 {dup_art.source_file}:{dup_art.line_no}。"
                ),
                "as_of": AS_OF_DATE,
                "proof_meta": {
                    "type": "dup_art",
                    "statute": r.short_title,
                    "art": str(dup_art.article_no),
                    "first_source": f"{first_art.source_file}:{first_art.line_no}",
                    "dup_source": f"{dup_art.source_file}:{dup_art.line_no}",
                },
            })

        # ---- Check 3B: Numbering contiguity (numbered regulations only) ----
        if numbered_keys and not r.is_unnumbered:
            expected_base = 1
            seen_bases: set[int] = set()
            for idx, k in enumerate(numbered_keys):
                base, suffix = article_parts(k)
                if idx == 0 and base != 1:
                    add_fault({
                        "id": nba.stable_fault_id(f"admin-num-start:{r.short_title}:{base}"),
                        "family": "numbering",
                        "kind": "designationGap",
                        "basis": "mechanical",
                        "department": "行政法规",
                        "statute": r.title,
                        "short_title": r.short_title,
                        "citation": f"《{r.short_title}》起始条号（{article_label(k)}）",
                        "source_file": art_map[k].source_file,
                        "line": art_map[k].line_no,
                        "words": art_map[k].paragraphs[0].text[:120] if art_map[k].paragraphs else "",
                        "target_citation": "第一条",
                        "explanation": f"行政法规首条为{article_label(k)}而非第一条，存在起始条号缺口。",
                        "as_of": AS_OF_DATE,
                        "proof_meta": {"type": "start_gap", "statute": r.short_title, "first_base": base},
                    })
                    expected_base = base + 1
                    seen_bases.add(base)
                    continue
                if suffix == 0:
                    if base in seen_bases:
                        add_fault({
                            "id": nba.stable_fault_id(f"admin-num-dup-base:{r.short_title}:{base}"),
                            "family": "numbering",
                            "kind": "duplicateDesignation",
                            "basis": "mechanical",
                            "department": "行政法规",
                            "statute": r.title,
                            "short_title": r.short_title,
                            "citation": f"《{r.short_title}》{article_label(k)}",
                            "source_file": art_map[k].source_file,
                            "line": art_map[k].line_no,
                            "words": art_map[k].paragraphs[0].text[:120] if art_map[k].paragraphs else "",
                            "target_citation": article_label(k),
                            "explanation": f"条号{article_label(k)}在同一行政法规中重复出现。",
                            "as_of": AS_OF_DATE,
                            "proof_meta": {"type": "dup_art", "statute": r.short_title, "base": base},
                        })
                    elif base > expected_base:
                        missing_bases = list(range(expected_base, base))
                        add_fault({
                            "id": nba.stable_fault_id(f"admin-num-gap:{r.short_title}:{expected_base}:{base}"),
                            "family": "numbering",
                            "kind": "designationGap",
                            "basis": "proved",
                            "department": "行政法规",
                            "statute": r.title,
                            "short_title": r.short_title,
                            "citation": f"《{r.short_title}》第{expected_base}条至第{base - 1}条",
                            "source_file": art_map[k].source_file,
                            "line": art_map[k].line_no,
                            "words": f"从第{expected_base - 1}条直接跳至第{base}条（缺失 {len(missing_bases)} 条）",
                            "target_citation": f"第{expected_base}条",
                            "explanation": (
                                f"《{r.short_title}》编号序列从第{expected_base - 1}条跳至第{base}条，"
                                f"中间缺失 {len(missing_bases)} 个条号（未保留“删去”占位条文）。"
                            ),
                            "as_of": AS_OF_DATE,
                            "proof_meta": {"type": "gap", "statute": r.short_title, "prev": expected_base - 1, "next": base},
                        })
                    seen_bases.add(base)
                    expected_base = base + 1

        predecessor: dict[ArticleNumber, ArticleNumber] = {}
        for prev_k, cur_k in zip(numbered_keys, numbered_keys[1:]):
            predecessor[cur_k] = prev_k

        for art_no in sorted(art_map, key=lambda x: article_parts(x) if x != 0 else (0, 0)):
            art = art_map[art_no]
            if art_no == 0:
                unnumbered_text_lines_scanned += len(art.paragraphs)
            else:
                total_paragraphs += len(art.paragraphs)
            art_lbl = article_label(art_no) if art_no != 0 else "全文"
            full_txt = art.full_text
            is_amending = r.is_unnumbered and bool(nba.AMENDING_DECISION_RE.search(full_txt))

            # ---- Check 4: Unbalanced Delimiters （）, (), 《》 ----
            fw_l, fw_r = full_txt.count("（"), full_txt.count("）")
            hw_l, hw_r = full_txt.count("("), full_txt.count(")")
            if (fw_l - fw_r) != 0 and (fw_l - fw_r) == -(hw_l - hw_r):
                add_fault({
                    "id": nba.stable_fault_id(f"admin-punct-mixed:{r.short_title}:{art_no}"),
                    "family": "wording",
                    "kind": "punctuation",
                    "basis": "proved",
                    "department": "行政法规",
                    "statute": r.title,
                    "short_title": r.short_title,
                    "citation": f"《{r.short_title}》{art_lbl}",
                    "source_file": art.source_file,
                    "line": art.line_no,
                    "words": full_txt[:180].replace("\n", " "),
                    "target_citation": "",
                    "explanation": f"条文正文中存在全角/半角括号混用失衡（全角 （） 为 {fw_l}/{fw_r}，半角 () 为 {hw_l}/{hw_r}）。",
                    "as_of": AS_OF_DATE,
                    "proof_meta": {"type": "punct", "statute": r.short_title, "art": str(art_no), "left": fw_l, "right": fw_r},
                })
                delim_pairs: tuple[tuple[str, str], ...] = (("《", "》"),)
            else:
                delim_pairs = (("（", "）"), ("(", ")"), ("《", "》"))

            for left, right in delim_pairs:
                lc, rc = full_txt.count(left), full_txt.count(right)
                if lc != rc:
                    if left == "(" and lc == 0 and re.search(r"(?:^|[\s，,；;：:])\d+\)", full_txt):
                        filter_stats["ascii_list_paren_filtered"] += 1
                        continue
                    add_fault({
                        "id": nba.stable_fault_id(f"admin-punct:{r.short_title}:{art_no}:{left}{right}"),
                        "family": "wording",
                        "kind": "punctuation",
                        "basis": "proved",
                        "department": "行政法规",
                        "statute": r.title,
                        "short_title": r.short_title,
                        "citation": f"《{r.short_title}》{art_lbl}",
                        "source_file": art.source_file,
                        "line": art.line_no,
                        "words": full_txt[:180].replace("\n", " "),
                        "target_citation": "",
                        "explanation": f"条文正文中成对符号 {left}{right} 数量不平衡（左 {lc} 个、右 {rc} 个）。",
                        "as_of": AS_OF_DATE,
                        "proof_meta": {"type": "punct", "statute": r.short_title, "art": str(art_no), "left": lc, "right": rc},
                    })

            for para in art.paragraphs:
                para_text = "\n".join([para.text] + para.items)
                sentences = re.split(r"(?<=[。；;！？\n])", para_text)
                later_items_text = "\n".join(para.items[1:]) if len(para.items) > 1 else ""
                p_tok = _para_id_token(art_no, para)
                cite_loc = _format_citation(r.short_title, art_no, para)

                for sent in sentences:
                    sent = sent.strip()
                    if not sent:
                        continue

                    # ---- Check 1: Explicit Citations to Repealed Statutes / Regulations ----
                    for m in list(repealed_re.finditer(sent)) + list(unbracketed_repealed_re.finditer(sent)):
                        rname = m.group("name")
                        if rname == r.short_title:
                            continue
                        rinfo = repealed_registry[rname]
                        if nba.REPEAL_CLAUSE_RE.search(sent):
                            filter_stats["repeal_declaration_filtered"] += 1
                            continue
                        if ADMIN_TRANSITIONAL_CLAUSE_RE.search(sent):
                            filter_stats["transitional_ref_filtered"] += 1
                            continue
                        if is_amending:
                            filter_stats["amending_decision_filtered"] += 1
                            continue
                        in_enact = bool(_ENACTMENT_SENTENCE_RE.search(sent))
                        if in_enact:
                            enactment_repealed_hits += 1
                        total_checked_refs += 1
                        enact_tag = "【制定依据】" if in_enact else ""
                        add_fault({
                            "id": nba.stable_fault_id(f"admin-repealed-ref:{r.short_title}:{art_no}:{p_tok}:{rname}"),
                            "family": "reference",
                            "kind": "refToInactive",
                            "basis": "proved",
                            "department": "行政法规",
                            "statute": r.title,
                            "short_title": r.short_title,
                            "citation": cite_loc,
                            "source_file": art.source_file,
                            "line": para.line_no,
                            "is_unnumbered_line": art_no == 0,
                            "words": sent[:220],
                            "target_citation": f"《{rinfo['full']}》（已于 {rinfo['repealed_on']} 被{rinfo['by']}废止）",
                            "explanation": (
                                f"{enact_tag}现行行政法规《{r.short_title}》仍在正文中援引已于 {rinfo['repealed_on']} "
                                f"明确废止的《{rinfo['full']}》（废止依据：{rinfo['by']}）。"
                            ),
                            "as_of": AS_OF_DATE,
                            "proof_meta": {
                                "type": "repealed_statute",
                                "source_statute": r.short_title,
                                "source_art": str(art_no),
                                "source_para": para.para_no,
                                "target_statute": rname,
                                "repealed_int": rinfo["repealed_int"],
                                "in_enactment_clause": in_enact,
                            },
                        })

                    # ---- Check 2A: Cross-Tier Upper-Law Citations (《全国性法律》第X条第Y款) ----
                    if not is_amending:
                        for m in upper_cite_re.finditer(sent):
                            tname = m.group("name")
                            target_rec = upper_lookup.get(tname)
                            if not target_rec or not target_rec.articles:
                                continue
                            if ADMIN_TRANSITIONAL_CLAUSE_RE.search(sent):
                                filter_stats["transitional_cross_ref_filtered"] += 1
                                continue
                            t_art = parse_article_label(m.group("art"))
                            t_para = parse_cn_numeral(m.group("para")) if m.group("para") else None
                            total_checked_refs += 1
                            if t_art not in target_rec.articles or _is_deleted_article(target_rec.articles[t_art]):
                                max_art = max((article_parts(k)[0] for k in target_rec.articles if k != 0), default=0)
                                t_base = article_parts(t_art)[0]
                                is_del = t_art in target_rec.articles and _is_deleted_article(target_rec.articles[t_art])
                                reason_note = "该条在现行版本中已标为删去" if is_del else f"现行版本（施行日 {target_rec.mirror_effective}，共 {len(target_rec.articles)} 条、最大条号第{max_art}条）中不存在该条号"
                                basis_val = "proved" if t_base > max_art else "mechanical"
                                add_fault({
                                    "id": nba.stable_fault_id(f"admin-upper-art:{r.short_title}:{art_no}:{p_tok}:{tname}:{t_art}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": basis_val,
                                    "department": "行政法规",
                                    "statute": r.title,
                                    "short_title": r.short_title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "is_unnumbered_line": art_no == 0,
                                    "words": sent[:220],
                                    "target_citation": f"《{target_rec.short_title}》{article_label(t_art)}",
                                    "explanation": f"跨层级援引上位法《{target_rec.short_title}》{article_label(t_art)}，但{reason_note}。",
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {
                                        "type": "dangling_art",
                                        "cross_tier": True,
                                        "source_statute": r.short_title,
                                        "target_statute": target_rec.short_title,
                                        "target_art": str(t_art),
                                        "target_max_base": max_art,
                                    },
                                })
                            elif t_para is not None:
                                target_art_obj = target_rec.articles[t_art]
                                if not any(p.para_no == t_para for p in target_art_obj.paragraphs):
                                    add_fault({
                                        "id": nba.stable_fault_id(f"admin-upper-para:{r.short_title}:{art_no}:{p_tok}:{tname}:{t_art}:{t_para}"),
                                        "family": "reference",
                                        "kind": "danglingRef",
                                        "basis": "proved",
                                        "department": "行政法规",
                                        "statute": r.title,
                                        "short_title": r.short_title,
                                        "citation": cite_loc,
                                        "source_file": art.source_file,
                                        "line": para.line_no,
                                        "is_unnumbered_line": art_no == 0,
                                        "words": sent[:220],
                                        "target_citation": f"《{target_rec.short_title}》{article_label(t_art)}第{t_para}款",
                                        "explanation": f"跨层级援引上位法《{target_rec.short_title}》{article_label(t_art)}第{t_para}款，但现行版本该条仅有 {len(target_art_obj.paragraphs)} 款。",
                                        "as_of": AS_OF_DATE,
                                        "proof_meta": {
                                            "type": "dangling_para",
                                            "cross_tier": True,
                                            "source_statute": r.short_title,
                                            "target_statute": target_rec.short_title,
                                            "target_art": str(t_art),
                                            "target_para": t_para,
                                            "actual_paras": len(target_art_obj.paragraphs),
                                        },
                                    })

                        # ---- Check 2B: Peer Administrative Regulation Citations ----
                        for m in reg_cite_re.finditer(sent):
                            tname = m.group("name")
                            target_reg = reg_lookup.get(tname)
                            if not target_reg or target_reg.is_unnumbered or not target_reg.articles:
                                continue
                            if ADMIN_TRANSITIONAL_CLAUSE_RE.search(sent):
                                filter_stats["transitional_cross_ref_filtered"] += 1
                                continue
                            t_art = parse_article_label(m.group("art"))
                            t_para = parse_cn_numeral(m.group("para")) if m.group("para") else None
                            total_checked_refs += 1
                            if t_art not in target_reg.articles:
                                max_art = max((article_parts(k)[0] for k in target_reg.articles if k != 0), default=0)
                                t_base = article_parts(t_art)[0]
                                basis_val = "proved" if t_base > max_art else "mechanical"
                                add_fault({
                                    "id": nba.stable_fault_id(f"admin-peer-art:{r.short_title}:{art_no}:{p_tok}:{tname}:{t_art}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": basis_val,
                                    "department": "行政法规",
                                    "statute": r.title,
                                    "short_title": r.short_title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "is_unnumbered_line": art_no == 0,
                                    "words": sent[:220],
                                    "target_citation": f"《{target_reg.short_title}》{article_label(t_art)}",
                                    "explanation": f"援引《{target_reg.short_title}》{article_label(t_art)}，但现行版本（共 {len(target_reg.articles)} 条、最大条号第{max_art}条）中不存在该条号。",
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {
                                        "type": "dangling_art",
                                        "cross_tier": False,
                                        "source_statute": r.short_title,
                                        "target_statute": target_reg.short_title,
                                        "target_art": str(t_art),
                                        "target_max_base": max_art,
                                    },
                                })
                            elif t_para is not None:
                                target_art_obj = target_reg.articles[t_art]
                                if not any(p.para_no == t_para for p in target_art_obj.paragraphs):
                                    add_fault({
                                        "id": nba.stable_fault_id(f"admin-peer-para:{r.short_title}:{art_no}:{p_tok}:{tname}:{t_art}:{t_para}"),
                                        "family": "reference",
                                        "kind": "danglingRef",
                                        "basis": "proved",
                                        "department": "行政法规",
                                        "statute": r.title,
                                        "short_title": r.short_title,
                                        "citation": cite_loc,
                                        "source_file": art.source_file,
                                        "line": para.line_no,
                                        "is_unnumbered_line": art_no == 0,
                                        "words": sent[:220],
                                        "target_citation": f"《{target_reg.short_title}》{article_label(t_art)}第{t_para}款",
                                        "explanation": f"援引《{target_reg.short_title}》{article_label(t_art)}第{t_para}款，但现行版本该条仅有 {len(target_art_obj.paragraphs)} 款。",
                                        "as_of": AS_OF_DATE,
                                        "proof_meta": {
                                            "type": "dangling_para",
                                            "cross_tier": False,
                                            "source_statute": r.short_title,
                                            "target_statute": target_reg.short_title,
                                            "target_art": str(t_art),
                                            "target_para": t_para,
                                            "actual_paras": len(target_art_obj.paragraphs),
                                        },
                                    })

                    # ---- Check 2C: Intra-Regulation Self Citations ----
                    if not r.is_unnumbered and numbered_keys:
                        def record_self_target(
                            t_art: ArticleNumber,
                            t_para: int | None,
                            phrase: str,
                            *,
                            in_chain: bool,
                        ) -> None:
                            nonlocal total_checked_refs
                            total_checked_refs += 1
                            if t_art not in art_map:
                                max_art = max(article_parts(k)[0] for k in numbered_keys)
                                t_base = article_parts(t_art)[0]
                                basis_val = "proved" if t_base > max_art else "mechanical"
                                expl = (
                                    f"规内链式援引「{phrase}」包含{article_label(t_art)}，但本法规共 {len(numbered_keys)} 条（最大第{max_art}条），不存在该条号。"
                                    if in_chain
                                    else f"规内援引「{phrase}」，但本法规共 {len(numbered_keys)} 条（最大第{max_art}条），不存在{article_label(t_art)}。"
                                )
                                add_fault({
                                    "id": nba.stable_fault_id(f"admin-self-art:{r.short_title}:{art_no}:{p_tok}:{t_art}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": basis_val,
                                    "department": "行政法规",
                                    "statute": r.title,
                                    "short_title": r.short_title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "words": sent[:220],
                                    "target_citation": f"《{r.short_title}》{article_label(t_art)}",
                                    "explanation": expl,
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {
                                        "type": "dangling_art",
                                        "cross_tier": False,
                                        "source_statute": r.short_title,
                                        "target_statute": r.short_title,
                                        "target_art": str(t_art),
                                        "target_max_base": max_art,
                                    },
                                })
                            elif t_para is not None and not any(p.para_no == t_para for p in art_map[t_art].paragraphs):
                                actual_paras = len(art_map[t_art].paragraphs)
                                basis_para = "proved" if t_para > actual_paras else "mechanical"
                                expl = (
                                    f"规内链式援引「{phrase}」包含{article_label(t_art)}第{t_para}款，但本法规{article_label(t_art)}仅有 {actual_paras} 款。"
                                    if in_chain
                                    else f"规内援引「{phrase}」，但本法规{article_label(t_art)}仅有 {actual_paras} 款。"
                                )
                                add_fault({
                                    "id": nba.stable_fault_id(f"admin-self-para:{r.short_title}:{art_no}:{p_tok}:{t_art}:{t_para}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": basis_para,
                                    "department": "行政法规",
                                    "statute": r.title,
                                    "short_title": r.short_title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "words": sent[:220],
                                    "target_citation": f"《{r.short_title}》{article_label(t_art)}第{t_para}款",
                                    "explanation": expl,
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {
                                        "type": "dangling_para",
                                        "cross_tier": False,
                                        "source_statute": r.short_title,
                                        "target_statute": r.short_title,
                                        "target_art": str(t_art),
                                        "target_para": t_para,
                                        "actual_paras": actual_paras,
                                    },
                                })

                        chain_counted_spans: set[tuple[int, int]] = set()
                        for cm in self_chain_re.finditer(sent):
                            chain_start = cm.start("chain")
                            for tok in chain_tok_re.finditer(cm.group("chain")):
                                chain_counted_spans.add((chain_start + tok.start("art"), chain_start + tok.end("art")))
                                t_art = parse_article_label(tok.group("art"))
                                t_para = parse_cn_numeral(tok.group("para")) if tok.group("para") else None
                                record_self_target(t_art, t_para, cm.group(0), in_chain=True)
                        for m in self_cite_re.finditer(sent):
                            art_span = (m.start("art"), m.end("art"))
                            if art_span in chain_counted_spans:
                                continue
                            t_art = parse_article_label(m.group("art"))
                            t_para = parse_cn_numeral(m.group("para")) if m.group("para") else None
                            record_self_target(t_art, t_para, m.group(0), in_chain=False)

                        for m in this_art_para_re.finditer(sent):
                            tp = parse_cn_numeral(m.group(1))
                            if tp is not None:
                                total_checked_refs += 1
                                if not any(p.para_no == tp for p in art.paragraphs):
                                    add_fault({
                                        "id": nba.stable_fault_id(f"admin-this-para:{r.short_title}:{art_no}:{p_tok}:{tp}"),
                                        "family": "reference",
                                        "kind": "danglingRef",
                                        "basis": "proved",
                                        "department": "行政法规",
                                        "statute": r.title,
                                        "short_title": r.short_title,
                                        "citation": cite_loc,
                                        "source_file": art.source_file,
                                        "line": para.line_no,
                                        "words": sent[:220],
                                        "target_citation": f"《{r.short_title}》{art_lbl}第{tp}款",
                                        "explanation": f"条文援引「{m.group(0)}」，但本条实际仅有 {len(art.paragraphs)} 款。",
                                        "as_of": AS_OF_DATE,
                                        "proof_meta": {"type": "dangling_para", "source_statute": r.short_title, "target_statute": r.short_title, "target_art": str(art_no), "target_para": tp, "actual_paras": len(art.paragraphs)},
                                    })

                        if prev_para_re.search(sent):
                            total_checked_refs += 1
                            # Guard: older 1980s regulations occasionally used "前款" inside later items
                            # (item 2+) to refer to the preceding item; only flag para 1 when in lead-in/item 1.
                            if para.para_no == 1 and (not later_items_text or sent not in later_items_text):
                                add_fault({
                                    "id": nba.stable_fault_id(f"admin-prev-para-p1:{r.short_title}:{art_no}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": "mechanical",
                                    "department": "行政法规",
                                    "statute": r.title,
                                    "short_title": r.short_title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "words": sent[:220],
                                    "target_citation": f"《{r.short_title}》{art_lbl}前款",
                                    "explanation": "第1款正文出现“前款”援引，但第1款之前不存在前款。",
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {"type": "prev_para_p1", "source_statute": r.short_title, "art": str(art_no)},
                                })

                        for m in prev_n_para_re.finditer(sent):
                            cnt = parse_cn_numeral(m.group(1))
                            if cnt is not None and cnt > 0:
                                total_checked_refs += 1
                                if para.para_no <= cnt:
                                    add_fault({
                                        "id": nba.stable_fault_id(f"admin-prev-n-para:{r.short_title}:{art_no}:{p_tok}:{cnt}"),
                                        "family": "reference",
                                        "kind": "danglingRef",
                                        "basis": "mechanical",
                                        "department": "行政法规",
                                        "statute": r.title,
                                        "short_title": r.short_title,
                                        "citation": cite_loc,
                                        "source_file": art.source_file,
                                        "line": para.line_no,
                                        "words": sent[:220],
                                        "target_citation": f"《{r.short_title}》{art_lbl}前{cnt}款",
                                        "explanation": f"第{para.para_no}款援引“前{cnt}款”，但此前仅有 {para.para_no - 1} 款。",
                                        "as_of": AS_OF_DATE,
                                        "proof_meta": {"type": "prev_n_para", "source_statute": r.short_title, "art": str(art_no), "para": para.para_no, "cnt": cnt},
                                    })

                        for m in prev_art_re.finditer(sent):
                            tp = parse_cn_numeral(m.group(1)) if m.group(1) else None
                            total_checked_refs += 1
                            prev_a = predecessor.get(art_no)
                            if prev_a is None:
                                add_fault({
                                    "id": nba.stable_fault_id(f"admin-prev-art-first:{r.short_title}:{art_no}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": "mechanical",
                                    "department": "行政法规",
                                    "statute": r.title,
                                    "short_title": r.short_title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "words": sent[:220],
                                    "target_citation": "前条",
                                    "explanation": "首条正文出现“前条”援引，不存在前一条文。",
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {"type": "prev_art_first", "source_statute": r.short_title, "art": str(art_no)},
                                })
                            elif tp is not None and not any(p.para_no == tp for p in art_map[prev_a].paragraphs):
                                add_fault({
                                    "id": nba.stable_fault_id(f"admin-prev-art-para:{r.short_title}:{art_no}:{p_tok}:{tp}"),
                                    "family": "reference",
                                    "kind": "danglingRef",
                                    "basis": "proved",
                                    "department": "行政法规",
                                    "statute": r.title,
                                    "short_title": r.short_title,
                                    "citation": cite_loc,
                                    "source_file": art.source_file,
                                    "line": para.line_no,
                                    "words": sent[:220],
                                    "target_citation": f"《{r.short_title}》{article_label(prev_a)}第{tp}款",
                                    "explanation": f"援引“前条第{tp}款”（即{article_label(prev_a)}第{tp}款），但前条实际仅有 {len(art_map[prev_a].paragraphs)} 款。",
                                    "as_of": AS_OF_DATE,
                                    "proof_meta": {"type": "dangling_para", "source_statute": r.short_title, "target_statute": r.short_title, "target_art": str(prev_a), "target_para": tp, "actual_paras": len(art_map[prev_a].paragraphs)},
                                })

                    # ---- Check 5: Stale Institution Names (outdated / staleName) ----
                    if not is_amending:
                        hit = nba.match_stale_institution(sent)
                        if hit is not None:
                            old_org, new_org, reform = hit
                            add_fault({
                                "id": nba.stable_fault_id(f"admin-stale-org:{r.short_title}:{art_no}:{p_tok}:{old_org}"),
                                "family": "outdated",
                                "kind": "staleName",
                                "basis": "mechanical",
                                "department": "行政法规",
                                "statute": r.title,
                                "short_title": r.short_title,
                                "citation": cite_loc,
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "is_unnumbered_line": art_no == 0,
                                "words": sent[:220],
                                "target_citation": new_org,
                                "explanation": f"条文仍沿用机构改革前名称「{old_org}」（现已调整为「{new_org}」，依据：{reform}）。",
                                "as_of": AS_OF_DATE,
                            })

                # ---- Check 6: Definition Extraction for Cross-Tier Comparison ----
                for dm in ADMIN_DEF_PARA_RE.finditer(para.text):
                    term = dm.group("term").strip("“”\"' ")
                    body = dm.group("body").strip()
                    if len(term) >= 2 and term not in nba.TRIVIAL_DEF_TERMS:
                        total_admin_defs += 1
                        admin_defs_by_term[term].append({
                            "statute": r.title,
                            "short_title": r.short_title,
                            "citation": cite_loc,
                            "source_file": art.source_file,
                            "line": para.line_no,
                            "is_unnumbered_line": art_no == 0,
                            "scope": dm.group("scope"),
                            "body": body,
                        })
                for item_txt in para.items:
                    im = nba.DEF_ITEM_RE.match(item_txt.strip())
                    if im:
                        term = im.group("term").strip("“”\"' ")
                        body = im.group("body").strip()
                        if len(term) >= 2 and term not in nba.TRIVIAL_DEF_TERMS:
                            total_admin_defs += 1
                            admin_defs_by_term[term].append({
                                "statute": r.title,
                                "short_title": r.short_title,
                                "citation": _format_citation(r.short_title, art_no, para, item_suffix="项"),
                                "source_file": art.source_file,
                                "line": para.line_no,
                                "is_unnumbered_line": art_no == 0,
                                "scope": "项级定义",
                                "body": body,
                            })

    # Post-process Check 6: order-independent cross-tier conflictingDefinition
    cross_tier_divergent_terms = 0
    for term in sorted(admin_defs_by_term):
        upper_defs = sorted(
            upper_defs_by_term.get(term, []),
            key=lambda d: (d["short_title"], d["citation"], d["line"], d["body"]),
        )
        if not upper_defs:
            continue
        reg_defs = sorted(
            admin_defs_by_term[term],
            key=lambda d: (d["short_title"], d["citation"], d["line"], d["body"]),
        )
        divergent_pair: tuple[dict[str, Any], dict[str, Any]] | None = None
        for rd in reg_defs:
            reg_norm = _normalize_def_body(rd["body"])
            for ud in upper_defs:
                if _normalize_def_body(ud["body"]) != reg_norm:
                    divergent_pair = (rd, ud)
                    break
            if divergent_pair is not None:
                break
        if divergent_pair is None:
            continue
        chosen_reg, divergent_upper = divergent_pair
        cross_tier_divergent_terms += 1
        add_fault({
            "id": nba.stable_fault_id(f"admin-def-conflict:{term}"),
            "family": "logic",
            "kind": "conflictingDefinition",
            "basis": "mechanical",
            "department": "行政法规",
            "statute": chosen_reg["statute"],
            "short_title": chosen_reg["short_title"],
            "citation": chosen_reg["citation"],
            "source_file": chosen_reg["source_file"],
            "line": chosen_reg["line"],
            "is_unnumbered_line": chosen_reg.get("is_unnumbered_line", False),
            "words": f"「{term}」({chosen_reg['short_title']})：{chosen_reg['body'][:120]}",
            "target_citation": divergent_upper["citation"],
            "explanation": (
                f"跨层级术语「{term}」在行政法规（{chosen_reg['citation']}）与上位全国性法律"
                f"（{divergent_upper['citation']}）中均设明文定义且外延表述存在差异，需法学复核作用域与一致性。"
            ),
            "as_of": AS_OF_DATE,
        })

    faults.sort(key=lambda f: (f["family"], f["kind"], f["short_title"], f["id"]))

    status_counts = lock_status_counts or {
        "in_force": len(admin_regs),
        "amended": 0,
        "repealed": 0,
        "undetermined": max(0, total_mirror_dirs - len(admin_regs)),
    }

    stats: dict[str, Any] = {
        "as_of": AS_OF_DATE,
        "pinned_mirror_commit": PINNED_COMMIT,
        "mirror_directories_total": total_mirror_dirs,
        "lock_status_counts": status_counts,
        "live_admin_regs_scanned": len(admin_regs),
        "unnumbered_admin_regs_scanned": sum(1 for r in admin_regs if r.is_unnumbered),
        "unnumbered_text_lines_scanned": unnumbered_text_lines_scanned,
        "pending_amendment_regs_scanned": sum(1 for r in admin_regs if r.has_pending_amendment),
        "upper_live_statutes_loaded": len(live_upper_all),
        "upper_statutes_indexed": len(live_upper),
        "upper_decision_files_excluded": len(excluded_upper_decisions),
        "repealed_registry_size": len(repealed_registry),
        "total_articles_scanned": total_articles,
        "total_paragraphs_scanned": total_paragraphs,
        "total_references_checked": total_checked_refs,
        "total_definitions_extracted": total_admin_defs,
        "cross_tier_divergent_terms": cross_tier_divergent_terms,
        "enactment_repealed_hits": enactment_repealed_hits,
        "filter_stats": dict(sorted(filter_stats.items())),
        "fault_counts_by_family": dict(sorted(collections.Counter(f["family"] for f in faults).items())),
        "fault_counts_by_kind": dict(sorted(collections.Counter(f["kind"] for f in faults).items())),
        "fault_counts_by_basis": dict(sorted(collections.Counter(f["basis"] for f in faults).items())),
        "total_faults": len(faults),
    }
    return faults, stats


def run_seeded_mutation_benchmark(
    admin_regs: list[AdminRegRecord],
    upper_statutes: list[nba.StatuteRecord],
    repealed_registry: dict[str, dict[str, Any]],
) -> dict[str, Any]:
    """Inject 250 known synthetic faults (50 per class x 5 classes) and score exact expected-ID intersection."""
    candidates = [
        r for r in admin_regs
        if not r.is_unnumbered and len(r.articles) >= 15
        and 9 in r.articles and 10 in r.articles and 11 in r.articles
    ][:50]
    if len(candidates) < 50:
        raise RuntimeError(f"Need 50 multi-article admin regulations for mutation benchmark, got {len(candidates)}")

    baseline_faults, _ = audit_admin_regs(candidates, upper_statutes, repealed_registry)
    base_ids = {f["id"] for f in baseline_faults}

    mutated = copy.deepcopy(candidates)
    expected_ids: dict[str, set[str]] = {
        "refToInactive": set(),
        "danglingRef": set(),
        "designationGap": set(),
        "punctuation": set(),
        "staleName": set(),
    }

    for r in mutated:
        keys = sorted((k for k in r.articles if k != 10), key=article_parts)

        # 1. refToInactive (pick a clean article/para 1 without baseline 合同法 fault)
        art_ref = next(
            k for k in keys[3:]
            if r.articles[k].paragraphs
            and nba.stable_fault_id(f"admin-repealed-ref:{r.short_title}:{k}:{r.articles[k].paragraphs[0].para_no}:合同法") not in base_ids
        )
        p_ref = r.articles[art_ref].paragraphs[0]
        p_ref.text += " 依照《合同法》第十条办理。"
        expected_ids["refToInactive"].add(
            nba.stable_fault_id(f"admin-repealed-ref:{r.short_title}:{art_ref}:{p_ref.para_no}:合同法")
        )

        # 2. danglingRef (article 9999 out of range)
        art_dang = next(
            k for k in keys[3:]
            if r.articles[k].paragraphs
            and nba.stable_fault_id(f"admin-self-art:{r.short_title}:{k}:{r.articles[k].paragraphs[0].para_no}:9999") not in base_ids
        )
        p_dang = r.articles[art_dang].paragraphs[0]
        p_dang.text += " 违反本条例第九千九百九十九条规定的，依法追责。"
        expected_ids["danglingRef"].add(
            nba.stable_fault_id(f"admin-self-art:{r.short_title}:{art_dang}:{p_dang.para_no}:9999")
        )

        # 3. designationGap (delete article 10 so 9 jumps to 11)
        gap_id = nba.stable_fault_id(f"admin-num-gap:{r.short_title}:10:11")
        if gap_id in base_ids:
            raise RuntimeError(f"Baseline already has gap 10..11 in {r.short_title}")
        del r.articles[10]
        expected_ids["designationGap"].add(gap_id)

        # 4. punctuation (pick an article whose baseline fullwidth/halfwidth delimiters are balanced)
        art_punct = next(
            k for k in keys[4:]
            if r.articles[k].paragraphs
            and r.articles[k].full_text.count("（") == r.articles[k].full_text.count("）")
            and r.articles[k].full_text.count("(") == r.articles[k].full_text.count(")")
        )
        r.articles[art_punct].paragraphs[0].text += "（未闭合测试括号"
        expected_ids["punctuation"].add(
            nba.stable_fault_id(f"admin-punct:{r.short_title}:{art_punct}:（）")
        )

        # 5. staleName (pick an article/para 1 without baseline 工商行政管理部门 fault)
        art_stale = next(
            k for k in keys[5:]
            if r.articles[k].paragraphs
            and nba.stable_fault_id(f"admin-stale-org:{r.short_title}:{k}:{r.articles[k].paragraphs[0].para_no}:工商行政管理部门") not in base_ids
        )
        p_stale = r.articles[art_stale].paragraphs[0]
        p_stale.text += " 由工商行政管理部门依法查处。"
        expected_ids["staleName"].add(
            nba.stable_fault_id(f"admin-stale-org:{r.short_title}:{art_stale}:{p_stale.para_no}:工商行政管理部门")
        )

    for kind, id_set in expected_ids.items():
        if len(id_set) != len(candidates) or not id_set.isdisjoint(base_ids):
            raise RuntimeError(f"Invalid seeded expectation set for {kind}: len={len(id_set)}")

    new_faults, _ = audit_admin_regs(mutated, upper_statutes, repealed_registry)
    caught_ids = {f["id"] for f in new_faults} - base_ids

    results = {}
    for kind, id_set in expected_ids.items():
        total = len(id_set)
        caught = len(id_set & caught_ids)
        results[kind] = {
            "seeded": total,
            "caught": caught,
            "recall": round(caught / total, 4) if total else 0.0,
        }
    total_seeded = sum(len(s) for s in expected_ids.values())
    total_caught = sum(v["caught"] for v in results.values())
    return {
        "matching_mode": "exact_expected_id_intersection",
        "total_seeded": total_seeded,
        "total_caught": total_caught,
        "overall_recall": round(total_caught / total_seeded, 4) if total_seeded else 0.0,
        "by_kind": results,
    }


def _emit_chunked_list_and_theorem(
    lines: list[str],
    *,
    list_name: str,
    elem_type: str,
    rows: list[str],
    thm_name: str,
    thm_doc: str,
    pred_fn: str,
    chunk_size: int = CHUNK_SIZE,
) -> None:
    """Emit either direct `decide` or right-associated chunked `list_all_append` proofs."""
    if len(rows) <= chunk_size:
        lines.append(f"def {list_name} : List {elem_type} := [")
        for idx, row in enumerate(rows):
            comma = "," if idx + 1 < len(rows) else ""
            lines.append(f"  {row}{comma}")
        lines.append("]")
        lines.append("")
        lines.append(f"/-- {thm_doc} -/")
        lines.append(f"theorem {thm_name} :")
        lines.append(f"    {list_name}.all ({pred_fn}) = true := by decide")
        lines.append("")
        return

    chunks = [rows[i:i + chunk_size] for i in range(0, len(rows), chunk_size)]
    for cidx, chunk in enumerate(chunks):
        lines.append(f"def {list_name}_chunk_{cidx} : List {elem_type} := [")
        for idx, row in enumerate(chunk):
            comma = "," if idx + 1 < len(chunk) else ""
            lines.append(f"  {row}{comma}")
        lines.append("]")
        lines.append("")

    # Right-associated list definition so `unfold` matches right-associated `list_all_append`
    expr = f"{list_name}_chunk_{len(chunks) - 1}"
    for cidx in range(len(chunks) - 2, -1, -1):
        expr = f"{list_name}_chunk_{cidx} ++ ({expr})"
    lines.append(f"def {list_name} : List {elem_type} := {expr}")
    lines.append("")
    lines.append(f"/-- {thm_doc} -/")
    lines.append(f"theorem {thm_name} :")
    lines.append(f"    {list_name}.all ({pred_fn}) = true := by")
    lines.append(f"  unfold {list_name}")
    for cidx in range(len(chunks)):
        lines.append(f"  have h{cidx} : ({list_name}_chunk_{cidx}).all ({pred_fn}) = true := by decide")
    proof_expr = f"h{len(chunks) - 1}"
    for cidx in range(len(chunks) - 2, -1, -1):
        proof_expr = f"list_all_append h{cidx} ({proof_expr})"
    lines.append(f"  exact {proof_expr}")
    lines.append("")


def generate_lean_certificate(
    faults: list[dict[str, Any]],
    stats: dict[str, Any],
    repealed_registry: dict[str, dict[str, Any]],
    *,
    chunk_size: int = CHUNK_SIZE,
) -> str:
    """Generate zero-sorry, chunk-safe Lean 4 kernel certificate `CnLaw.Generated.AdminRegAudit`."""
    proved_repealed = [f for f in faults if f["kind"] == "refToInactive" and f["basis"] == "proved"]
    proved_dangling = [f for f in faults if f["kind"] == "danglingRef" and f["basis"] == "proved"]
    proved_gaps = [f for f in faults if f["kind"] == "designationGap" and f["basis"] == "proved"]
    proved_punct = [f for f in faults if f["kind"] == "punctuation" and f["basis"] == "proved"]

    status_counts = stats["lock_status_counts"]
    lines: list[str] = [
        "/-!",
        "# CnLaw.Generated.AdminRegAudit — 国务院行政法规全量静态体检内核证明",
        "",
        f"镜像锚点：`lexifina/china-law@{PINNED_COMMIT}` · 基准日：`{AS_OF_DATE}`",
        (
            f"覆盖固定镜像全部 {stats['mirror_directories_total']} 个行政法规目录"
            f"（现行有效扫描 {stats['live_admin_regs_scanned']} 部，共 {stats['total_articles_scanned']} 条）。"
        ),
        "请勿手工修改；重生成运行 `python scripts/admin_reg_batch_audit.py --mirror <path> --write`。",
        "-/",
        "",
        "namespace CnLaw.Generated.AdminRegAudit",
        "",
        f"def asOfDay : Nat := {AS_OF_INT}",
        f"def pinnedMirrorCommit : String := {nba.lean_str(PINNED_COMMIT)}",
        f"def mirrorDirectoryCount : Nat := {stats['mirror_directories_total']}",
        f"def inForceCount : Nat := {status_counts.get('in_force', 0)}",
        f"def amendedCount : Nat := {status_counts.get('amended', 0)}",
        f"def repealedCount : Nat := {status_counts.get('repealed', 0)}",
        f"def undeterminedCount : Nat := {status_counts.get('undetermined', 0)}",
        f"def totalArticlesScanned : Nat := {stats['total_articles_scanned']}",
        "",
        "structure RepealedStatuteEntry where",
        "  shortTitle : String",
        "  repealedOn : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure RepealedCitationWitness where",
        "  faultId : String",
        "  sourceReg : String",
        "  targetStatute : String",
        "  deriving DecidableEq, Repr",
        "",
        "structure DanglingArticleWitness where",
        "  faultId : String",
        "  sourceReg : String",
        "  targetStatute : String",
        "  citedBase : Nat",
        "  targetMaxBase : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure DanglingParaWitness where",
        "  faultId : String",
        "  sourceReg : String",
        "  targetStatute : String",
        "  targetArt : String",
        "  citedPara : Nat",
        "  actualParas : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure NumberingGapWitness where",
        "  faultId : String",
        "  regTitle : String",
        "  prevBase : Nat",
        "  nextBase : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "structure PunctuationWitness where",
        "  faultId : String",
        "  regTitle : String",
        "  leftCount : Nat",
        "  rightCount : Nat",
        "  deriving DecidableEq, Repr",
        "",
        "private theorem list_all_append {α : Type} {p : α → Bool} {xs ys : List α}",
        "    (hx : xs.all p = true) (hy : ys.all p = true) :",
        "    (xs ++ ys).all p = true := by",
        "  simp [List.all_append, hx, hy]",
        "",
        "def repealedRegistry : List RepealedStatuteEntry := [",
    ]
    sorted_reg = sorted(repealed_registry.items())
    for idx, (rname, rinfo) in enumerate(sorted_reg):
        comma = "," if idx + 1 < len(sorted_reg) else ""
        lines.append(f"  ⟨{nba.lean_str(rname)}, {rinfo['repealed_int']}⟩{comma}")
    lines.extend([
        "]",
        "",
        "def isRepealedBefore (name : String) (day : Nat) : Bool :=",
        "  repealedRegistry.any (fun r => r.shortTitle == name && r.repealedOn ≤ day)",
        "",
        "/-- Mirror accounting conservation: four-state partition sums to 716 directories. -/",
        "theorem catalog_partition_sound :",
        "    inForceCount + amendedCount + repealedCount + undeterminedCount = mirrorDirectoryCount := by decide",
        "",
        "/-- Every recorded repealed statute/regulation in the registry took effect on or before `asOfDay`. -/",
        "theorem repealed_registry_dates_valid :",
        "    repealedRegistry.all (fun r => r.repealedOn ≤ asOfDay) = true := by decide",
        "",
    ])

    repealed_rows = [
        f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(f['proof_meta']['source_statute'])}, {nba.lean_str(f['proof_meta']['target_statute'])}⟩"
        for f in proved_repealed
    ]
    _emit_chunked_list_and_theorem(
        lines,
        list_name="repealedCitationWitnesses",
        elem_type="RepealedCitationWitness",
        rows=repealed_rows,
        thm_name="all_repealed_citations_verified",
        thm_doc="Every proved repealed-statute citation targets a norm repealed on or before `asOfDay`.",
        pred_fn="fun w => isRepealedBefore w.targetStatute asOfDay",
        chunk_size=chunk_size,
    )

    dangling_rows: list[str] = []
    for f in proved_dangling:
        pm = f.get("proof_meta", {})
        if pm.get("type") == "dangling_art":
            base = int(pm["target_art"].split("_")[0])
            mx = int(pm["target_max_base"])
            if base > mx:
                dangling_rows.append(
                    f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(pm['source_statute'])}, "
                    f"{nba.lean_str(pm['target_statute'])}, {base}, {mx}⟩"
                )
    _emit_chunked_list_and_theorem(
        lines,
        list_name="danglingOutOfRangeWitnesses",
        elem_type="DanglingArticleWitness",
        rows=dangling_rows,
        thm_name="all_dangling_out_of_range_verified",
        thm_doc="Every proved out-of-range dangling citation exceeds the target statute/regulation maximum article.",
        pred_fn="fun w => w.targetMaxBase < w.citedBase",
        chunk_size=chunk_size,
    )

    dangling_para_rows: list[str] = []
    for f in proved_dangling:
        pm = f.get("proof_meta", {})
        if pm.get("type") == "dangling_para":
            cited_p = int(pm["target_para"])
            actual_p = int(pm["actual_paras"])
            if cited_p > actual_p:
                dangling_para_rows.append(
                    f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(pm['source_statute'])}, "
                    f"{nba.lean_str(pm['target_statute'])}, {nba.lean_str(pm['target_art'])}, {cited_p}, {actual_p}⟩"
                )
    _emit_chunked_list_and_theorem(
        lines,
        list_name="danglingParaWitnesses",
        elem_type="DanglingParaWitness",
        rows=dangling_para_rows,
        thm_name="all_dangling_para_verified",
        thm_doc="Every proved out-of-range paragraph citation exceeds the target article's actual paragraph count.",
        pred_fn="fun w => w.actualParas < w.citedPara",
        chunk_size=chunk_size,
    )

    gap_rows: list[str] = []
    for f in proved_gaps:
        pm = f.get("proof_meta", {})
        if pm.get("type") == "gap":
            gap_rows.append(
                f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(pm['statute'])}, {int(pm['prev'])}, {int(pm['next'])}⟩"
            )
    _emit_chunked_list_and_theorem(
        lines,
        list_name="numberingGapWitnesses",
        elem_type="NumberingGapWitness",
        rows=gap_rows,
        thm_name="all_numbering_gaps_verified",
        thm_doc="Every proved numbering gap skips at least one integer article number.",
        pred_fn="fun w => w.prevBase + 1 < w.nextBase",
        chunk_size=chunk_size,
    )

    punct_rows = [
        f"⟨{nba.lean_str(f['id'])}, {nba.lean_str(f['proof_meta']['statute'])}, "
        f"{int(f['proof_meta']['left'])}, {int(f['proof_meta']['right'])}⟩"
        for f in proved_punct
    ]
    _emit_chunked_list_and_theorem(
        lines,
        list_name="punctuationWitnesses",
        elem_type="PunctuationWitness",
        rows=punct_rows,
        thm_name="all_punctuation_imbalances_verified",
        thm_doc="Every proved delimiter imbalance has strictly unequal opening and closing counts.",
        pred_fn="fun w => w.leftCount != w.rightCount",
        chunk_size=chunk_size,
    )

    lines.extend(["end CnLaw.Generated.AdminRegAudit", ""])
    return "\n".join(lines)


def extract_lean_witness_ids_by_decl(lean_text: str) -> dict[str, set[str]]:
    """Trace witnessed fault IDs forward from each Lean theorem through its referenced list(s)."""
    literal_lists: dict[str, set[str]] = {}
    for m in _WITNESS_BLOCK_RE.finditer(lean_text):
        def_name = m.group("name")
        if def_name in literal_lists:
            raise ValueError(f"Duplicate Lean witness list definition: {def_name!r}")
        literal_lists[def_name] = set(_WITNESS_ID_RE.findall(m.group("body")))

    expr_lists: dict[str, str] = {}
    for m in _WITNESS_EXPR_DEF_RE.finditer(lean_text):
        def_name = m.group("name")
        rhs = m.group("rhs").strip()
        if rhs.startswith("["):
            continue
        if def_name in literal_lists or def_name in expr_lists:
            raise ValueError(f"Duplicate Lean witness expression definition: {def_name!r}")
        expr_lists[def_name] = rhs

    thm_specs: dict[str, tuple[str, str]] = {}
    for m in _THEOREM_LIST_RE.finditer(lean_text):
        thm_name = m.group("thm")
        if thm_name in thm_specs:
            raise ValueError(f"Duplicate Lean witness theorem definition: {thm_name!r}")
        thm_specs[thm_name] = (m.group("list_name"), " ".join(m.group("pred").split()))

    def resolve_list_ids(name: str, visiting: set[str]) -> set[str]:
        if name in literal_lists:
            return set(literal_lists[name])
        if name not in expr_lists:
            raise ValueError(f"Undefined Lean witness list referenced: {name!r}")
        if name in visiting:
            raise ValueError(f"Cyclic Lean witness list reference: {name!r}")
        rhs_expr = expr_lists[name]
        depth = 0
        for ch in rhs_expr:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    raise ValueError(f"Unbalanced parentheses in Lean witness list expression {name!r}: {rhs_expr!r}")
        if depth != 0:
            raise ValueError(f"Unbalanced parentheses in Lean witness list expression {name!r}: {rhs_expr!r}")
        ids: set[str] = set()
        for raw_op in rhs_expr.split("++"):
            op = raw_op.strip().lstrip("(").rstrip(")").strip()
            if not re.fullmatch(r"[A-Za-z0-9_]+", op):
                raise ValueError(f"Unsupported Lean witness list expression in {name!r}: {raw_op!r}")
            ids.update(resolve_list_ids(op, visiting | {name}))
        return ids

    by_decl: dict[str, set[str]] = {}
    for expected_list, (decl, expected_pred) in _WITNESS_THEOREM_SPECS.items():
        thm_short = decl.rsplit(".", 1)[-1]
        spec = thm_specs.get(thm_short)
        if spec is None:
            raise ValueError(f"Lean theorem {thm_short!r} missing or uses unexpected signature")
        actual_list, actual_pred = spec
        if actual_list != expected_list:
            raise ValueError(
                f"Lean theorem {thm_short!r} must quantify over {expected_list!r}, found {actual_list!r}"
            )
        if actual_pred != " ".join(expected_pred.split()):
            raise ValueError(
                f"Lean theorem {thm_short!r} must verify predicate {expected_pred!r}, found {actual_pred!r}"
            )
        by_decl[decl] = resolve_list_ids(expected_list, set())
    return by_decl


def verify_rows_against_lean_witnesses(rows: list[dict[str, Any]], lean_text: str) -> None:
    """Fail-closed check that every `proved` row is witnessed in its declared Lean theorem."""
    witnessed = extract_lean_witness_ids_by_decl(lean_text)
    for row in rows:
        if re.search(r"全文第\d+款", row["citation"]):
            raise ValueError(f"Fabricated unnumbered paragraph citation found: {row['citation']!r}")
        if row["basis"] == "proved":
            decl = row["lean_decl"]
            if not decl or decl not in witnessed:
                raise ValueError(f"Proved fault {row['id']} has invalid lean_decl: {decl!r}")
            if row["id"] not in witnessed[decl]:
                raise ValueError(
                    f"Proved fault {row['id']} ({row['citation']}) missing from Lean witness list for {decl}"
                )
        elif row["lean_decl"]:
            raise ValueError(f"Non-proved fault {row['id']} must not declare lean_decl={row['lean_decl']!r}")


def build_exports_payload(
    faults: list[dict[str, Any]],
    stats: dict[str, Any],
    mutation: dict[str, Any],
    repealed_registry: dict[str, dict[str, Any]],
) -> tuple[bytes, bytes, bytes, bytes, bytes]:
    """Build deterministic UTF-8 LF byte payloads for CSV, JSONL, summary JSON, report MD, and Lean."""
    csv_cols = [
        "id", "family", "kind", "basis", "department", "citation",
        "official_url", "words", "target_citation", "explanation", "lean_decl", "as_of",
    ]
    lean_decl_map = {
        "refToInactive": f"{LEAN_MODULE}.all_repealed_citations_verified",
        "danglingRef": f"{LEAN_MODULE}.all_dangling_out_of_range_verified",
        "designationGap": f"{LEAN_MODULE}.all_numbering_gaps_verified",
        "punctuation": f"{LEAN_MODULE}.all_punctuation_imbalances_verified",
    }
    clean_rows = []
    for f in faults:
        lean_decl = ""
        if f["basis"] == "proved":
            if f["kind"] == "danglingRef" and f.get("proof_meta", {}).get("type") == "dangling_para":
                lean_decl = f"{LEAN_MODULE}.all_dangling_para_verified"
            else:
                lean_decl = lean_decl_map.get(f["kind"], "")
        url = f"https://github.com/lexifina/china-law/blob/{PINNED_COMMIT}/{f['source_file']}"
        if f.get("is_unnumbered_line") and f.get("line"):
            url = f"{url}#L{f['line']}"
        clean_rows.append({
            "id": f["id"],
            "family": f["family"],
            "kind": f["kind"],
            "basis": f["basis"],
            "department": f["department"],
            "citation": f["citation"],
            "official_url": url,
            "words": f["words"],
            "target_citation": f["target_citation"],
            "explanation": f["explanation"],
            "lean_decl": lean_decl,
            "as_of": f["as_of"],
        })

    lean_text = generate_lean_certificate(faults, stats, repealed_registry)
    verify_rows_against_lean_witnesses(clean_rows, lean_text)

    import io

    csv_buf = io.StringIO()
    writer = csv.DictWriter(csv_buf, fieldnames=csv_cols, lineterminator="\n")
    writer.writeheader()
    writer.writerows(clean_rows)
    csv_bytes = csv_buf.getvalue().encode("utf-8")

    jsonl_bytes = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in clean_rows).encode("utf-8")
    summary_payload = {**stats, "seeded_mutation_recall": mutation}
    summary_bytes = encode_json_bytes(summary_payload)

    report_bytes = render_audit_report(faults, summary_payload).encode("utf-8")
    lean_bytes = lean_text.encode("utf-8")
    return csv_bytes, jsonl_bytes, summary_bytes, report_bytes, lean_bytes


def render_audit_report(faults: list[dict[str, Any]], summary: dict[str, Any]) -> str:
    """Deterministically render `reports/admin_regs_static_audit.md`."""
    by_kind = summary["fault_counts_by_kind"]
    by_basis = summary["fault_counts_by_basis"]
    sc = summary["lock_status_counts"]
    mutation = summary["seeded_mutation_recall"]
    filter_sum = sum(summary["filter_stats"].values())

    top_enact = [
        f for f in faults
        if f["kind"] == "refToInactive" and f.get("proof_meta", {}).get("in_enactment_clause")
    ][:15]
    top_repealed = [f for f in faults if f["kind"] == "refToInactive"][:20]
    cross_dangling = [
        f for f in faults
        if f["kind"] == "danglingRef" and f.get("proof_meta", {}).get("cross_tier")
    ][:20]
    self_dangling = [
        f for f in faults
        if f["kind"] == "danglingRef" and not f.get("proof_meta", {}).get("cross_tier")
    ][:15]
    top_gaps = [f for f in faults if f["kind"] == "designationGap"][:15]
    top_punct = [f for f in faults if f["kind"] == "punctuation"][:15]
    top_defs = [f for f in faults if f["kind"] == "conflictingDefinition"][:15]

    lines: list[str] = [
        "# 国务院行政法规全量确定性静态体检报告（阶段二）",
        "",
        (
            f"> **扫描基准日**：`{summary['as_of']}` · **固定语料锚点**：`lexifina/china-law@{PINNED_COMMIT[:10]}` · "
            "**方法论**：100% 确定性静态分析 + Lean 4 纯内核证明（零大模型）"
        ),
        "> 本文件由 `scripts/admin_reg_batch_audit.py` 自动生成，严禁手改。",
        "",
        "## 一、全量体检总览",
        "",
        "| 核心指标 | 实测数值 |",
        "| --- | ---: |",
        (
            f"| 镜像 `行政法规/` 对账总目录 | **{summary['mirror_directories_total']} 部**（现行有效扫描 **{summary['live_admin_regs_scanned']} 部**，"
            f"其中含待施行新版前版 {summary['pending_amendment_regs_scanned']} 部、无条号全文 {summary['unnumbered_admin_regs_scanned']} 部；"
            f"已废止 {sc.get('repealed', 0)} 部、镜像滞后 {sc.get('amended', 0)} 部、待核 {sc.get('undetermined', 0)} 部） |"
        ),
        (
            f"| 逐条解析现行行政法规条文 / 款 | **{summary['total_articles_scanned']:,} 条 / {summary['total_paragraphs_scanned']:,} 款**"
            f"（另含无条号全文 {summary.get('unnumbered_text_lines_scanned', 0):,} 行） |"
        ),
        (
            f"| 交叉核验上位全国性法律基座 | 加载现行 **{summary.get('upper_live_statutes_loaded', 0)} 部**，"
            f"纳入条文/定义交叉索引 **{summary.get('upper_statutes_indexed', 0)} 部**"
            f"（排除 **{summary.get('upper_decision_files_excluded', 0)} 部**非分条式全国人大常委会决定/决议） |"
        ),
        f"| 核验跨层级/跨规/规内显式引用 | **{summary['total_references_checked']:,} 处** |",
        f"| 抽取显式法定定义（跨层级同名异义候选） | **{summary['total_definitions_extracted']:,} 条**（**{summary['cross_tier_divergent_terms']} 个术语**） |",
        f"| 反假阳性过滤器自动排除（废止声明/过渡条款/格式豁免） | **{filter_sum:,} 处** |",
        (
            f"| 检出静态问题总数 | **{summary['total_faults']:,} 处**（Lean 内核证成 `proved`: **{by_basis.get('proved', 0):,} 处**，"
            f"`mechanical`: **{by_basis.get('mechanical', 0):,} 处**） |"
        ),
        f"| 其中在第一条制定依据直接援引已废止旧法 | **{summary['enactment_repealed_hits']} 处** |",
        f"| 变异注入召回率基准（{mutation['total_seeded']} 处已知缺陷） | **{mutation['overall_recall']*100:.1f}%**（{mutation['total_caught']}/{mutation['total_seeded']}） |",
        "",
        "## 二、按缺陷家族与细类分布（对齐 `STANDARDS.md`）",
        "",
        "| 家族 (Family) | 细类 (Kind) | 判定依据 (Basis) | 检出数 | 含义说明 |",
        "| --- | --- | --- | ---: | --- |",
        f"| `reference` | `refToInactive` | `proved` | **{by_kind.get('refToInactive', 0)}** | 现行行政法规在正文或制定依据仍援引已明文废止的法律/行政法规 |",
        f"| `reference` | `danglingRef` | `proved` / `mechanical` | **{by_kind.get('danglingRef', 0)}** | 现行行政法规援引不存在的上位法/同位法或本法规条号、款号（条号/款号越界由 Lean 证成，区间内缺号/相对引用标 `mechanical`） |",
        f"| `numbering` | `designationGap` | `proved` / `mechanical` | **{by_kind.get('designationGap', 0)}** | 条号序列存在跳号缺口（跳号间隔由 Lean 证成，首条缺口标 `mechanical`） |",
        f"| `numbering` | `duplicateDesignation` | `mechanical` | **{by_kind.get('duplicateDesignation', 0)}** | 同一行政法规内条号重复 |",
        f"| `wording` | `punctuation` | `proved` | **{by_kind.get('punctuation', 0)}** | 条文内 `（）`、`()`、`《》` 成对符号数量不平衡 |",
        f"| `logic` | `conflictingDefinition` | `mechanical` | **{by_kind.get('conflictingDefinition', 0)}** | 行政法规与上位全国性法律对同一术语的明文定义表述存在差异（机械候选） |",
        f"| `outdated` | `staleName` | `mechanical` | **{by_kind.get('staleName', 0)}** | 现行行政法规仍沿用 2018/2023 机构改革前已更名/撤销机构名称 |",
        "",
        "## 三、典型高信号检出摘要",
        "",
        f"### 3.1 第一条制定依据直接援引已废止上位法（共 {summary['enactment_repealed_hits']} 处，展示前 {len(top_enact)} 处）",
        "",
    ]
    if top_enact:
        lines.extend(["| 法规条文位置 | 援引的已废止依据 | 原文摘录 |", "| --- | --- | --- |"])
        for f in top_enact:
            w = f["words"].replace("|", "｜").replace("\n", " ")[:110]
            lines.append(f"| {f['citation']} | {f['target_citation']} | {w} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"### 3.2 现行行政法规援引已废止法规全览（共 {by_kind.get('refToInactive', 0)} 处，展示前 {len(top_repealed)} 处）",
        "",
    ])
    if top_repealed:
        lines.extend(["| 法规条文位置 | 援引的已废止法规 | 原文摘录 |", "| --- | --- | --- |"])
        for f in top_repealed:
            w = f["words"].replace("|", "｜").replace("\n", " ")[:110]
            lines.append(f"| {f['citation']} | {f['target_citation']} | {w} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"### 3.3 跨层级上位法条号/款号悬空（展示前 {len(cross_dangling)} 处）",
        "",
    ])
    if cross_dangling:
        lines.extend(["| 行政法规位置 | 悬空上位法目标 | 说明 |", "| --- | --- | --- |"])
        for f in cross_dangling:
            lines.append(f"| {f['citation']} | {f['target_citation']} | {f['explanation'].replace('|', '｜')[:120]} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"### 3.4 规内/同位条号断链与编号/标点样本（展示部分）",
        "",
    ])
    sample_struct = self_dangling + top_gaps + top_punct
    if sample_struct:
        lines.extend(["| 类别 | 位置 | 说明 |", "| --- | --- | --- |"])
        for f in sample_struct[:20]:
            lines.append(f"| `{f['kind']}` | {f['citation']} | {f['explanation'].replace('|', '｜')[:120]} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        f"### 3.5 跨层级法定定义同名异义机械候选（共 {len(top_defs)}/{summary['cross_tier_divergent_terms']} 处）",
        "",
    ])
    if top_defs:
        lines.extend(["| 行政法规定义位置 | 对照上位法律位置 | 说明 |", "| --- | --- | --- |"])
        for f in top_defs:
            lines.append(f"| {f['citation']} | {f['target_citation']} | {f['explanation'].replace('|', '｜')[:120]} |")
    else:
        lines.append("（无检出项）")

    lines.extend([
        "",
        "## 四、产物与可复现验证",
        "",
        "- 标准化缺陷清单（`STANDARDS.md`）：`results/admin_regs/faults.csv`、`results/admin_regs/faults.jsonl`、`results/admin_regs/summary.json`",
        "- Lean 4 纯内核证明证书：`CnLaw/Generated/AdminRegAudit.lean`（由 `verify.py` 全量内核公理审计，合入后由 `sync_registry.py` 自动登记至 `CnLaw.lean` 与 `CnLaw/AxiomAudit.lean`）",
        "- 离线复核：`python scripts/admin_reg_batch_audit.py --check`",
        "- 镜像重算复核：`python scripts/admin_reg_batch_audit.py --mirror <CHECKOUT> --check`",
        "",
    ])
    return "\n".join(lines)


def verify_committed_artifacts(
    *,
    results_dir: Path = OUT_RESULTS_DIR,
    report_path: Path = OUT_REPORT_PATH,
    lean_path: Path = OUT_LEAN_PATH,
) -> dict[str, Any]:
    """Offline verification of committed Phase 2 CSV/JSONL/summary/report/Lean certificate & theorem discovery."""
    import sync_registry  # noqa: E402

    required = [
        results_dir / "faults.csv",
        results_dir / "faults.jsonl",
        results_dir / "summary.json",
        report_path,
        lean_path,
    ]
    for p in required:
        raw = p.read_bytes()
        if b"\r\n" in raw:
            raise ValueError(f"CRLF line endings found in {p.as_posix()}")
        if raw.startswith(b"\xef\xbb\xbf"):
            raise ValueError(f"UTF-8 BOM found in {p.as_posix()}")

    summary = json.loads((results_dir / "summary.json").read_text(encoding="utf-8"))
    if summary.get("as_of") != AS_OF_DATE or summary.get("pinned_mirror_commit") != PINNED_COMMIT:
        raise ValueError("summary.json baseline mismatch")

    with (results_dir / "faults.csv").open(encoding="utf-8", newline="") as cf:
        csv_rows = list(csv.DictReader(cf))
    jsonl_rows = [
        json.loads(line)
        for line in (results_dir / "faults.jsonl").read_text(encoding="utf-8").splitlines()
        if line.strip()
    ]
    if csv_rows != jsonl_rows:
        raise ValueError("faults.csv and faults.jsonl diverge")
    if len(csv_rows) != summary.get("total_faults"):
        raise ValueError(f"total_faults mismatch: summary={summary.get('total_faults')} rows={len(csv_rows)}")

    by_kind = dict(sorted(collections.Counter(r["kind"] for r in csv_rows).items()))
    by_family = dict(sorted(collections.Counter(r["family"] for r in csv_rows).items()))
    by_basis = dict(sorted(collections.Counter(r["basis"] for r in csv_rows).items()))
    if by_kind != summary.get("fault_counts_by_kind"):
        raise ValueError("fault_counts_by_kind mismatch")
    if by_family != summary.get("fault_counts_by_family"):
        raise ValueError("fault_counts_by_family mismatch")
    if by_basis != summary.get("fault_counts_by_basis"):
        raise ValueError("fault_counts_by_basis mismatch")

    mutation = summary.get("seeded_mutation_recall", {})
    if mutation.get("overall_recall") != 1.0 or mutation.get("total_seeded") != 250:
        raise ValueError(f"Unexpected mutation recall in summary.json: {mutation}")

    lean_text = lean_path.read_text(encoding="utf-8")
    for forbidden in ("sorry", "admit", "native_decide", "axiom ", "maxRecDepth"):
        if forbidden in lean_text:
            raise ValueError(f"Forbidden token {forbidden!r} found in {lean_path.as_posix()}")
    verify_rows_against_lean_witnesses(csv_rows, lean_text)
    expected_full_names = sorted(f"{LEAN_MODULE}.{thm}" for thm in EXPECTED_THEOREMS)
    scanned_local = sorted(sync_registry.scan_public_theorems_in_source(lean_text))
    if scanned_local != expected_full_names:
        raise ValueError(
            f"Public theorems mismatch in {lean_path.as_posix()}: expected={expected_full_names}, got={scanned_local}"
        )

    if LEAN_MODULE not in sync_registry.discover_cnlaw_modules(ROOT):
        raise ValueError(f"{LEAN_MODULE} not discovered by sync_registry.discover_cnlaw_modules")
    discovered_map = sync_registry.discover_public_theorems_by_module(ROOT)
    if sorted(discovered_map.get(LEAN_MODULE, [])) != expected_full_names:
        raise ValueError(
            f"sync_registry.discover_public_theorems_by_module mismatch for {LEAN_MODULE}: {discovered_map.get(LEAN_MODULE)}"
        )

    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mirror", type=Path, help="Path to pinned read-only lexifina/china-law checkout")
    parser.add_argument("--write", action="store_true", help="Write results/admin_regs/, report, and Lean cert")
    parser.add_argument("--check", action="store_true", help="Verify committed outputs (and mirror parity if --mirror given)")
    args = parser.parse_args()

    if args.write and args.check:
        raise ValueError("Cannot combine --write and --check")

    if args.mirror:
        admin_regs, upper_statutes, lock, repealed_registry = load_admin_regs_and_upper_laws(args.mirror)
        faults, stats = audit_admin_regs(
            admin_regs,
            upper_statutes,
            repealed_registry,
            total_mirror_dirs=lock["counts"]["mirror_directories"],
            lock_status_counts=lock["counts"]["by_status"],
        )
        mutation = run_seeded_mutation_benchmark(admin_regs, upper_statutes, repealed_registry)
        csv_b, jsonl_b, summary_b, report_b, lean_b = build_exports_payload(
            faults, stats, mutation, repealed_registry
        )
        if args.write:
            OUT_RESULTS_DIR.mkdir(parents=True, exist_ok=True)
            OUT_REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
            OUT_LEAN_PATH.parent.mkdir(parents=True, exist_ok=True)
            (OUT_RESULTS_DIR / "faults.csv").write_bytes(csv_b)
            (OUT_RESULTS_DIR / "faults.jsonl").write_bytes(jsonl_b)
            (OUT_RESULTS_DIR / "summary.json").write_bytes(summary_b)
            OUT_REPORT_PATH.write_bytes(report_b)
            OUT_LEAN_PATH.write_bytes(lean_b)
            print(json.dumps({**stats, "seeded_mutation_recall": mutation}, ensure_ascii=False, indent=2))
            return 0
        if args.check:
            pairs = [
                (OUT_RESULTS_DIR / "faults.csv", csv_b),
                (OUT_RESULTS_DIR / "faults.jsonl", jsonl_b),
                (OUT_RESULTS_DIR / "summary.json", summary_b),
                (OUT_REPORT_PATH, report_b),
                (OUT_LEAN_PATH, lean_b),
            ]
            for path, expected in pairs:
                if path.read_bytes() != expected:
                    raise ValueError(f"Out-of-date generated artifact vs mirror: {path.as_posix()}")
            verify_committed_artifacts()
            print(
                f"Admin reg batch audit mirror + offline check passed "
                f"({stats['live_admin_regs_scanned']} regs, {stats['total_faults']} faults, "
                f"mutation_recall={mutation['overall_recall']*100:.1f}%)."
            )
            return 0
        print(json.dumps({**stats, "seeded_mutation_recall": mutation}, ensure_ascii=False, indent=2))
        return 0

    if args.check:
        summary = verify_committed_artifacts()
        print(
            f"Admin reg batch audit offline check passed "
            f"({summary['live_admin_regs_scanned']} regs, {summary['total_faults']} faults, "
            f"basis={summary['fault_counts_by_basis']})."
        )
        return 0

    parser.print_help()
    return 2


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, RuntimeError) as exc:
        sys.exit(str(exc))
