#!/usr/bin/env python3
"""Deterministic synchronization for CnLaw.lean module registry and bilingual STATUS snapshots.

Eliminates manual merge-conflict hotspots on:
  - CnLaw.lean (auto-generated sorted imports for all non-shard modules under CnLaw/)
  - docs/STATUS.md & docs/en/STATUS.md (auto-generated live metrics table)
  - README.md & README_EN.md (auto-generated live metrics summary line)

Usage:
  python scripts/sync_registry.py --all
  python scripts/sync_registry.py --sync-imports
  python scripts/sync_registry.py --sync-status
  python scripts/sync_registry.py --all --check
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent

STATUS_START = "<!-- status:start -->"
STATUS_END = "<!-- status:end -->"
SUMMARY_START = "<!-- status-summary:start -->"
SUMMARY_END = "<!-- status-summary:end -->"
SHARD_PART_RE = re.compile(r"^Part\d{3}\.lean$")


def discover_cnlaw_modules(root: Path = ROOT) -> list[str]:
    """Return all non-shard Lean modules under CnLaw/ (excluding AxiomAudit) in canonical layer order."""
    cnlaw_dir = root / "CnLaw"
    kernel: list[str] = []
    generated: list[str] = []
    top_level: list[str] = []
    semantics: list[str] = []
    other: list[str] = []

    for path in sorted(cnlaw_dir.rglob("*.lean")):
        if path.name == "AxiomAudit.lean":
            continue
        if SHARD_PART_RE.match(path.name):
            continue
        rel = path.relative_to(root).with_suffix("")
        mod = ".".join(rel.parts)
        if mod.startswith("CnLaw.Kernel."):
            kernel.append(mod)
        elif mod.startswith("CnLaw.Generated."):
            generated.append(mod)
        elif mod.startswith("CnLaw.Semantics."):
            semantics.append(mod)
        elif len(rel.parts) == 2:
            top_level.append(mod)
        else:
            other.append(mod)

    return sorted(kernel) + sorted(generated) + sorted(top_level) + sorted(semantics) + sorted(other)


def render_cnlaw_root(root: Path = ROOT) -> str:
    """Render deterministic CnLaw.lean root module file."""
    modules = discover_cnlaw_modules(root)
    imports = [f"import {m}" for m in modules]
    footer = [
        "",
        "/-!",
        "# CnLaw — Auto-Generated Root Module Registry",
        "",
        "DO NOT hand-edit import ordering here; regenerate with:",
        "  `python scripts/sync_registry.py --sync-imports`",
        "-/",
    ]
    return "\n".join(imports + footer) + "\n"


def collect_live_metrics(root: Path = ROOT) -> dict[str, Any]:
    """Read authoritative counts from manifest, audit reports, results, and Lean source tree."""
    manifest = json.loads((root / "corpus" / "manifest.json").read_text(encoding="utf-8"))
    audit = json.loads((root / "reports" / "skeleton_audit.json").read_text(encoding="utf-8"))
    summary = json.loads((root / "results" / "summary.json").read_text(encoding="utf-8"))

    corpora_count = len(manifest.get("corpora", []))
    historical_count = len(manifest.get("historical_editions", []))
    totals = audit.get("totals", {})
    numbered_articles = int(totals.get("articles", 0))
    unnumbered_sections = int(totals.get("unnumbered_sections", 0))
    paragraphs = int(totals.get("paragraphs", 0))
    items = int(totals.get("items", 0))
    resolved_refs = int(totals.get("resolved_refs", 0))
    historical_refs = int(totals.get("located_historical_refs", 0))
    external_refs = int(totals.get("external_refs", 0))

    lean_files = sorted((root / "CnLaw").rglob("*.lean")) + [root / "CnLaw.lean", root / "Main.lean"]
    axiom_audit_text = (root / "CnLaw" / "AxiomAudit.lean").read_text(encoding="utf-8")
    audited_theorems = len(re.findall(r"^\s*#print\s+axioms\s+", axiom_audit_text, re.MULTILINE))

    total_findings = int(summary.get("total_registered", summary.get("total_faults", 0)))
    confirmed_findings = int(summary.get("total_faults", 0))
    under_review_findings = int(summary.get("under_review", max(0, total_findings - confirmed_findings)))
    retained_defects = int(summary.get("by_taxonomy", {}).get("legislativeDefect", 0))
    if retained_defects == 0:
        faults_path = root / "results" / "faults.json"
        if faults_path.exists():
            faults_obj = json.loads(faults_path.read_text(encoding="utf-8"))
            rows = faults_obj if isinstance(faults_obj, list) else faults_obj.get("faults", [])
            retained_defects = sum(
                1 for r in rows
                if r.get("reviewStatus") == "confirmed" and r.get("taxonomy") == "legislativeDefect"
            )

    nat_path = root / "reports" / "national_310_benchmarks.json"
    nat = json.loads(nat_path.read_text(encoding="utf-8")) if nat_path.exists() else None

    return {
        "corpora_count": corpora_count,
        "historical_count": historical_count,
        "numbered_articles": numbered_articles,
        "unnumbered_sections": unnumbered_sections,
        "paragraphs": paragraphs,
        "items": items,
        "resolved_refs": resolved_refs,
        "historical_refs": historical_refs,
        "external_refs": external_refs,
        "lean_files": len(lean_files),
        "audited_theorems": audited_theorems,
        "total_findings": total_findings,
        "confirmed_findings": confirmed_findings,
        "under_review_findings": under_review_findings,
        "retained_defects": retained_defects,
        "national_310": nat,
    }


def render_status_table_zh(m: dict[str, Any]) -> str:
    unnum = f" + {m['unnumbered_sections']} 处无条号正文节点" if m["unnumbered_sections"] else ""
    lines = [
        "| 指标 | 数值 | 数据源 |",
        "|---|---:|---|",
        f"| 现行语料条目（民法典分编、附则分列）/ 另存历史版本 | **{m['corpora_count']} 份 / {m['historical_count']} 个历史版本** | [语料清单](../corpus/manifest.json) |",
        f"| 现行编号条文 / 款 / 项 | **{m['numbered_articles']:,} 条{unnum} / {m['paragraphs']:,} 款 / {m['items']:,} 项** | [结构核验](../reports/skeleton_audit.json) |",
        f"| 库内已解析条号互引 / 历史定位 / 库外 | **{m['resolved_refs']:,} / {m['historical_refs']} / {m['external_refs']}**（0 编号错误、0 括号失衡、0 未解析体内互引） | [引用证明](../CnLaw/Generated/SkeletonProofs.lean) |",
        f"| Lean 源文件 / 公开定理（零 `sorry` / 零自定义公理） | **{m['lean_files']} 个 / {m['audited_theorems']:,} 条** | [公理审计](../CnLaw/AxiomAudit.lean) |",
        f"| 登记发现与法学定性 | **{m['total_findings']} 项（{m['confirmed_findings']} 项沿用定性、{m['under_review_findings']} 项待复核；沿用定性中含 {m['retained_defects']} 项立法技术瑕疵）** | [现行分类统计](../results/summary.json) |",
    ]
    nat = m.get("national_310")
    if nat:
        lines.append(
            f"| 310 部全国性法律批量静态体检（零大模型） | **{nat['live_laws_scanned']}/{nat['catalog_total_laws']} 部现行法 · {nat['total_articles_scanned']:,} 条 · {nat['total_faults']} 处高信号发现（{nat['fault_counts_by_basis'].get('proved', 0)} 项 Lean 内核证成）** | [全网静态体检报告](../reports/national_310_static_audit.md) |"
        )
    return "\n".join(lines)


def render_status_table_en(m: dict[str, Any]) -> str:
    unnum = f" + {m['unnumbered_sections']} unnumbered sections" if m["unnumbered_sections"] else ""
    lines = [
        "| Metric | Count | Source |",
        "|---|---:|---|",
        f"| Current corpus entries (Civil Code books and supplement counted separately) / historical editions | **{m['corpora_count']} / {m['historical_count']} historical editions** | [Corpus manifest](../../corpus/manifest.json) |",
        f"| Current numbered articles / paragraphs / items | **{m['numbered_articles']:,}{unnum} / {m['paragraphs']:,} / {m['items']:,}** | [Structural audit](../../reports/skeleton_audit.json) |",
        f"| Resolved in-corpus article references / historical locations / external targets | **{m['resolved_refs']:,} / {m['historical_refs']} / {m['external_refs']}** (0 numbering errors, 0 parenthesis mismatches, 0 unresolved in-corpus refs) | [Reference proofs](../../CnLaw/Generated/SkeletonProofs.lean) |",
        f"| Lean source files / public theorems (zero `sorry` / zero custom axioms) | **{m['lean_files']} / {m['audited_theorems']:,}** | [Axiom audit](../../CnLaw/AxiomAudit.lean) |",
        f"| Registered findings and legal assessments | **{m['total_findings']} total ({m['confirmed_findings']} classifications retained, {m['under_review_findings']} under review; {m['retained_defects']} retained legislative technical defects)** | [Current summary](../../results/summary.json) |",
    ]
    nat = m.get("national_310")
    if nat:
        lines.append(
            f"| 310-statute national deterministic static audit | **{nat['live_laws_scanned']}/{nat['catalog_total_laws']} live laws · {nat['total_articles_scanned']:,} articles · {nat['total_faults']} high-signal findings ({nat['fault_counts_by_basis'].get('proved', 0)} Lean-proved)** | [National static audit](../../reports/national_310_static_audit.md) |"
        )
    return "\n".join(lines)


def render_readme_summary_zh(m: dict[str, Any]) -> str:
    unnum = f" + {m['unnumbered_sections']} 处无条号正文节点" if m["unnumbered_sections"] else ""
    return (
        f"全库现有 **{m['corpora_count']} 份现行语料（含 {m['historical_count']} 个历史版本）、"
        f"{m['numbered_articles']:,} 条编号条文{unnum}、{m['resolved_refs']:,} 处库内有效互引 + {m['historical_refs']} 处历史定位、"
        f"{m['lean_files']} 个 `.lean` 源文件、{m['audited_theorems']:,} 条全量通过公理审计的公开定理与 "
        f"{m['total_findings']} 项登记发现（{m['confirmed_findings']} 项沿用定性、{m['under_review_findings']} 项待复核）**，"
        f"并已入选 [`lexifina/awesome-formal-law`](https://github.com/lexifina/awesome-formal-law) 中国区首位。"
    )


def render_readme_summary_en(m: dict[str, Any]) -> str:
    unnum = f" plus {m['unnumbered_sections']} unnumbered sections" if m["unnumbered_sections"] else ""
    return (
        f"Cumulative repository coverage now stands at **{m['corpora_count']} current corpus entries "
        f"(plus {m['historical_count']} historical editions), {m['numbered_articles']:,} numbered articles{unnum}, "
        f"{m['resolved_refs']:,} live in-corpus cross-references plus {m['historical_refs']} historical location(s), "
        f"{m['lean_files']} `.lean` source files, {m['audited_theorems']:,} kernel-audited public theorems, and "
        f"{m['total_findings']} cataloged findings ({m['confirmed_findings']} classifications retained, "
        f"{m['under_review_findings']} under review)**—ranked #1 in China on "
        f"[`lexifina/awesome-formal-law`](https://github.com/lexifina/awesome-formal-law)."
    )


def replace_marker_block(text: str, start_marker: str, end_marker: str, replacement: str, label: str) -> str:
    pattern = re.compile(
        re.escape(start_marker) + r".*?" + re.escape(end_marker),
        flags=re.DOTALL,
    )
    if not pattern.search(text):
        raise ValueError(f"Missing marker pair {start_marker} .. {end_marker} in {label}")
    new_block = f"{start_marker}\n{replacement}\n{end_marker}"
    return pattern.sub(lambda _: new_block, text, count=1)


def sync_file(path: Path, expected: str, *, check: bool) -> bool:
    current = path.read_text(encoding="utf-8") if path.exists() else ""
    if current == expected:
        return True
    if check:
        print(f"OUT OF SYNC: {path.relative_to(ROOT).as_posix()}", file=sys.stderr)
        return False
    path.write_text(expected, encoding="utf-8", newline="\n")
    print(f"Updated {path.relative_to(ROOT).as_posix()}")
    return True


def run_sync(*, sync_imports: bool, sync_status: bool, check: bool, root: Path = ROOT) -> int:
    ok = True
    if sync_imports:
        ok &= sync_file(root / "CnLaw.lean", render_cnlaw_root(root), check=check)

    if sync_status:
        m = collect_live_metrics(root)
        targets = [
            (root / "docs" / "STATUS.md", STATUS_START, STATUS_END, render_status_table_zh(m)),
            (root / "docs" / "en" / "STATUS.md", STATUS_START, STATUS_END, render_status_table_en(m)),
            (root / "README.md", SUMMARY_START, SUMMARY_END, render_readme_summary_zh(m)),
            (root / "README_EN.md", SUMMARY_START, SUMMARY_END, render_readme_summary_en(m)),
        ]
        for path, start_m, end_m, block in targets:
            text = path.read_text(encoding="utf-8")
            updated = replace_marker_block(text, start_m, end_m, block, path.name)
            ok &= sync_file(path, updated, check=check)

    if check:
        if ok:
            print("Registry & status sync check passed.")
            return 0
        return 1
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--sync-imports", action="store_true", help="Regenerate CnLaw.lean imports")
    parser.add_argument("--sync-status", action="store_true", help="Regenerate STATUS.md and README metric blocks")
    parser.add_argument("--all", action="store_true", help="Run both --sync-imports and --sync-status")
    parser.add_argument("--check", action="store_true", help="Fail without writing if any file is out of sync")
    args = parser.parse_args()
    do_imports = args.all or args.sync_imports or (not args.sync_status)
    do_status = args.all or args.sync_status or (not args.sync_imports)
    return run_sync(sync_imports=do_imports, sync_status=do_status, check=args.check)


if __name__ == "__main__":
    raise SystemExit(main())
