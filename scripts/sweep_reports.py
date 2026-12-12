"""Run evidence and offline Markdown rendering for the national semantic sweep."""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path
from typing import Any

from national_batch_audit import AS_OF_DATE, PINNED_COMMIT
from sweep_evidence import article_sort_key, format_article

DEPARTMENTS = {
    "宪法": ("01_constitution", 442),
    "宪法相关法": ("02_constitutional_related", 442),
    "民法商法": ("03_civil_commercial", 443),
    "行政法": ("04_administrative", 444),
    "经济法": ("05_economic", 445),
    "社会法": ("06_social", 446),
    "生态环境法": ("07_ecological_environment", 447),
    "刑法": ("08_criminal", 448),
    "诉讼与非诉讼程序法": ("09_procedural", 449),
}
CATEGORY_ZH = {
    "arithmetic_cliff_or_inversion": "罚款/税费/量刑数值倒挂或断崖",
    "threshold_gap_or_overlap": "临界门槛真空或区间重叠",
    "logical_contradiction_or_deadlock": "逻辑冲突或程序死锁",
    "substantive_stale_or_broken_link": "跨法条号错位或援引已废止旧法",
    "procedure_or_limitation_clash": "程序与期限衔接冲突",
    "obligation_or_remedy_gap": "义务、罚则或救济主体缺口",
}
VERDICT_ZH = {
    "CONFIRMED_HIGH": "高优先级疑似立法技术瑕疵",
    "PLAUSIBLE_NEEDS_EXPERT": "待法学专家核实的解释/衔接空白",
}
UNKNOWN = "未记录"


def describe_run(
    all_units: list[dict[str, Any]],
    units: list[dict[str, Any]],
    ds_res: dict[str, dict[str, Any]],
    st_res: dict[str, dict[str, Any]],
    ds_model: str | None,
    step_model: str | None,
    step_temp: float | None,
) -> dict[str, Any]:
    """Describe discovery coverage independently of the candidates each track emitted."""
    selected_ids = {unit["unit_id"] for unit in units}
    track_counts: dict[str, Counter[str]] = {"deepseek": Counter(), "step5": Counter()}
    counts: Counter[str] = Counter()
    statutes: dict[str, dict[str, Any]] = {}

    for unit in all_units:
        uid = unit["unit_id"]
        short = unit["short_title"]
        law = statutes.setdefault(short, {
            "short_title": short,
            "department": unit.get("department"),
            "available_units": 0,
            "selected_units": 0,
            "completed_units": 0,
        })
        law["available_units"] += 1
        if uid not in selected_ids:
            continue
        law["selected_units"] += 1
        article_count = sum(article_sort_key(key) != (0, 0) for key in unit.get("article_keys", []))
        counts["selected_articles"] += article_count
        statuses = {}
        for track, results in (("deepseek", ds_res), ("step5", st_res)):
            record = results.get(uid)
            if record is None:
                status = "missing"
            else:
                status = "failed" if record.get("error") else "completed"
            track_counts[track][status] += 1
            statuses[track] = status

        successful_tracks = tuple(statuses.values()).count("completed")
        if successful_tracks == 2:
            law["completed_units"] += 1
            counts["completed"] += 1
            counts["completed_articles"] += article_count
        elif successful_tracks == 1:
            counts["partial"] += 1
        elif "missing" in statuses.values():
            counts["missing"] += 1
        else:
            counts["failed"] += 1
        if successful_tracks != 2:
            law.setdefault("incomplete_units", {})[uid] = statuses
        counts["with_errors"] += "failed" in statuses.values()

    selected_laws = [law for law in statutes.values() if law["selected_units"]]
    selected_whole = sum(law["selected_units"] == law["available_units"] for law in selected_laws)
    completed_whole = sum(law["completed_units"] == law["available_units"] for law in selected_laws)
    scope = {
        "available_statutes": len(statutes),
        "available_units": len(all_units),
        "selected_statutes": len(selected_laws),
        "selected_whole_statutes": selected_whole,
        "selected_units": len(selected_ids),
        "selected_articles": counts["selected_articles"],
        "completed_statutes": completed_whole,
        "completed_units": counts["completed"],
        "completed_articles": counts["completed_articles"],
        "partial_units": counts["partial"],
        "failed_units": counts["failed"],
        "missing_units": counts["missing"],
        "units_with_errors": counts["with_errors"],
        "statutes": selected_laws,
        "discovery_results": {
            track: {status: tally[status] for status in ("completed", "failed", "missing")}
            for track, tally in track_counts.items()
        },
    }
    tracks = [ds_model or UNKNOWN, step_model or UNKNOWN]
    if step_temp is not None:
        tracks[1] += f" (t={step_temp})"
    else:
        tracks[1] += "（温度未记录）"
    return {
        "as_of": AS_OF_DATE,
        "pinned_mirror_commit": PINNED_COMMIT,
        "live_statutes_scanned": completed_whole,
        "coherent_units_scanned": counts["completed"],
        "tracks": tracks,
        "adversarial_skeptics": [ds_model or UNKNOWN, step_model or UNKNOWN],
        "scope": scope,
    }


def _values_label(values: list[str] | None) -> str:
    return "、".join(values) if values else UNKNOWN


def _scope_lines(summary: dict[str, Any], department: str | None = None) -> list[str]:
    def value(key: str) -> Any:
        recorded = summary.get(key)
        return UNKNOWN if recorded is None or recorded == "" else recorded

    lines = [
        f"> **核验基准日**：{value('as_of')} · **镜像版本**：{value('pinned_mirror_commit')}",
        f"> **初筛模型**：{_values_label(summary.get('tracks'))} · "
        f"**配置的反方审查模型**：{_values_label(summary.get('adversarial_skeptics'))}",
    ]
    scope = summary.get("scope") or {}
    if not scope:
        lines.extend([
            f"> **摘要记载的法源数**：{value('live_statutes_scanned')} · "
            f"**摘要记载的单元数**：{value('coherent_units_scanned')}",
            "> **范围明细**：未记录选中、双路完成与失败明细，无法判定全量覆盖。",
        ])
        return lines

    def count(key: str) -> Any:
        recorded = scope.get(key)
        return UNKNOWN if recorded is None else recorded

    lines.extend([
        f"> **待选范围**：{count('available_statutes')} 部法源，{count('available_units')} 个单元。",
        f"> **本次选中**：{count('selected_statutes')} 部法源，"
        f"其中 {count('selected_whole_statutes')} 部选中该法源全部单元。"
        f"共 {count('selected_units')} 个单元，含 {count('selected_articles')} 条有编号条文。",
        f"> **双路完成**：{count('completed_units')} 个单元，"
        f"含 {count('completed_articles')} 条有编号条文。"
        f"共有 {count('completed_statutes')} 部法源的全部单元双路完成。",
        f"> **未双路完成**：单路成功 {count('partial_units')} 个，"
        f"双路失败 {count('failed_units')} 个，"
        f"无成功结果且至少一路缺失 {count('missing_units')} 个。"
        f"共有 {count('units_with_errors')} 个单元至少一路报错。",
    ])
    stats = scope.get("discovery_results") or {}
    if stats:
        tracks = []
        for label, key in (("首路", "deepseek"), ("次路", "step5")):
            result = stats.get(key) or {}
            tracks.append(
                f"{label}完成 {result.get('completed', UNKNOWN)}、失败 {result.get('failed', UNKNOWN)}"
                f"、无结果 {result.get('missing', UNKNOWN)}"
            )
        lines.append("> **分路结果**：" + "；".join(tracks) + "。")

    law_scopes = scope.get("statutes")
    if law_scopes is None:
        lines.append("> **分法源明细**：未记录。")
        return lines

    if department:
        law_scopes = [law for law in law_scopes if law["department"] == department]
        local_selected = sum(law["selected_units"] for law in law_scopes)
        local_complete = sum(law["completed_units"] for law in law_scopes)
        lines.append(
            f"> **本分册范围**：{len(law_scopes)} 部选中法源，选中 {local_selected} 个单元，"
            f"双路完成 {local_complete} 个单元。"
        )
    incomplete = [
        f"《{law['short_title']}》选中 {law['selected_units']}/{law['available_units']} 个、"
        f"双路完成 {law['completed_units']}/{law['available_units']} 个"
        for law in law_scopes
        if law["available_units"] != law["completed_units"]
    ]
    if incomplete:
        lines.append("> **未双路完成全部单元的选中法源**：" + "；".join(incomplete) + "。")
    return lines


def _article_labels(candidate: dict[str, Any]) -> str:
    articles = sorted(candidate["articles"], key=article_sort_key)
    return "、".join(format_article(article) for article in articles)


def _render_item(index: int, candidate: dict[str, Any]) -> list[str]:
    title = candidate.get("refined_title") or candidate["headline"]
    articles = _article_labels(candidate)
    if "quote_article" in candidate:
        source = format_article(candidate["quote_article"])
        location = f"（引文对应：{source}）"
        heading_location = articles or source
    else:
        location = "（原记录未单列引文条号）"
        heading_location = articles or "相关条款"
    category = CATEGORY_ZH.get(candidate["category"], "条款边界问题")
    verdict = VERDICT_ZH[candidate["verdict"]]
    discovery = "两模型独立检出" if candidate.get("dual_model_consensus") else "单路检出"
    lines = [
        f"### {index}. 《{candidate['short_title']}》{heading_location}：{title}",
        "",
        f"- **初步判断**：{verdict} · **问题类型**：{category} · **检出方式**：{discovery}",
    ]
    if candidate.get("effective"):
        lines.append(f"- **语料所载施行日**：{candidate['effective']}")
    if articles:
        lines.append(f"- **相关条款**：{articles}")
    lines.extend([
        f"- **语料原文摘录**{location}：",
        "",
        *["> " + line for line in candidate.get("quote", "").splitlines()],
        "",
        f"- **模型提出的反例与推演**：{candidate.get('counterexample', '')}",
    ])
    if candidate.get("analysis") and candidate["analysis"] != candidate.get("counterexample"):
        lines.append(f"- **模型的条文分析**：{candidate['analysis']}")
    if candidate.get("skeptic_reason"):
        model = candidate.get("critic_model") or UNKNOWN
        lines.append(f"- **反方模型复核意见（{model}）**：{candidate['skeptic_reason']}")
    lines.extend([
        "- **法学复核勾选**：`[ ] 确属立法技术瑕疵` · "
        "`[ ] 已有司法解释/配套规范回应（请注依据）` · "
        "`[ ] 属立法有意留白` · `[ ] 属误报（请简述理由）`",
        "",
    ])
    return lines


def _write_jsonl(path: Path, rows: list[dict[str, Any]]) -> None:
    with path.open("w", encoding="utf-8", newline="\n") as stream:
        for row in rows:
            stream.write(json.dumps(row, ensure_ascii=False) + "\n")


def export_reports(
    enriched: list[dict[str, Any]],
    merge_stats: dict[str, int],
    total_units: int | None,
    out_dir: Path,
    *,
    run: dict[str, Any] | None = None,
    render_only: bool = False,
) -> dict[str, Any]:
    """Export sweep results, or reconstruct Markdown from an existing run summary."""
    out_dir.mkdir(parents=True, exist_ok=True)
    verdict_counts = Counter(e.get("verdict", "UNKNOWN") for e in enriched)
    skeptic_errors = sum(e.get("verdict") == "SKEPTIC_ERROR" or bool(e.get("skeptic_error")) for e in enriched)
    survived = [e for e in enriched if e.get("verdict") in VERDICT_ZH and not e.get("skeptic_error")]
    high = sum(e["verdict"] == "CONFIRMED_HIGH" for e in survived)
    summary = {
        "stage2_merge_stats": merge_stats,
        "stage3_verdict_counts": dict(verdict_counts),
        "skeptic_error_count": skeptic_errors,
        "survived_for_expert_review": len(survived),
        "confirmed_high_priority": high,
        "survived_by_department": dict(Counter(e["department"] for e in survived)),
        "survived_by_category": dict(Counter(e["category"] for e in survived)),
    }
    if run is not None:
        summary.update(run)
    elif not render_only:
        summary["coherent_units_scanned"] = total_units

    if not render_only:
        (out_dir / "summary.json").write_text(
            json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n"
        )
        _write_jsonl(out_dir / "all_screened.jsonl", enriched)
        _write_jsonl(out_dir / "survived_candidates.jsonl", survived)

    survived.sort(key=lambda e: (
        e["verdict"] != "CONFIRMED_HIGH",
        not e.get("dual_model_consensus", False),
        -float(e.get("confidence", 0.5)),
        e["department"],
        e["short_title"],
        article_sort_key(e.get("quote_article", e.get("primary_article"))),
    ))
    stats = summary.get("stage2_merge_stats") or {}

    overview = [
        "# 全国性法律语义体检与法学复核清单总览",
        "",
        *_scope_lines(summary),
        "",
        "阶段二核对语料引文及相关条号。具体反例、条文分析与反方意见均由模型提出。"
        "留存线索仍待法学复核与必要的形式化证明。",
        "",
        "## 一、筛选统计",
        "",
        "| 筛选阶段 | 线索数 | 说明 |",
        "|---|---:|---|",
        f"| 两路模型初筛 | {stats.get('raw_emitted', UNKNOWN)} | 从本次扫描结果汇总 |",
        f"| 原文核对及去重合并 | {stats.get('unique_verified_candidates', UNKNOWN)} | "
        f"两模型独立共识 {stats.get('dual_model_consensus_count', UNKNOWN)} 项 |",
        f"| 反方模型判为误报或有意留白 | "
        f"{verdict_counts['DISPROVED_FALSE_POSITIVE'] + verdict_counts['CONSTRUCTIVE_LEAVE']} | "
        f"误报 {verdict_counts['DISPROVED_FALSE_POSITIVE']} 项，有意留白 {verdict_counts['CONSTRUCTIVE_LEAVE']} 项 |",
        f"| 反方复核记录 | {len(enriched)} | "
        f"实际记录的模型：{_values_label(sorted({e['critic_model'] for e in enriched if e.get('critic_model')}))} |",
        f"| 反方复核异常 | {skeptic_errors} | 复核异常的记录退出专家复核队列 |",
        f"| 留存进入法学专家复核 | {len(survived)} | 高优先级疑似立法技术瑕疵 {high} 项，"
        f"待核实解释或衔接空白 {len(survived) - high} 项 |",
        "",
        "## 二、按法律部门分册",
        "",
        "| 法律部门 | 分册 | 待复核数 | 高优先级疑似瑕疵 | 其中两模型独立共识 |",
        "|---|---|---:|---:|---:|",
    ]

    for department, (slug, issue) in DEPARTMENTS.items():
        items = [e for e in survived if e["department"] == department]
        high_items = [e for e in items if e["verdict"] == "CONFIRMED_HIGH"]
        gap_items = [e for e in items if e["verdict"] == "PLAUSIBLE_NEEDS_EXPERT"]
        high_dual = sum(bool(e.get("dual_model_consensus")) for e in high_items)
        overview.append(f"| {department} | [{slug}.md]({slug}.md) | {len(items)} | {len(high_items)} | {high_dual} |")
        lines = [
            f"# 【{department}】全国性法律语义体检待复核清单（共 {len(items)} 项）",
            "",
            *_scope_lines(summary, department),
            "",
            f"高优先级疑似立法技术瑕疵 {len(high_items)} 项，待核实解释或衔接空白 {len(gap_items)} 项。",
            "[返回总览](README.md)",
            "",
            "引文经语料核对。反例、推演及反方意见为模型生成的待复核线索。",
            "",
        ]
        scope = summary.get("scope") or {}
        if scope.get("available_units") and scope["available_units"] == scope.get("completed_units"):
            lines.extend([
                f"[原全量报告的部门复核讨论 #{issue}](https://github.com/lean-cn-law/lean-cn-law/issues/{issue})",
                "",
            ])
        if high_items:
            lines.extend([
                "## 快速索引",
                "",
                "| 序号 | 法律与相关条款 | 问题摘要 | 类型 | 检出方式 |",
                "|---:|---|---|---|---|",
            ])
            for idx, item in enumerate(high_items, 1):
                title = (item.get("refined_title") or item["headline"]).replace("|", "｜")
                articles = _article_labels(item) or format_article(item.get("primary_article"))
                category = CATEGORY_ZH.get(item["category"], "条款边界问题")
                detection = "两模型共识" if item.get("dual_model_consensus") else "单路检出"
                lines.append(f"| {idx} | 《{item['short_title']}》{articles} | {title} | {category} | {detection} |")
            lines.extend(["", "## 一、高优先级疑似立法技术瑕疵", ""])
            for idx, item in enumerate(high_items, 1):
                lines.extend(_render_item(idx, item))
        if gap_items:
            lines.extend(["## 二、待核实解释与衔接空白", ""])
            for idx, item in enumerate(gap_items, len(high_items) + 1):
                lines.extend(_render_item(idx, item))
        (out_dir / f"{slug}.md").write_text("\n".join(lines), encoding="utf-8", newline="\n")

    overview.extend(["", "## 三、优先复核线索（最多 30 项）", ""])
    for idx, item in enumerate(survived[:30], 1):
        overview.extend(_render_item(idx, item))
    (out_dir / "README.md").write_text("\n".join(overview), encoding="utf-8", newline="\n")
    return summary
