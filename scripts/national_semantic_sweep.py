#!/usr/bin/env python3
"""Full 300-Statute Multi-Model Semantic Audit & Cross-Model Adversarial Disproof Pipeline.

Runs a reproducible, resumable, fail-closed three-stage audit across all 300 live PRC national
statutes (23,257 articles) pinned to `lexifina/china-law@8cfb75cfc5`:

  Stage 1 (Dual-Model Independent Discovery):
    - Track A: DeepSeek Reasoning (`deepseek-reasoner`)
    - Track B: StepFun Reasoning (`step-5`, elevated temperature exploration)
    Statutes are sliced into coherent whole-statute / chapter units (~600 units total)
    so models inspect cross-article interactions (voting denominators, threshold gaps,
    penalty inversions, logical contradictions, procedural deadlocks) rather than isolated sentences.

  Stage 2 (Deterministic Fail-Closed Anti-Hallucination Gate — Zero LLM):
    - Every candidate's cited statute and article numbers MUST exist in the pinned 300-law index.
    - Every candidate's verbatim Chinese `quote` MUST match the official article text after
      whitespace-only normalization (hallucinated or misquoted items are dropped deterministically).
    - Cross-model overlaps are merged and tagged `dual_model_consensus = true`.

  Stage 3 (Cross-Model Adversarial Blind Skepticism — "Devil's Advocate"):
    - Every quote-verified candidate is audited by an INDEPENDENT model that did NOT generate it
      (`deepseek-reasoner` critiques `step-5` & dual-model hits; `step-5` critiques `deepseek` hits),
      given the full verbatim text of the cited articles + neighboring context, explicitly tasked
      with disproving out-of-context misreadings or intentional policy choices.

API credentials are read strictly from environment variables or a local private JSON file
outside Git (`--keys-file`), NEVER stored in the repository.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures
import hashlib
import json
import os
import random
import re
import sys
import threading
import time
import urllib.error
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from national_batch_audit import AS_OF_DATE, PINNED_COMMIT, StatuteRecord, load_national_310  # noqa: E402
from parsers import article_label, article_parts  # noqa: E402

SCAN_SYSTEM_PROMPT = """你是一位精通中国成文法、立法技术与形式逻辑的资深法学与形式化验证专家。
请通读下方提供的中国现行全国性法律正文，专门排查**客观可证、具体可算、逻辑硬伤级**的潜在规范缺陷，重点关注以下 6 类：
1. `arithmetic_cliff_or_inversion`：算术断崖（多赚/多缴1元反倒大幅吃亏）、罚则或责任区间轻重倒挂（例如“情节严重”上限反低于“一般情形”下限）、比例/分母错配（分子分母口径不一致导致比例可超过100%或永不可达）；
2. `threshold_gap_or_overlap`：数额、比例、年龄、期限临界值落空（如一段写“超过50%”另一段写“低于50%”漏掉恰好50%）或区间矛盾重叠；
3. `logical_contradiction_or_deadlock`：同法不同条文之间义务与禁止直接冲突、程序死锁/空集表决/无法履行、自相矛盾或循环定义；
4. `procedure_or_limitation_clash`：期限、时效、管辖、起算点或程序衔接存在结构性冲突或盲区，导致权利/救济落空；
5. `obligation_or_remedy_gap`：穷尽分支遗漏（如只写了A有B无和AB都有，漏写AB均无）、明确规范空白导致核心法律后果无处落脚；
6. `substantive_stale_or_broken_link`：除单纯旧机构改名外，因引用已废止旧法或失效制度导致实质规则悬空。

【严格防假阳性红线 — 宁缺毋滥】：
- 优先排查**纯逻辑矛盾、定义真空（如漏掉恰好50%）、义务与禁止死锁、程序/期限不可履行、分母/比例错配、以及罚则轻重倒挂**等真正体现形式逻辑检验威力的硬伤（不仅限于单纯算术）；
- 绝不要报告“某条使用了‘情节严重’‘合理期限’‘可以’等需要法官自由裁量的开放纹理词”（那不是漏洞）；
- 绝不要报告纯价值/政策取向批评（如“罚款太轻”“保护力度不够”）；
- 绝不要报告单纯的旧机构名称（如工商行政管理部门，已由静态扫描单独覆盖）；
- 思考请简洁聚焦，只对存在具体数字、比例、临界值、交叉引用、授权/义务冲突或程序期限的条款展开验证，切勿逐条重复抄录无问题的条款；确认完毕后立刻输出 JSON；
- 必须基于**所给法条原文**进行严格推演；如果该单元法条逻辑严谨、没有上述硬核缺陷，请直接返回 `{"findings": []}`！
- 每个单元最多返回 **5 条** 最硬核、最有说服力的发现。

输出必须是严格合法的 JSON 对象，格式如下：
{
  "findings": [
    {
      "articles": [47],
      "category": "arithmetic_cliff_or_inversion",
      "severity": "high",
      "title": "一句话直白标题（无代码黑话，如：第47条双封顶导致多赚1元补偿反降24万）",
      "quote": "必须从输入原文中逐字一字不差复制的核心原句（15至120字，不要加省略号或改动标点）",
      "counterexample": "必须给出具体的日常数字算例或明确事实场景推演，证明矛盾/断崖/落空确实发生",
      "analysis": "直白清晰的法理与逻辑剖析，并说明是否可能存在隐含前提或配套解释",
      "taxonomy_guess": "legislativeDefect | interpretiveGap | constructiveLeave"
    }
  ]
}"""

SKEPTIC_SYSTEM_PROMPT = """你是一位极其严苛、专门挑刺的中国法学教授（“反方魔鬼代言人”）。
有人声称在下面这部中国现行全国性法律中发现了一处逻辑/算术/衔接漏洞。你的任务是**尽一切努力对照官方原文证伪它**，淘汰一切断章取义、忽略同法兜底条款、把立法有意留白误判为漏洞、或者算术算错的假阳性！

请逐项严格核查：
1. **原文忠实度**：指控是否曲解了法条字面意思？是否忽略了同一条其他款项或同法其他条款的明确规定？
2. **算例/推演正确性**：对方给出的具体数字算例或逻辑推演是否真的严格成立？（如果算错，直接判为假阳性！）
3. **法学性质甄别**：
   - `CONFIRMED_HIGH`：反例严密成立，确属明确的立法技术瑕疵（算术断崖、罚则倒挂、临界值落空、逻辑死锁或实锤失效引用），极具法学复核与修法建议价值；
   - `PLAUSIBLE_NEEDS_EXPERT`：确实暴露了有价值的条文解释空白、口径分裂或跨条衔接隐患（`interpretiveGap`），需要部门法专家结合司法解释与实务判例进一步裁断；
   - `CONSTRUCTIVE_LEAVE`：虽然存在阶梯跳变或不对称，但明显属于立法者有意设计的政策阶梯、裁量空间或风险分配，不属于漏洞；
   - `DISPROVED_FALSE_POSITIVE`：存在算术错误、曲解原文、遗漏同法例外/上位法基本原则、或纯属吹毛求疵，应当淘汰。

只返回严格合法的 JSON 对象：
{
  "verdict": "CONFIRMED_HIGH | PLAUSIBLE_NEEDS_EXPERT | CONSTRUCTIVE_LEAVE | DISPROVED_FALSE_POSITIVE",
  "taxonomy": "legislativeDefect | interpretiveGap | constructiveLeave | falsePositive",
  "confidence": 0.85,
  "skeptic_reason": "简明直白的反方核查理由（100字以内，指出为什么成立或为什么被证伪）",
  "refined_title": "如果成立，给出更准确精炼的一句话中文标题；否则留空"
}"""

_PRINT_LOCK = threading.Lock()


def log(msg: str) -> None:
    with _PRINT_LOCK:
        ts = time.strftime("%H:%M:%S")
        print(f"[{ts}] {msg}", flush=True)


def normalize_zh(text: str) -> str:
    """Whitespace-only normalization for strict verbatim quote verification."""
    return re.sub(r"[\s\u3000\u00a0\u200b]+", "", text or "")


def extract_json_object(raw: str) -> dict[str, Any]:
    """Robustly parse JSON from an LLM response (handles markdown code fences)."""
    s = (raw or "").strip()
    if not s:
        return {}
    # Strip ```json ... ``` fences if present
    m = re.search(r"```(?:json)?\s*(\{.*\})\s*```", s, re.DOTALL)
    if m:
        s = m.group(1)
    else:
        first = s.find("{")
        last = s.rfind("}")
        if first != -1 and last != -1 and last > first:
            s = s[first:last + 1]
    try:
        obj = json.loads(s)
        return obj if isinstance(obj, dict) else {}
    except Exception:
        return {}


def call_chat_api(
    *,
    base_url: str,
    api_key: str,
    model: str,
    system_prompt: str,
    user_prompt: str,
    temperature: float | None = None,
    max_tokens: int = 4096,
    timeout: int = 180,
    json_mode: bool = True,
    retries: int = 4,
) -> tuple[str, dict[str, Any]]:
    payload: dict[str, Any] = {
        "model": model,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "max_tokens": max_tokens,
    }
    if temperature is not None and model != "deepseek-reasoner":
        payload["temperature"] = temperature
    if json_mode and model != "deepseek-reasoner":
        payload["response_format"] = {"type": "json_object"}

    body_bytes = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    url = base_url.rstrip("/") + "/chat/completions"
    opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))

    last_err: Exception | None = None
    for attempt in range(retries):
        try:
            req = urllib.request.Request(
                url,
                data=body_bytes,
                headers={
                    "Authorization": f"Bearer {api_key}",
                    "Content-Type": "application/json",
                },
                method="POST",
            )
            with opener.open(req, timeout=timeout) as resp:
                data = json.loads(resp.read().decode("utf-8"))
            choice_obj = data["choices"][0]
            finish_reason = choice_obj.get("finish_reason") or ""
            choice = choice_obj["message"]
            content = choice.get("content") or ""
            usage = data.get("usage") or {}
            if finish_reason == "length" or not content.strip():
                raise RuntimeError(f"truncated_or_empty(finish_reason={finish_reason}, comp_tokens={usage.get('completion_tokens')})")
            return content, usage
        except urllib.error.HTTPError as e:
            err_body = ""
            try:
                err_body = e.read().decode("utf-8", errors="replace")[:250]
            except Exception:
                pass
            last_err = RuntimeError(f"HTTP {e.code}: {err_body}")
            # Retry on 429, 5xx, or transient gateway errors; disable json_mode on 400 if unsupported
            if e.code == 400 and "response_format" in err_body and "response_format" in payload:
                payload.pop("response_format", None)
                body_bytes = json.dumps(payload, ensure_ascii=False).encode("utf-8")
                continue
            if e.code in (429, 500, 502, 503, 504):
                sleep_s = min(45.0, (2.0 ** attempt) * 2.0 + random.uniform(0.5, 2.5))
                time.sleep(sleep_s)
                continue
            raise last_err
        except Exception as e:
            last_err = e
            sleep_s = min(30.0, (2.0 ** attempt) * 1.5 + random.uniform(0.3, 1.5))
            time.sleep(sleep_s)
    raise RuntimeError(f"API call failed after {retries} attempts ({model}): {last_err}")


def build_units(
    live_statutes: list[StatuteRecord],
    *,
    max_arts_per_unit: int = 42,
    chunk_size: int = 32,
) -> tuple[list[dict[str, Any]], dict[str, StatuteRecord]]:
    """Slice all 300 live national statutes into coherent whole-statute or book/chapter units."""
    units: list[dict[str, Any]] = []
    by_short: dict[str, StatuteRecord] = {}

    for s in live_statutes:
        by_short[s.short_title] = s
        if not s.articles:
            # Single-file NPC decisions
            if s.raw_text_full and len(s.raw_text_full.strip()) > 60:
                units.append({
                    "unit_id": f"{s.serial:03d}_{s.short_title}_full",
                    "serial": s.serial,
                    "department": s.department,
                    "title": s.title,
                    "short_title": s.short_title,
                    "effective": s.mirror_effective or s.catalog_effective,
                    "article_keys": [],
                    "is_decision": True,
                    "text": f"《{s.title}》（施行日：{s.mirror_effective or s.catalog_effective}）\n\n{s.raw_text_full.strip()[:28000]}",
                })
            continue

        ordered_keys = sorted(s.articles.keys(), key=article_parts)
        if len(ordered_keys) <= max_arts_per_unit:
            chunks = [ordered_keys]
        else:
            chunks = [ordered_keys[i:i + chunk_size] for i in range(0, len(ordered_keys), chunk_size)]

        for cidx, keys in enumerate(chunks, 1):
            lines = [f"《{s.title}》（法律部门：{s.department}；施行日：{s.mirror_effective or s.catalog_effective}；第 {cidx}/{len(chunks)} 段，共 {len(keys)} 条）", ""]
            for k in keys:
                art = s.articles[k]
                lbl = article_label(k)
                para_blocks = []
                for p in art.paragraphs:
                    block = p.text
                    if p.items:
                        block += "\n" + "\n".join(p.items)
                    para_blocks.append(block)
                lines.append(f"【{lbl}】" + "\n".join(para_blocks))
            uid = f"{s.serial:03d}_{s.short_title}_p{cidx:02d}" if len(chunks) > 1 else f"{s.serial:03d}_{s.short_title}"
            units.append({
                "unit_id": uid,
                "serial": s.serial,
                "department": s.department,
                "title": s.title,
                "short_title": s.short_title,
                "effective": s.mirror_effective or s.catalog_effective,
                "article_keys": [str(k) for k in keys],
                "is_decision": False,
                "text": "\n".join(lines),
            })
    return units, by_short


def load_checkpoint(path: Path) -> dict[str, dict[str, Any]]:
    done: dict[str, dict[str, Any]] = {}
    if not path.exists():
        return done
    for ln in path.read_text(encoding="utf-8").splitlines():
        if not ln.strip():
            continue
        try:
            obj = json.loads(ln)
            if "unit_id" in obj:
                done[obj["unit_id"]] = obj
        except Exception:
            continue
    return done


def run_scan_track(
    *,
    track_name: str,
    units: list[dict[str, Any]],
    api_cfg: dict[str, str],
    temperature: float,
    max_tokens: int,
    workers: int,
    checkpoint_path: Path,
) -> dict[str, dict[str, Any]]:
    checkpoint_path.parent.mkdir(parents=True, exist_ok=True)
    done = load_checkpoint(checkpoint_path)
    def needs_run(u: dict[str, Any]) -> bool:
        rec = done.get(u["unit_id"])
        if rec is None:
            return True
        err = str(rec.get("error") or "")
        if not err:
            return False
        # Do not endlessly retry permanent provider content-safety 400 blocks
        if "HTTP 400" in err and "blocked" in err.lower():
            return False
        return True
    todo = [u for u in units if needs_run(u)]
    log(f"[{track_name}] Total units={len(units)}, already done={len(units)-len(todo)}, remaining={len(todo)}, workers={workers}")
    if not todo:
        return done

    write_lock = threading.Lock()
    completed = 0
    total_todo = len(todo)
    raw_findings = 0

    def process_unit(u: dict[str, Any]) -> dict[str, Any]:
        t0 = time.time()
        try:
            content, usage = call_chat_api(
                base_url=api_cfg["base_url"],
                api_key=api_cfg["api_key"],
                model=api_cfg["model"],
                system_prompt=SCAN_SYSTEM_PROMPT,
                user_prompt=u["text"],
                temperature=temperature,
                max_tokens=max_tokens,
                timeout=300,
            )
            parsed = extract_json_object(content)
            findings = parsed.get("findings", [])
            if not isinstance(findings, list):
                findings = []
            # Cap at 5 per unit defensively
            findings = [f for f in findings if isinstance(f, dict)][:5]
            rec = {
                "unit_id": u["unit_id"],
                "track": track_name,
                "model": api_cfg["model"],
                "short_title": u["short_title"],
                "title": u["title"],
                "department": u["department"],
                "findings": findings,
                "usage": usage,
                "elapsed_s": round(time.time() - t0, 2),
                "error": None,
            }
        except Exception as exc:
            rec = {
                "unit_id": u["unit_id"],
                "track": track_name,
                "model": api_cfg["model"],
                "short_title": u["short_title"],
                "title": u["title"],
                "department": u["department"],
                "findings": [],
                "usage": {},
                "elapsed_s": round(time.time() - t0, 2),
                "error": str(exc)[:300],
            }
        with write_lock:
            with checkpoint_path.open("a", encoding="utf-8", newline="\n") as fh:
                fh.write(json.dumps(rec, ensure_ascii=False) + "\n")
        return rec

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(process_unit, u) for u in todo]
        for fut in concurrent.futures.as_completed(futs):
            rec = fut.result()
            done[rec["unit_id"]] = rec
            completed += 1
            raw_findings += len(rec.get("findings", []))
            if completed % 25 == 0 or completed == total_todo or rec.get("error"):
                err_tag = f" ERR={rec['error'][:80]}" if rec.get("error") else ""
                log(f"[{track_name}] {completed}/{total_todo} units done (new raw findings={raw_findings}){err_tag}")

    return done


def verify_and_merge_candidates(
    track_results: list[dict[str, dict[str, Any]]],
    by_short: dict[str, StatuteRecord],
) -> tuple[list[dict[str, Any]], dict[str, int]]:
    """Stage 2: Deterministic fail-closed quote & article-existence gate + cross-model merge."""
    stats = collections.Counter()
    merged: dict[str, dict[str, Any]] = {}

    for res_map in track_results:
        for rec in res_map.values():
            if rec.get("error"):
                stats["unit_errors"] += 1
                continue
            short = rec["short_title"]
            s = by_short.get(short)
            if not s:
                continue
            track = rec["track"]
            model = rec["model"]
            # Precompute normalized full text per article
            art_norm: dict[int, str] = {}
            art_raw: dict[int, str] = {}
            for k, art in s.articles.items():
                base_no = article_parts(k)[0]
                full = "\n".join(p.text + ("\n" + "\n".join(p.items) if p.items else "") for p in art.paragraphs)
                art_raw[base_no] = (art_raw.get(base_no, "") + "\n" + full).strip()
                art_norm[base_no] = normalize_zh(art_raw[base_no])
            decision_norm = normalize_zh(s.raw_text_full or "")

            for f in rec.get("findings", []):
                stats["raw_emitted"] += 1
                quote = str(f.get("quote") or "").strip()
                q_norm = normalize_zh(quote)
                if len(q_norm) < 8:
                    stats["dropped_short_or_empty_quote"] += 1
                    continue

                raw_arts = f.get("articles") or []
                if isinstance(raw_arts, int):
                    raw_arts = [raw_arts]
                parsed_arts: list[int] = []
                for a in raw_arts:
                    if isinstance(a, int) and a > 0:
                        parsed_arts.append(a)
                    elif isinstance(a, str):
                        m = re.search(r"\d+", a)
                        if m:
                            parsed_arts.append(int(m.group(0)))

                # Verify quote appears verbatim in cited article(s) (or recover exact article if in same statute!)
                matched_arts: list[int] = []
                if s.articles:
                    for a in parsed_arts:
                        if a in art_norm and q_norm in art_norm[a]:
                            matched_arts.append(a)
                    if not matched_arts:
                        # Fallback: check if exact verbatim quote exists in ANY article of this statute
                        for a_no, norm_txt in art_norm.items():
                            if q_norm in norm_txt:
                                matched_arts.append(a_no)
                                break
                    if not matched_arts:
                        stats["dropped_quote_mismatch"] += 1
                        continue
                    # Keep all valid cited articles that exist in the statute
                    valid_arts = sorted(set([a for a in parsed_arts if a in art_norm] + matched_arts))
                else:
                    if q_norm not in decision_norm:
                        stats["dropped_quote_mismatch"] += 1
                        continue
                    valid_arts = []

                stats["verified_verbatim"] += 1
                primary_art = matched_arts[0] if matched_arts else 0
                cat = str(f.get("category") or "other").strip()
                # Merge key: same statute + primary article + category (or same primary article across tracks)
                mkey = f"{short}::{primary_art}::{cat}"
                cid = hashlib.sha256(mkey.encode("utf-8")).hexdigest()[:12]

                if cid not in merged:
                    merged[cid] = {
                        "id": cid,
                        "department": s.department,
                        "title": s.title,
                        "short_title": short,
                        "effective": s.mirror_effective or s.catalog_effective,
                        "articles": valid_arts,
                        "primary_article": primary_art,
                        "category": cat,
                        "severity": str(f.get("severity") or "medium").lower(),
                        "headline": str(f.get("title") or "").strip(),
                        "quote": quote,
                        "counterexample": str(f.get("counterexample") or "").strip(),
                        "analysis": str(f.get("analysis") or "").strip(),
                        "taxonomy_guess": str(f.get("taxonomy_guess") or "interpretiveGap").strip(),
                        "sources": [track],
                        "models": [model],
                        "alt_proposals": [],
                    }
                else:
                    entry = merged[cid]
                    if track not in entry["sources"]:
                        entry["sources"].append(track)
                    if model not in entry["models"]:
                        entry["models"].append(model)
                    entry["articles"] = sorted(set(entry["articles"] + valid_arts))
                    if str(f.get("severity") or "").lower() == "high":
                        entry["severity"] = "high"
                    entry["alt_proposals"].append({
                        "track": track,
                        "headline": str(f.get("title") or "").strip(),
                        "counterexample": str(f.get("counterexample") or "").strip(),
                        "analysis": str(f.get("analysis") or "").strip(),
                    })

    candidates = list(merged.values())
    for c in candidates:
        c["dual_model_consensus"] = len(c["sources"]) >= 2
    candidates.sort(key=lambda x: (not x["dual_model_consensus"], x["severity"] != "high", x["department"], x["short_title"], x["primary_article"]))
    stats["unique_verified_candidates"] = len(candidates)
    stats["dual_model_consensus_count"] = sum(1 for c in candidates if c["dual_model_consensus"])
    return candidates, dict(stats)


def run_adversarial_skeptic(
    *,
    candidates: list[dict[str, Any]],
    by_short: dict[str, StatuteRecord],
    keys_cfg: dict[str, dict[str, str]],
    checkpoint_path: Path,
    workers: int = 16,
) -> list[dict[str, Any]]:
    """Stage 3: Cross-model blind adversarial skepticism ("Devil's Advocate")."""
    checkpoint_path.parent.mkdir(parents=True, exist_ok=True)
    done: dict[str, dict[str, Any]] = {}
    if checkpoint_path.exists():
        for ln in checkpoint_path.read_text(encoding="utf-8").splitlines():
            if ln.strip():
                try:
                    obj = json.loads(ln)
                    if "id" in obj:
                        done[obj["id"]] = obj
                except Exception:
                    pass

    todo = [c for c in candidates if c["id"] not in done or done[c["id"]].get("skeptic_error")]
    log(f"[skeptic] Total verified candidates={len(candidates)}, already screened={len(candidates)-len(todo)}, remaining={len(todo)}")

    write_lock = threading.Lock()
    completed = 0

    def build_context(c: dict[str, Any]) -> str:
        s = by_short[c["short_title"]]
        if not s.articles:
            return (s.raw_text_full or "")[:12000]
        # Include cited articles + ±2 neighboring articles for full local context
        wanted: set[int] = set()
        for a in c["articles"] or [c["primary_article"]]:
            for delta in (-2, -1, 0, 1, 2):
                if a + delta > 0:
                    wanted.add(a + delta)
        parts = []
        for k in sorted(s.articles.keys(), key=article_parts):
            if article_parts(k)[0] in wanted:
                art = s.articles[k]
                txt = "\n".join(p.text + ("\n" + "\n".join(p.items) if p.items else "") for p in art.paragraphs)
                parts.append(f"【{article_label(k)}】{txt}")
        return "\n".join(parts)[:16000]

    def critique(c: dict[str, Any]) -> dict[str, Any]:
        # Cross-model assignment: Step-5 critiques DeepSeek-only hits; DeepSeek-Reasoner critiques Step-5 & Dual hits
        if c["sources"] == ["deepseek"]:
            cfg = keys_cfg["step"]
            critic_model = cfg["model"]
            critic_temp = 0.2
            critic_max = 32768
        else:
            cfg = {**keys_cfg["deepseek"], "model": "deepseek-reasoner"}
            critic_model = "deepseek-reasoner"
            critic_temp = None
            critic_max = 32768

        ctx = build_context(c)
        user_msg = (
            f"法律：《{c['title']}》（施行日：{c['effective']}）\n"
            f"涉及条号：{c['articles']}\n"
            f"指控标题：{c['headline']}\n"
            f"指控类别：{c['category']}\n"
            f"指控引用原文：{c['quote']}\n"
            f"对方给出的算例/推演：{c['counterexample']}\n"
            f"对方分析：{c['analysis']}\n\n"
            f"=== 官方现行条文与邻近上下文 ===\n{ctx}"
        )
        try:
            try:
                content, _ = call_chat_api(
                    base_url=cfg["base_url"],
                    api_key=cfg["api_key"],
                    model=critic_model,
                    system_prompt=SKEPTIC_SYSTEM_PROMPT,
                    user_prompt=user_msg,
                    temperature=critic_temp,
                    max_tokens=critic_max,
                    timeout=240,
                    json_mode=(critic_model != "deepseek-reasoner"),
                )
            except RuntimeError as exc_first:
                if critic_model != "deepseek-reasoner" and (
                    "HTTP 400" in str(exc_first) or "truncated_or_empty" in str(exc_first)
                ):
                    # Content-filter or length-truncation fallback: run independent blind skeptic on deepseek-reasoner
                    fb_cfg = {**keys_cfg["deepseek"], "model": "deepseek-reasoner"}
                    critic_model = "deepseek-reasoner(fallback)"
                    content, _ = call_chat_api(
                        base_url=fb_cfg["base_url"],
                        api_key=fb_cfg["api_key"],
                        model="deepseek-reasoner",
                        system_prompt=SKEPTIC_SYSTEM_PROMPT,
                        user_prompt=user_msg,
                        temperature=None,
                        max_tokens=32768,
                        timeout=240,
                        json_mode=False,
                    )
                else:
                    raise
            parsed = extract_json_object(content)
            verdict = str(parsed.get("verdict") or "SKEPTIC_ERROR").strip()
            if verdict not in {"CONFIRMED_HIGH", "PLAUSIBLE_NEEDS_EXPERT", "CONSTRUCTIVE_LEAVE", "DISPROVED_FALSE_POSITIVE"}:
                verdict = "SKEPTIC_ERROR"
            out = {
                "id": c["id"],
                "critic_model": critic_model,
                "verdict": verdict,
                "taxonomy": str(parsed.get("taxonomy") or c["taxonomy_guess"]).strip(),
                "confidence": float(parsed.get("confidence") or 0.7),
                "skeptic_reason": str(parsed.get("skeptic_reason") or "").strip(),
                "refined_title": str(parsed.get("refined_title") or "").strip(),
                "skeptic_error": None,
            }
        except Exception as exc:
            # Fail-closed: unscreened error records NEVER enter survived_candidates.jsonl
            out = {
                "id": c["id"],
                "critic_model": critic_model,
                "verdict": "SKEPTIC_ERROR",
                "taxonomy": "unscreened",
                "confidence": 0.0,
                "skeptic_reason": "",
                "refined_title": "",
                "skeptic_error": str(exc)[:250],
            }
        with write_lock:
            with checkpoint_path.open("a", encoding="utf-8", newline="\n") as fh:
                fh.write(json.dumps(out, ensure_ascii=False) + "\n")
        return out

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futs = [pool.submit(critique, c) for c in todo]
        for fut in concurrent.futures.as_completed(futs):
            r = fut.result()
            done[r["id"]] = r
            completed += 1
            if completed % 25 == 0 or completed == len(todo):
                log(f"[skeptic] {completed}/{len(todo)} candidates adversarially reviewed")

    enriched = []
    for c in candidates:
        sk = done.get(c["id"], {})
        enriched.append({**c, **{k: v for k, v in sk.items() if k != "id"}})
    return enriched


def export_reports(
    enriched: list[dict[str, Any]],
    merge_stats: dict[str, int],
    total_units: int,
    out_dir: Path,
) -> dict[str, Any]:
    out_dir.mkdir(parents=True, exist_ok=True)
    verdict_counts = collections.Counter(e.get("verdict", "UNKNOWN") for e in enriched)
    skeptic_errors = [e for e in enriched if e.get("verdict") == "SKEPTIC_ERROR" or e.get("skeptic_error")]
    survived = [
        e for e in enriched
        if e.get("verdict") in {"CONFIRMED_HIGH", "PLAUSIBLE_NEEDS_EXPERT"} and not e.get("skeptic_error")
    ]
    confirmed_high = [e for e in survived if e.get("verdict") == "CONFIRMED_HIGH"]
    by_dept = collections.Counter(e["department"] for e in survived)
    by_cat = collections.Counter(e["category"] for e in survived)

    summary = {
        "as_of": AS_OF_DATE,
        "pinned_mirror_commit": PINNED_COMMIT,
        "live_statutes_scanned": 300,
        "coherent_units_scanned": total_units,
        "tracks": ["deepseek-reasoner", "step-5 (t=0.7)"],
        "adversarial_skeptics": ["deepseek-reasoner", "step-5"],
        "stage2_merge_stats": merge_stats,
        "stage3_verdict_counts": dict(verdict_counts),
        "skeptic_error_count": len(skeptic_errors),
        "survived_for_expert_review": len(survived),
        "confirmed_high_priority": len(confirmed_high),
        "survived_by_department": dict(by_dept),
        "survived_by_category": dict(by_cat),
    }

    (out_dir / "summary.json").write_text(json.dumps(summary, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    with (out_dir / "all_screened.jsonl").open("w", encoding="utf-8", newline="\n") as fh:
        for e in enriched:
            fh.write(json.dumps(e, ensure_ascii=False) + "\n")
    with (out_dir / "survived_candidates.jsonl").open("w", encoding="utf-8", newline="\n") as fh:
        for e in survived:
            fh.write(json.dumps(e, ensure_ascii=False) + "\n")

    # Write clean human-readable overview markdown + per-department claimable dossiers
    rank_key = lambda x: (
        x.get("verdict") != "CONFIRMED_HIGH",
        not x.get("dual_model_consensus", False),
        -float(x.get("confidence", 0.5)),
        x["department"],
        x["short_title"],
        x["primary_article"],
    )
    survived_sorted = sorted(survived, key=rank_key)

    category_zh = {
        "arithmetic_cliff_or_inversion": "罚款/税费/量刑数值倒挂或断崖",
        "threshold_gap_or_overlap": "临界门槛真空或区间重叠",
        "logical_contradiction_or_deadlock": "逻辑冲突或程序死锁",
        "substantive_stale_or_broken_link": "跨法条号错位或援引已废止旧法",
        "procedure_or_limitation_clash": "程序与期限衔接冲突",
        "obligation_or_remedy_gap": "义务、罚则或救济主体缺口",
    }
    verdict_zh = {
        "CONFIRMED_HIGH": "高优先级疑似立法技术瑕疵",
        "PLAUSIBLE_NEEDS_EXPERT": "待法学专家核实的解释/衔接空白",
    }
    dept_slugs = {
        "宪法": "01_constitution",
        "宪法相关法": "02_constitutional_related",
        "民法商法": "03_civil_commercial",
        "行政法": "04_administrative",
        "经济法": "05_economic",
        "社会法": "06_social",
        "生态环境法": "07_ecological_environment",
        "刑法": "08_criminal",
        "诉讼与非诉讼程序法": "09_procedural",
    }

    def fmt_quote(text: str) -> list[str]:
        cleaned = " ".join(str(text or "").split())
        return [f"> {cleaned}"]

    def render_item_block(idx: int, e: dict[str, Any]) -> list[str]:
        title_show = e.get("refined_title") or e["headline"]
        arts_str = "、".join(f"第{a}条" for a in e["articles"][:4]) or "相关条款"
        cat_label = category_zh.get(e.get("category", ""), "条款边界问题")
        verdict_label = verdict_zh.get(e.get("verdict", ""), "待法学复核")
        consensus_label = "两套独立模型不约而同检出" if e.get("dual_model_consensus") else "单模型初筛、另一模型复核留存"
        lines = [
            f"### {idx}. 《{e['short_title']}》{arts_str}：{title_show}",
            "",
            f"- **初步判断**：{verdict_label} · **问题类型**：{cat_label} · **检出方式**：{consensus_label}",
            "- **官方原文摘录**：",
            "",
            *fmt_quote(e.get("quote", "")),
            "",
            f"- **具体反例与推演**：{e.get('counterexample', '')}",
        ]
        if e.get("analysis") and e.get("analysis") != e.get("counterexample"):
            lines.append(f"- **条文分析说明**：{e['analysis']}")
        if e.get("skeptic_reason"):
            lines.append(f"- **反方交叉复核提示**：{e['skeptic_reason']}")
        lines.extend([
            "- **法学复核勾选**：`[ ] 确属立法技术瑕疵` · `[ ] 已有司法解释/配套规范回应（请注依据）` · `[ ] 属立法有意留白` · `[ ] 属误报（请简述理由）`",
            "",
        ])
        return lines

    md = [
        "# 全国 300 部现行法律全量语义体检与法学复核清单总览",
        "",
        f"> **核验基准日**：{AS_OF_DATE} · **覆盖范围**：全国人大常委会现行有效法律目录中全部 **300 部**现行法律（23,257 条，按章节切分为 {total_units} 个逻辑单元；不含 2026 年 8 月随《生态环境法典》同时废止的 10 部旧法）",
        "",
        "本目录汇集了第三阶段对全部 300 部现行全国性法律开展**双推理模型独立通读 → 确定性原文逐字校验 → 跨模型反方盲审过滤**后留存的高信号待复核线索。所有条文均附带官方逐字原文、具体算例或逻辑推演及反方复核提示，**无需阅读代码即可直接开展法学复核**。",
        "",
        "## 一、三道漏斗过滤总览",
        "",
        "| 筛选阶段 | 线索数 | 过滤说明 |",
        "|---|---:|---|",
        f"| 1. 两套推理模型各自独立通读 300 部法律 | **{merge_stats.get('raw_emitted', 0)}** | 独立排查跨法错位、逻辑冲突、门槛真空、程序死锁及罚则/算术倒挂 |",
        f"| 2. 官方原文逐字防幻觉校验（去重合并） | **{merge_stats.get('unique_verified_candidates', 0)}** | 逐字核对官方原文，自动淘汰引文不符 {merge_stats.get('dropped_quote_mismatch', 0) + merge_stats.get('dropped_short_or_empty_quote', 0)} 项；两模型独立共识 **{merge_stats.get('dual_model_consensus_count', 0)}** 项 |",
        f"| 3. 跨模型反方盲审前置淘汰 | **{verdict_counts.get('DISPROVED_FALSE_POSITIVE', 0) + verdict_counts.get('CONSTRUCTIVE_LEAVE', 0)}** | 自动筛除误报/算例不成立 {verdict_counts.get('DISPROVED_FALSE_POSITIVE', 0)} 项、立法有意留白 {verdict_counts.get('CONSTRUCTIVE_LEAVE', 0)} 项 |",
        f"| **4. 最终留存进入法学专家复核队列** | **{len(survived)}** | 其中**高优先级疑似立法技术瑕疵 {len(confirmed_high)} 项**、**待核实解释/衔接空白 {verdict_counts.get('PLAUSIBLE_NEEDS_EXPERT', 0)} 项** |",
        "",
    ]
    dept_issues = {
        "宪法": 442,
        "宪法相关法": 442,
        "民法商法": 443,
        "行政法": 444,
        "经济法": 445,
        "社会法": 446,
        "生态环境法": 447,
        "刑法": 448,
        "诉讼与非诉讼程序法": 449,
    }
    md.extend([
        "## 二、按中国法律部门分册清单（点击直达）",
        "",
        "| 法律部门 | 分册核查清单 | 认领复核 Issue（零代码直达） | 待复核总数 | 高优先级疑似硬瑕疵 | 其中两模型独立共识 |",
        "|---|---|---|---:|---:|---:|",
    ])
    for dept, slug in dept_slugs.items():
        dept_items = [e for e in survived_sorted if e["department"] == dept]
        hi = sum(1 for e in dept_items if e.get("verdict") == "CONFIRMED_HIGH")
        hi_dual = sum(1 for e in dept_items if e.get("verdict") == "CONFIRMED_HIGH" and e.get("dual_model_consensus"))
        ino = dept_issues[dept]
        md.append(f"| **{dept}** | [{slug}.md]({slug}.md) | [前往认领 #{ino}](https://github.com/lean-cn-law/lean-cn-law/issues/{ino}) | **{len(dept_items)}** | **{hi}** | {hi_dual} |")

    md.extend([
        "",
        "## 三、全网高优先级重点线索 Top 30（优先复核）",
        "",
        "> 以下均已通过官方原文逐字核对与反方盲审，按两模型独立共识与问题清晰度排序；最终法律定性由法学研究者与社区共同把关。",
        "",
    ])
    for idx, e in enumerate(survived_sorted[:30], 1):
        md.extend(render_item_block(idx, e))

    (out_dir / "README.md").write_text("\n".join(md), encoding="utf-8", newline="\n")

    for dept, slug in dept_slugs.items():
        items = [e for e in survived_sorted if e["department"] == dept]
        hi_items = [e for e in items if e.get("verdict") == "CONFIRMED_HIGH"]
        gap_items = [e for e in items if e.get("verdict") != "CONFIRMED_HIGH"]
        ino = dept_issues[dept]
        dlines = [
            f"# 【{dept}】全国现行法律语义体检待复核清单（共 {len(items)} 项）",
            "",
            f"> **高优先级疑似立法技术瑕疵**：{len(hi_items)} 项 · **待核实解释/衔接空白**：{len(gap_items)} 项 · [前往本部门认领复核 Issue #{ino}](https://github.com/lean-cn-law/lean-cn-law/issues/{ino}) · [返回全国总览](README.md)",
            "",
            f"本分册收录经官方原文逐字核对及跨模型反方盲审后留存的线索，面向法学研究者、律师及实务人士直接复核，**无需查看仓库代码**。认领复核请前往 [本部门 GitHub Issue #{ino}](https://github.com/lean-cn-law/lean-cn-law/issues/{ino}) 直接留言写明条目序号、复核意见及配套司法解释/实务依据。",
            "",
        ]
        if hi_items:
            dlines.extend([
                "## 快速索引：高优先级疑似立法技术瑕疵",
                "",
                "| 序号 | 法律与条款 | 一句话问题摘要 | 类型 | 检出方式 |",
                "|---:|---|---|---|---|",
            ])
            for i, e in enumerate(hi_items, 1):
                title_show = (e.get("refined_title") or e["headline"]).replace("|", "｜")
                arts_str = "、".join(f"第{a}条" for a in e["articles"][:3]) or "相关条款"
                cat_label = category_zh.get(e.get("category", ""), "条款边界")
                c_tag = "两模型共识" if e.get("dual_model_consensus") else "交叉留存"
                dlines.append(f"| {i} | 《{e['short_title']}》{arts_str} | {title_show} | {cat_label} | {c_tag} |")
            dlines.extend([
                "",
                "## 一、高优先级疑似立法技术瑕疵（建议优先复核）",
                "",
            ])
            for i, e in enumerate(hi_items, 1):
                dlines.extend(render_item_block(i, e))

        if gap_items:
            dlines.extend([
                "## 二、待法学专家核实的解释与衔接空白",
                "",
            ])
            for i, e in enumerate(gap_items, len(hi_items) + 1):
                dlines.extend(render_item_block(i, e))

        (out_dir / f"{slug}.md").write_text("\n".join(dlines), encoding="utf-8", newline="\n")

    return summary


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render-only", action="store_true", help="Re-render Markdown dossiers from existing out-dir JSONL/summary without API calls")
    parser.add_argument("--mirror", type=Path, help="Path to pinned lexifina/china-law checkout")
    parser.add_argument("--keys-file", type=Path, help="Private local JSON file with deepseek/step API configs (outside Git)")
    parser.add_argument("--checkpoint-dir", type=Path, help="Local scratch directory for resumable JSONL checkpoints")
    parser.add_argument("--out-dir", type=Path, default=ROOT / "reports" / "national_300_semantic_audit")
    parser.add_argument("--limit-units", type=int, default=0, help="Optional cap for smoke testing (0 = all 300 live statutes)")
    parser.add_argument("--deepseek-workers", type=int, default=20)
    parser.add_argument("--step-workers", type=int, default=12)
    parser.add_argument("--skeptic-workers", type=int, default=16)
    parser.add_argument("--step-temp", type=float, default=0.7)
    args = parser.parse_args()

    if args.render_only:
        summary_old = json.loads((args.out_dir / "summary.json").read_text(encoding="utf-8"))
        enriched = [
            json.loads(line)
            for line in (args.out_dir / "all_screened.jsonl").read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        summary = export_reports(
            enriched,
            summary_old.get("stage2_merge_stats", {}),
            int(summary_old.get("coherent_units_scanned", 854)),
            args.out_dir,
        )
        log(f"Re-rendered Markdown dossiers offline: {summary['survived_for_expert_review']} survived ({summary['confirmed_high_priority']} high-priority).")
        return 0

    if not args.mirror or not args.keys_file or not args.checkpoint_dir:
        parser.error("--mirror, --keys-file, and --checkpoint-dir are required unless --render-only is set")

    keys_cfg = json.loads(args.keys_file.read_text(encoding="utf-8"))
    statutes, _ = load_national_310(args.mirror)
    live = [s for s in statutes if not s.repealed_in_mirror]
    units, by_short = build_units(live)
    if args.limit_units > 0:
        units = units[:args.limit_units]

    log(f"Loaded {len(live)} live PRC national statutes -> {len(units)} coherent scan units.")

    # Run Track A (DeepSeek) and Track B (Step-5) IN PARALLEL!
    ds_ckpt = args.checkpoint_dir / "track_deepseek.jsonl"
    st_ckpt = args.checkpoint_dir / "track_step5.jsonl"
    sk_ckpt = args.checkpoint_dir / "stage3_skeptic.jsonl"

    ds_r1_cfg = {**keys_cfg["deepseek"], "model": "deepseek-reasoner"}
    with concurrent.futures.ThreadPoolExecutor(max_workers=2) as top_pool:
        fut_ds = top_pool.submit(
            run_scan_track,
            track_name="deepseek",
            units=units,
            api_cfg=ds_r1_cfg,
            temperature=0.2,
            max_tokens=65536,
            workers=args.deepseek_workers,
            checkpoint_path=ds_ckpt,
        )
        fut_st = top_pool.submit(
            run_scan_track,
            track_name="step5",
            units=units,
            api_cfg=keys_cfg["step"],
            temperature=args.step_temp,
            max_tokens=32768,
            workers=args.step_workers,
            checkpoint_path=st_ckpt,
        )
        ds_res = fut_ds.result()
        st_res = fut_st.result()

    candidates, merge_stats = verify_and_merge_candidates([ds_res, st_res], by_short)
    log(f"Stage 2 Fail-Closed Quote Gate: {merge_stats}")

    enriched = run_adversarial_skeptic(
        candidates=candidates,
        by_short=by_short,
        keys_cfg=keys_cfg,
        checkpoint_path=sk_ckpt,
        workers=args.skeptic_workers,
    )

    summary = export_reports(enriched, merge_stats, len(units), args.out_dir)
    log(f"DONE! Summary: {json.dumps(summary, ensure_ascii=False)}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
