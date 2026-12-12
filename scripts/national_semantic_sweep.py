#!/usr/bin/env python3
"""Full 300-Statute Multi-Model Semantic Audit & Cross-Model Adversarial Disproof Pipeline.

Runs a reproducible, resumable, fail-closed three-stage audit across all 300 live PRC national
statutes (23,257 articles) pinned to `lexifina/china-law@8cfb75cfc5`:

  Stage 1 (Dual-Model Independent Discovery):
    - Track A: DeepSeek Reasoning (`deepseek-reasoner`)
    - Track B: StepFun Reasoning (`step-5`, elevated temperature exploration)
    Statutes are sliced into coherent whole-statute / chapter units
    so models inspect cross-article interactions (voting denominators, threshold gaps,
    penalty inversions, logical contradictions, procedural deadlocks) rather than isolated sentences.

  Stage 2 (Deterministic Fail-Closed Anti-Hallucination Gate — Zero LLM):
    - Every candidate's cited statute and article numbers MUST exist in the pinned 300-law index.
    - Every candidate's verbatim Chinese `quote` MUST match the official article text after
      whitespace-only normalization (hallucinated or misquoted items are dropped deterministically).
    - Cross-model overlaps are merged and tagged `dual_model_consensus = true`.

  Stage 3 (Cross-Model Adversarial Blind Skepticism — "Devil's Advocate"):
    - Each verified candidate is sent for blind review without the discovery track names
      (`deepseek-reasoner` critiques `step-5` & dual-model hits; `step-5` critiques `deepseek` hits),
      given the full verbatim text of the cited articles + neighboring context, explicitly tasked
      with disproving out-of-context misreadings or intentional policy choices.

API credentials are read from a local private JSON file
outside Git (`--keys-file`), NEVER stored in the repository.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import hashlib
import json
import math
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

from national_batch_audit import StatuteRecord, load_national_310  # noqa: E402
from parsers import article_label, article_parts  # noqa: E402
from sweep_evidence import (  # noqa: E402
    build_context, format_article, normalize_zh, parse_number, statute_text, verify_and_merge_candidates,
)
from sweep_reports import CATEGORY_ZH, describe_run, export_reports  # noqa: E402

DEFAULT_REPORT_DIR = ROOT / "reports" / "national_300_semantic_audit"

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

条号请保留完整位置，例如第四十七条之一写作 "47_1"，无条号决定用空列表。
输出必须是严格合法的 JSON 对象，格式如下：
{
  "findings": [
    {
      "articles": [47, "47_1"],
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


def _unique_fields(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate JSON field")
    return result


def _json_bytes(value: Any) -> bytes:
    return json.dumps(value, ensure_ascii=False, allow_nan=False).encode("utf-8")


def _read_record(text: str) -> dict[str, Any]:
    obj = json.loads(text, object_pairs_hook=_unique_fields)
    if not isinstance(obj, dict):
        raise ValueError("expected a JSON object")
    # Reject NaN, overflowing floats and unpaired escapes even in optional fields.
    _json_bytes(obj)
    return obj


def extract_json_object(raw: str) -> dict[str, Any]:
    """Accept a single object, optionally fenced. Never salvage broken JSON fragments."""
    match = re.fullmatch(r"[^{}`\[\]]*```(?:json)?\s*(.*?)\s*```[^{}`\[\]]*", raw, re.DOTALL)
    try:
        return _read_record(match[1] if match else raw)
    except (ValueError, RecursionError):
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
        if not s.articles or set(s.articles) == {0}:
            # Unnumbered decisions have no "article 0".
            _, body = statute_text(s)
            if body:
                units.append({
                    "unit_id": f"{s.serial:03d}_{s.short_title}_full",
                    "serial": s.serial,
                    "department": s.department,
                    "title": s.title,
                    "short_title": s.short_title,
                    "effective": s.mirror_effective or s.catalog_effective,
                    "article_keys": [],
                    "is_decision": True,
                    "text": f"《{s.title}》（施行日：{s.mirror_effective or s.catalog_effective}）\n\n{body}",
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
                lines.append(f"【{lbl}】" + art.full_text)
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


REVIEW_TAXONOMY = {
    "CONFIRMED_HIGH": "legislativeDefect",
    "PLAUSIBLE_NEEDS_EXPERT": "interpretiveGap",
    "CONSTRUCTIVE_LEAVE": "constructiveLeave",
    "DISPROVED_FALSE_POSITIVE": "falsePositive",
}


def validate_findings(obj: dict[str, Any]) -> list[dict[str, Any]]:
    findings = obj.get("findings")
    if not isinstance(findings, list) or len(findings) > 5:
        raise ValueError("expected findings array with at most five entries")
    for index, item in enumerate(findings):
        if not isinstance(item, dict):
            raise ValueError(f"findings[{index}]: expected object")
        for field in ("quote", "title", "category", "severity", "counterexample", "analysis", "taxonomy_guess"):
            value = item.get(field)
            if not isinstance(value, str) or not value.strip():
                raise ValueError(f"findings[{index}].{field}: expected nonempty string")
        if item["severity"] not in ("low", "medium", "high") or item["category"] not in CATEGORY_ZH:
            raise ValueError(f"findings[{index}]: invalid severity or category")
        if item["taxonomy_guess"] not in ("legislativeDefect", "interpretiveGap", "constructiveLeave"):
            raise ValueError(f"findings[{index}].taxonomy_guess: invalid category")
        if not 15 <= len(normalize_zh(item["quote"])) <= 120:
            raise ValueError(f"findings[{index}].quote: expected 15 to 120 characters")
        articles = item.get("articles")
        if not isinstance(articles, list) or any(parse_number(a) is None for a in articles):
            raise ValueError(f"findings[{index}].articles: expected list of article numbers")
    return findings


def validate_review(obj: dict[str, Any]) -> dict[str, Any]:
    verdict = obj.get("verdict")
    if not isinstance(verdict, str) or verdict not in REVIEW_TAXONOMY:
        raise ValueError("missing or invalid verdict")
    confidence = obj.get("confidence")
    if type(confidence) not in (int, float) or not 0 <= confidence <= 1:
        raise ValueError("expected numeric confidence in [0, 1]")
    taxonomy = obj.get("taxonomy")
    if taxonomy != REVIEW_TAXONOMY[verdict]:
        raise ValueError("missing taxonomy or taxonomy inconsistent with verdict")
    reason, title = obj.get("skeptic_reason"), obj.get("refined_title", "")
    if not isinstance(reason, str) or not reason.strip() or not isinstance(title, str):
        raise ValueError("expected a reason and a string refined_title")
    return dict(verdict=verdict, taxonomy=taxonomy, confidence=confidence,
                skeptic_reason=reason.strip(), refined_title=title.strip())


def request_key(*inputs: Any) -> str:
    data = json.dumps(inputs, ensure_ascii=False, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def load_checkpoint(path: Path, field: str) -> dict[tuple[str, str], dict[str, Any]]:
    done = {}
    if not path.exists():
        return done
    with path.open("rb") as fh:
        for line in fh:
            try:
                row = _read_record(line.decode("utf-8"))
            except (ValueError, RecursionError):
                continue
            key = row.get(field), row.get("request_key")
            if all(isinstance(part, str) and part for part in key):
                done[key] = row
    return done


def append_checkpoint(path: Path, row: dict[str, Any]) -> None:
    data = _json_bytes(row)
    with path.open("a+b") as fh:
        # A previous process may have stopped mid-character or before the final LF.
        if fh.tell():
            fh.seek(-1, 2)
            if fh.read(1) != b"\n":
                fh.write(b"\n")
        fh.write(data + b"\n")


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
    checkpoint = load_checkpoint(checkpoint_path, "unit_id")
    model = api_cfg["model"]
    config = (track_name, api_cfg["base_url"], model, temperature, max_tokens, SCAN_SYSTEM_PROMPT)
    done = {}
    todo = []
    for unit in units:
        uid = unit["unit_id"]
        key = request_key(config, unit)
        prior = checkpoint.get((uid, key))
        if prior and prior.get("track") == track_name and prior.get("model") == model:
            error = prior.get("error")
            # Do not keep resending an unchanged unit blocked by a provider.
            if isinstance(error, str) and "HTTP 400" in error and "blocked" in error.lower():
                done[uid] = prior
                continue
            if error is None:
                try:
                    validate_findings(prior)
                except ValueError:
                    pass
                else:
                    done[uid] = prior
                    continue
        todo.append((unit, key))
    log(f"[{track_name}] Total units={len(units)}, cached={len(done)}, remaining={len(todo)}")

    def process_unit(u: dict[str, Any], key: str) -> dict[str, Any]:
        start = time.monotonic()
        rec = {k: u[k] for k in ("unit_id", "title", "short_title", "department")}
        rec.update(track=track_name, model=model, request_key=key)
        try:
            content, usage = call_chat_api(
                base_url=api_cfg["base_url"], api_key=api_cfg["api_key"], model=model,
                system_prompt=SCAN_SYSTEM_PROMPT, user_prompt=u["text"], temperature=temperature,
                max_tokens=max_tokens, timeout=300,
            )
            _json_bytes(usage)
            rec.update(findings=validate_findings(extract_json_object(content)), usage=usage, error=None)
        except Exception as exc:
            rec.update(findings=[], usage={}, error=(str(exc) or type(exc).__name__)[:300])
        rec["elapsed_s"] = round(time.monotonic() - start, 2)
        return rec

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(process_unit, *job) for job in todo]
        for i, future in enumerate(concurrent.futures.as_completed(futures), 1):
            rec = future.result()
            append_checkpoint(checkpoint_path, rec)
            done[rec["unit_id"]] = rec
            if i % 25 == 0 or i == len(todo) or rec["error"]:
                log(f"[{track_name}] {i}/{len(todo)} {rec['unit_id']} {rec['error'] or 'OK'}")
    return {u["unit_id"]: done[u["unit_id"]] for u in units}


def review_prompt(c: dict[str, Any], by_short: dict[str, StatuteRecord]) -> str:
    evidence = [
        {key: item[key] for key in ("headline", "quote", "counterexample", "analysis")}
        for item in c.get("evidence") or [c]
    ]
    return (
        f"法律：《{c['title']}》（施行日：{c['effective']}）\n"
        f"引文位置：{format_article(c['primary_article'])}\n"
        f"涉及条号：{'、'.join(map(format_article, c['articles']))}\n"
        f"指控类别：{c['category']}\n"
        f"核查材料：{json.dumps(evidence, ensure_ascii=False)}\n\n"
        f"=== 官方现行条文与邻近上下文 ===\n{build_context(c, by_short)}"
    )


def run_adversarial_skeptic(
    *,
    candidates: list[dict[str, Any]],
    by_short: dict[str, StatuteRecord],
    keys_cfg: dict[str, dict[str, str]],
    checkpoint_path: Path,
    workers: int = 16,
) -> list[dict[str, Any]]:
    checkpoint_path.parent.mkdir(parents=True, exist_ok=True)
    checkpoint = load_checkpoint(checkpoint_path, "id")
    done = {}
    todo = []
    deepseek = {**keys_cfg["deepseek"], "model": "deepseek-reasoner"}
    for c in candidates:
        cfg = keys_cfg["step"] if c["sources"] == ["deepseek"] else deepseek
        message = review_prompt(c, by_short)
        routes = [cfg] if cfg["model"] == "deepseek-reasoner" else [cfg, deepseek]
        key = request_key(c, message, SKEPTIC_SYSTEM_PROMPT, [
            (r["base_url"], r["model"], 0.2 if r["model"] != "deepseek-reasoner" else None, 32768)
            for r in routes
        ])
        prior = checkpoint.get((c["id"], key))
        if prior and not prior.get("skeptic_error") and prior.get("critic_model"):
            try:
                review = validate_review(prior)
            except ValueError:
                pass
            else:
                done[c["id"]] = dict(review, critic_model=prior["critic_model"], skeptic_error=None)
                continue
        todo.append((c["id"], key, message, routes))
    log(f"[skeptic] Total candidates={len(candidates)}, cached={len(done)}, remaining={len(todo)}")

    def critique(cid: str, key: str, message: str, routes: list[dict[str, str]]) -> dict[str, Any]:
        out = {"id": cid, "request_key": key}
        try:
            for index, cfg in enumerate(routes):
                model = cfg["model"]
                out["critic_model"] = model + ("(fallback)" if index else "")
                try:
                    content, _ = call_chat_api(
                        base_url=cfg["base_url"], api_key=cfg["api_key"], model=model,
                        system_prompt=SKEPTIC_SYSTEM_PROMPT, user_prompt=message,
                        temperature=None if model == "deepseek-reasoner" else 0.2,
                        max_tokens=32768, timeout=240, json_mode=model != "deepseek-reasoner",
                    )
                    break
                except RuntimeError as exc:
                    if index + 1 == len(routes) or not any(
                        reason in str(exc) for reason in ("HTTP 400", "truncated_or_empty")
                    ):
                        raise
            out.update(validate_review(extract_json_object(content)), skeptic_error=None)
        except Exception as exc:
            out.update(verdict="SKEPTIC_ERROR", taxonomy="unscreened", confidence=0.0,
                       skeptic_reason="", refined_title="", skeptic_error=(str(exc) or type(exc).__name__)[:250])
        return out

    with concurrent.futures.ThreadPoolExecutor(max_workers=workers) as pool:
        futures = [pool.submit(critique, *job) for job in todo]
        for i, future in enumerate(concurrent.futures.as_completed(futures), 1):
            row = future.result()
            append_checkpoint(checkpoint_path, row)
            row.pop("request_key")
            done[row.pop("id")] = row
            if i % 25 == 0 or i == len(todo):
                log(f"[skeptic] {i}/{len(todo)} candidates reviewed")
    return [{**c, **done[c["id"]]} for c in candidates]


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--render-only", action="store_true", help="Re-render Markdown dossiers from existing out-dir JSONL/summary without API calls")
    parser.add_argument("--mirror", type=Path, help="Path to pinned lexifina/china-law checkout")
    parser.add_argument("--keys-file", type=Path, help="Private local JSON file with deepseek/step API configs (outside Git)")
    parser.add_argument("--checkpoint-dir", type=Path, help="Local scratch directory for resumable JSONL checkpoints")
    parser.add_argument("--out-dir", type=Path, default=DEFAULT_REPORT_DIR)
    parser.add_argument("--limit-units", type=int, default=0, help="Optional cap for smoke testing (0 = all 300 live statutes)")
    parser.add_argument("--deepseek-workers", type=int, default=20)
    parser.add_argument("--step-workers", type=int, default=12)
    parser.add_argument("--skeptic-workers", type=int, default=16)
    parser.add_argument("--step-temp", type=float, default=0.7)
    args = parser.parse_args()

    if args.limit_units < 0 or not math.isfinite(args.step_temp):
        parser.error("expected a nonnegative --limit-units and a finite --step-temp")
    if args.limit_units and args.render_only:
        parser.error("--limit-units cannot be combined with --render-only")
    if args.limit_units:
        # Even a failed/small run must never overwrite a previous full dossier.
        target = args.out_dir.resolve()
        if target == DEFAULT_REPORT_DIR.resolve() or DEFAULT_REPORT_DIR.resolve() in target.parents:
            parser.error("--limit-units requires a separate --out-dir outside the published reports")
        if target.exists() and any(target.iterdir()):
            parser.error("use an empty --out-dir for a limited run; --checkpoint-dir may be reused")

    if args.render_only:
        if args.out_dir.resolve() == DEFAULT_REPORT_DIR.resolve():
            parser.error("copy summary.json and all_screened.jsonl to a separate --out-dir before rendering")
        summary_old = json.loads((args.out_dir / "summary.json").read_text(encoding="utf-8"))
        enriched = [
            json.loads(line)
            for line in (args.out_dir / "all_screened.jsonl").read_text(encoding="utf-8").splitlines()
            if line.strip()
        ]
        summary = export_reports(
            enriched,
            summary_old.get("stage2_merge_stats", {}),
            summary_old.get("coherent_units_scanned"),
            args.out_dir, run=summary_old, render_only=True,
        )
        log(f"Re-rendered Markdown dossiers offline: {summary['survived_for_expert_review']} survived ({summary['confirmed_high_priority']} high-priority).")
        return 0

    if not args.mirror or not args.keys_file or not args.checkpoint_dir:
        parser.error("--mirror, --keys-file, and --checkpoint-dir are required unless --render-only is set")

    keys_cfg = json.loads(args.keys_file.read_text(encoding="utf-8"))
    statutes, _ = load_national_310(args.mirror)
    live = [s for s in statutes if not s.repealed_in_mirror]
    all_units, by_short = build_units(live)
    units = all_units[:args.limit_units] if args.limit_units else all_units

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

    run = describe_run(all_units, units, ds_res, st_res, ds_r1_cfg["model"], keys_cfg["step"]["model"], args.step_temp)
    summary = export_reports(enriched, merge_stats, len(units), args.out_dir, run=run)
    log(f"DONE! {summary['coherent_units_scanned']}/{len(units)} units completed on both tracks; "
        f"{summary['survived_for_expert_review']} items for review, {summary['skeptic_error_count']} review errors.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
