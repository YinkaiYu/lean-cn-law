#!/usr/bin/env python3
"""Concurrent LLM Batch Norm-IR Extractor wired directly into norm_batch.py Fail-Closed gates.

Reads pinned PRC statutes, dispatches concurrent extraction requests to any OpenAI-compatible
LLM endpoint configured via environment variables (zero hardcoded secrets), validates every
returned `cnlaw.norm.v1` JSONL line through `scripts/norm_batch.py` (exact path, verbatim
substring quote, and dated validity check), and emits accepted/rejected reports + Lean 4 proofs.

Environment variables (when running live LLM batch extraction):
  NORM_LLM_API_KEY   : API key for your provider (OpenAI / DeepSeek / Gemini OpenAI-compat / vLLM)
  NORM_LLM_BASE_URL  : Base URL (default: https://api.openai.com/v1)
  NORM_LLM_MODEL     : Model identifier (default: gpt-4.1-mini)

Can also run in `--validate-only <jsonl>` mode with zero network/API keys to verify offline or
agent-extracted `cnlaw.norm.v1` batches and emit Lean 4 coverage proofs.
"""

from __future__ import annotations

import argparse
from collections import Counter
import concurrent.futures
import json
from http.client import HTTPException
import os
import sys
import urllib.request
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from norm_batch import KINDS, SCHEMA, compile_lines, render_lean, unique_object  # noqa: E402
from norm_sources import CorpusIndex, Rejection  # noqa: E402
from parsers import article_parts  # noqa: E402

PROMPT_VERSION = "cnlaw-norm-extract-v1.1"
SYSTEM_PROMPT = f"""You are a strict PRC statutory norm extractor for Lean 4 formalization.
Given one official PRC statutory article (with its exact corpus id, sha256, article number,
paragraph numbers, and verbatim Chinese text), extract every distinct normative rule as a JSON
array of objects matching schema `{SCHEMA}`.

STRICT ANTI-HALLUCINATION RULES:
1. Keep all structural keys in ASCII English, and keep `who`, `what`, `when`, `amt`, `scope`,
   `cond`, `exc`, `external_facts`, and `quote` in original verbatim Chinese (NEVER translate
   Chinese statutory terms into invented English).
2. `quote` MUST be an EXACT contiguous verbatim substring copied character-for-character from
   the paragraph text provided. Do not alter punctuation or whitespace.
3. `kind` MUST be one of: {", ".join(sorted(KINDS))}.
4. `source` MUST be `{{"corpus": ..., "sha256": ..., "article": int, "path": [para_no]}}` (add
   `"suffix": int` only for inserted articles like 第X条之一).
5. `refs` MUST be `[]` unless citing a verified target position present in the provided catalog.
6. Return ONLY a valid JSON object: `{{"rules": [ ... ]}}`."""


def call_openai_compat(base_url: str, api_key: str, model: str, user_prompt: str) -> list[Any]:
    payload = json.dumps({
        "model": model,
        "temperature": 0.0,
        "response_format": {"type": "json_object"},
        "messages": [
            {"role": "system", "content": SYSTEM_PROMPT},
            {"role": "user", "content": user_prompt},
        ],
    }).encode("utf-8")
    req = urllib.request.Request(
        base_url.rstrip("/") + "/chat/completions",
        data=payload,
        headers={
            "Authorization": f"Bearer {api_key}",
            "Content-Type": "application/json",
        },
        method="POST",
    )
    with urllib.request.urlopen(req, timeout=90) as resp:
        body = json.loads(resp.read().decode("utf-8"), object_pairs_hook=unique_object)
    choices = body.get("choices") if isinstance(body, dict) else None
    if not isinstance(choices, list) or not choices or not isinstance(choices[0], dict):
        raise Rejection("invalid_response", "choices")
    choice = choices[0]
    if choice.get("finish_reason", "stop") != "stop":
        raise Rejection("incomplete_response", "finish_reason")
    message = choice.get("message")
    if not isinstance(message, dict) or not isinstance(message.get("content"), str):
        raise Rejection("invalid_response", "message.content")
    content = message["content"]
    parsed = json.loads(content, object_pairs_hook=unique_object)
    if not isinstance(parsed, dict) or not isinstance(parsed.get("rules"), list):
        raise Rejection("expected_list", "rules")
    return parsed["rules"]


def write_results(result: dict, index: CorpusIndex,
                  emit_lean_path: Path | None, report_path: Path | None) -> int:
    if report_path:
        report_path.parent.mkdir(parents=True, exist_ok=True)
        report_path.write_text(json.dumps(result, ensure_ascii=False, indent=2) + "\n", encoding="utf-8", newline="\n")
    if emit_lean_path:
        emit_lean_path.parent.mkdir(parents=True, exist_ok=True)
        emit_lean_path.write_text(render_lean(result, index), encoding="utf-8", newline="\n")
    counts = result["counts"]
    total = counts["accepted"] + counts["rejected"]
    rate = (counts["accepted"] / total * 100.0) if total else 0.0
    print(f"Fail-Closed Norm Compiler: {counts['accepted']}/{total} accepted ({rate:.1f}%), {counts['rejected']} rejected: {counts['by_reason']}")
    return 0 if counts["accepted"] > 0 and counts["rejected"] == 0 else 1


def run_validate_only(jsonl_path: Path, emit_lean_path: Path | None, report_path: Path | None) -> int:
    index = CorpusIndex()
    with jsonl_path.open(encoding="utf-8") as lines:
        return write_results(compile_lines(lines, index), index, emit_lean_path, report_path)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--validate-only", type=Path, help="Validate an existing cnlaw.norm.v1 JSONL file without API calls")
    parser.add_argument("--corpora", nargs="+", help="Corpus IDs from corpus/manifest.json to extract via LLM API")
    parser.add_argument("--as-of", default="2026-12-12", help="ISO effective date for validity checking")
    parser.add_argument("--workers", type=int, default=8, help="Concurrent API workers")
    parser.add_argument("--out-jsonl", type=Path, help="Output JSONL path")
    parser.add_argument("--out-report", type=Path, help="Output compiler report JSON path")
    parser.add_argument("--emit-lean", type=Path, help="Output Lean 4 coverage proof path")
    args = parser.parse_args()

    if args.validate_only:
        return run_validate_only(args.validate_only, args.emit_lean, args.out_report)

    api_key = os.environ.get("NORM_LLM_API_KEY", "").strip()
    if not api_key:
        print("Error: set NORM_LLM_API_KEY (and optionally NORM_LLM_BASE_URL, NORM_LLM_MODEL) for live API extraction, or use --validate-only.", file=sys.stderr)
        return 2
    base_url = os.environ.get("NORM_LLM_BASE_URL", "https://api.openai.com/v1")
    model = os.environ.get("NORM_LLM_MODEL", "gpt-4.1-mini")

    index = CorpusIndex()
    targets = args.corpora or []
    jobs = []
    for cid in targets:
        if cid not in index.parsed:
            raise ValueError(f"Unknown corpus id: {cid}")
        sha = index.meta[cid]["sha256"]
        for art_no, art in sorted(index.parsed[cid].items(), key=lambda kv: article_parts(kv[0])):
            article, suffix = article_parts(art_no)
            request = dict(corpus=cid, sha256=sha, article=article, suffix=suffix, as_of=args.as_of)
            body = "\n".join(f"[款{p.para_no}] {p.text}" + ("\n" + "\n".join(p.items) if p.items else "") for p in art.paragraphs)
            prompt = (
                f"corpus: {cid}\nsha256: {sha}\nas_of: {args.as_of}\narticle: {article}\nsuffix: {suffix}\n"
                f"model: {model}\nprompt: {PROMPT_VERSION}\n\nTEXT:\n{body}"
            )
            jobs.append((request, prompt))

    extracted_lines: list[str] = []
    requests_by_line = {}
    records = []
    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as pool:
        # Submit all jobs first. Consume in request order, regardless of completion order.
        futures = [pool.submit(call_openai_compat, base_url, api_key, model, prompt)
                   for _, prompt in jobs]
        for (request, _), future in zip(jobs, futures, strict=True):
            record = dict(request=request, lines=[])
            records.append(record)
            try:
                rules = future.result()
            except Rejection as exc:
                record.update(status="failed", error=exc.code, field=exc.field)
                continue
            except (OSError, HTTPException, ValueError, RecursionError) as exc:
                record.update(status="failed", error=type(exc).__name__)
                continue
            record["status"] = "covered" if rules else "empty"
            for rule in rules:
                if isinstance(rule, dict):
                    rule.setdefault("schema", SCHEMA)
                    rule.setdefault("model", model)
                    rule.setdefault("prompt", PROMPT_VERSION)
                    rule.setdefault("as_of", args.as_of)
                # Keep malformed entries for line-level rejection by the same compiler.
                extracted_lines.append(json.dumps(rule, ensure_ascii=False))
                number = len(extracted_lines)
                requests_by_line[number] = request
                record["lines"].append(number)

    result = compile_lines(extracted_lines, index, requests_by_line=requests_by_line)
    rejected = {entry["line"] for entry in result["rejected"]}
    for record in records:
        if rejected.intersection(record["lines"]):
            record["status"] = "failed"
        if record["status"] == "failed" and not args.out_report:
            print(json.dumps(record), file=sys.stderr)
    counts = Counter(record["status"] for record in records)
    result["jobs"] = records
    result["job_counts"] = dict(total=len(records), covered=counts["covered"],
                                empty=counts["empty"], failed=counts["failed"])
    print(f"Article jobs: {counts['covered']}/{len(records)} covered, "
          f"{counts['empty']} empty, {counts['failed']} failed")

    out_jsonl = args.out_jsonl or (ROOT / "results" / "norm_pilot" / "extracted.jsonl")
    out_jsonl.parent.mkdir(parents=True, exist_ok=True)
    out_jsonl.write_text("".join(line + "\n" for line in extracted_lines),
                         encoding="utf-8", errors="backslashreplace", newline="\n")
    status = write_results(result, index, args.emit_lean, args.out_report)
    return 1 if counts["failed"] else status


if __name__ == "__main__":
    raise SystemExit(main())
