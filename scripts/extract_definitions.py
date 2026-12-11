#!/usr/bin/env python3
"""Deterministically extract statutory definitions from the checked-in corpus.

The extractor is intentionally conservative.  It only recognizes explicit
definition formulas of the shape ``本法所称公司，是指……`` where the marker is
one of 本法/本条例/本办法/本规定/本解释/本细则 and the verb is one of
是指/包括/为/系.  It never infers a definition from a bare colon, a quoted
phrase, or an unmarked noun phrase.  A following paragraph is kept only when it
is a legal-fiction continuation (``以……论`` / ``视为``) or explicitly refers
back to the definition (``前款`` / ``本条``).

The extractor is offline and fail-closed: the manifest and every corpus file
must exist, every corpus must carry a valid SHA-256 digest that matches the
bytes on disk, and unknown corpus formats abort the run.  The
resulting report is descriptive: shared wording or a repeated term is a review
candidate, not a legal classification.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
from typing import Any

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))

from parsers import (  # noqa: E402
    Article,
    article_label,
    article_parts,
    parse_china_law_dir,
    parse_single_markdown,
    parse_unnumbered_reply,
)

OUTPUT_REL = pathlib.Path("reports") / "legal_definitions.json"
DISCLAIMER = (
    "本报告是对成文法语料中显式法定定义句式的确定性筛查与文本索引，"
    "不构成法律定性、效力判断或漏洞认定；"
    "所列发现项（含重复、循环与同名标记）仅为待人工复核的线索，"
    "具体条款适用仍由外部法律判断。"
)
MARKERS = ("本法", "本条例", "本办法", "本规定", "本解释", "本细则")
DEFINITION_RE = re.compile(
    r"(?P<marker>" + "|".join(re.escape(m) for m in MARKERS) + r")所称"
    r"(?P<term>[^，。；：\n]{1,60}?)"
    r"(?:，|,)?\s*"
    r"(?P<verb>是指|包括|为|系)"
)
CONTINUATION_RE = re.compile(r"以[^。；]{0,30}论|视为|^\s*前款|^\s*本条")
TRAILING_PUNCT = "，,。；;：:、 \t“”‘’"
BODY_TRAILING = "；;，, \t\n"
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
KNOWN_FORMATS = {"single_md", "per_article_dir", "unnumbered_reply"}


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _read_manifest(manifest_path: pathlib.Path) -> dict[str, Any]:
    if not manifest_path.is_file():
        raise ValueError(f"缺少语料清单：{manifest_path}")
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except json.JSONDecodeError as exc:
        raise ValueError(f"语料清单不是合法 JSON：{manifest_path}（{exc}）") from exc
    if not isinstance(manifest, dict):
        raise ValueError(f"语料清单顶层必须是对象：{manifest_path}")
    corpora = manifest.get("corpora")
    if not isinstance(corpora, list) or not corpora:
        raise ValueError("语料清单 corpora 必须是非空数组")
    return manifest


def _validate_manifest(manifest: dict[str, Any], root: pathlib.Path) -> None:
    """Fail closed on ambiguous, incomplete, or escaping corpus entries."""
    seen_ids: set[str] = set()
    seen_files: set[str] = set()
    root_resolved = root.resolve()
    for index, corpus in enumerate(manifest["corpora"]):
        if not isinstance(corpus, dict):
            raise ValueError(f"corpora[{index}] 必须是对象")
        for key in ("id", "local_file", "sha256"):
            value = corpus.get(key)
            if not isinstance(value, str) or not value.strip():
                raise ValueError(f"corpora[{index}].{key} 必须是非空字符串")
        law_id = corpus["id"]
        rel = corpus["local_file"]
        if law_id in seen_ids:
            raise ValueError(f"语料清单存在重复 id：{law_id}")
        if rel in seen_files:
            raise ValueError(f"语料清单存在重复 local_file：{rel}")
        seen_ids.add(law_id)
        seen_files.add(rel)

        if not SHA256_RE.fullmatch(corpus["sha256"].lower()):
            raise ValueError(f"语料摘要格式无效：{law_id}（{corpus['sha256']}）")

        pure = pathlib.PurePosixPath(rel)
        if pure.is_absolute() or ".." in pure.parts:
            raise ValueError(f"语料路径必须位于仓库内：{law_id}（{rel}）")
        path = (root / rel).resolve()
        try:
            path.relative_to(root_resolved)
        except ValueError as exc:
            raise ValueError(f"语料路径必须位于仓库内：{law_id}（{rel}）") from exc
        if not path.is_file():
            raise ValueError(f"缺少语料文件：{path}")

        fmt = corpus.get("format", "single_md")
        if fmt not in KNOWN_FORMATS:
            raise ValueError(f"未知语料格式：{law_id}（{fmt}）")


def _parse_corpus(corpus: dict[str, Any], root: pathlib.Path) -> list[Article]:
    law_id = corpus["id"]
    rel = corpus["local_file"]
    path = root / rel
    fmt = corpus.get("format", "single_md")
    if fmt == "per_article_dir":
        return parse_china_law_dir(law_id, path, rel_root=root)
    if fmt == "unnumbered_reply":
        return parse_unnumbered_reply(law_id, path, rel)
    return parse_single_markdown(law_id, path, rel)


def _normalize_space(text: str) -> str:
    return re.sub(r"[ \t]+", " ", text).strip()


def _normalize_term(term: str) -> str:
    cleaned = _normalize_space(term).strip(TRAILING_PUNCT)
    while cleaned.startswith("的"):
        cleaned = cleaned[1:].strip(TRAILING_PUNCT)
    while cleaned.endswith("的"):
        cleaned = cleaned[:-1].strip(TRAILING_PUNCT)
    return cleaned


def _definition_bodies(paragraphs: list[Any], index: int, matches: list[re.Match[str]]) -> list[str]:
    """Return one definiens per match in the paragraph, in order.

    Each match owns the text up to the next match, so a paragraph containing
    ``本法所称甲，是指A；本法所称乙，是指B。`` yields ``A`` for 甲 and ``B`` for
    乙 instead of duplicating the paragraph tail.  Items (项) belong to the
    final clause.  Following paragraphs are appended only for legal-fiction or
    back-reference continuations; an independent normative paragraph stops the
    definition even if it contains words such as 包括.
    """
    paragraph = paragraphs[index]
    bodies: list[str] = []
    for offset, match in enumerate(matches):
        end = matches[offset + 1].start() if offset + 1 < len(matches) else len(paragraph.text)
        bodies.append(_normalize_space(paragraph.text[match.end() : end].strip().strip(BODY_TRAILING)))

    def append_to_last(text: str) -> None:
        if text:
            bodies[-1] = _normalize_space("\n".join([bodies[-1], text]))

    append_to_last("\n".join(item for item in paragraph.items if item))

    cursor = index + 1
    while cursor < len(paragraphs):
        following = paragraphs[cursor]
        if DEFINITION_RE.search(following.text):
            break
        continuation = "\n".join([following.text, *following.items]).strip()
        if not continuation:
            cursor += 1
            continue
        if not CONTINUATION_RE.search(continuation):
            break
        append_to_last(continuation)
        cursor += 1
    return bodies


def extract_definitions(manifest: dict[str, Any], root: pathlib.Path) -> list[dict[str, Any]]:
    rows: list[dict[str, Any]] = []
    for corpus_index, corpus in enumerate(manifest["corpora"]):
        path = root / corpus["local_file"]
        if not path.is_file():
            raise ValueError(f"缺少语料文件：{path}")
        digest = _sha256_bytes(path.read_bytes())
        expected = corpus.get("sha256")
        if not expected:
            raise ValueError(f"缺少语料摘要：{corpus['id']}")
        if digest != expected.lower():
            raise ValueError(f"语料摘要不匹配：{corpus['id']}（期望 {expected}，实际 {digest}）")

        articles = _parse_corpus(corpus, root)
        for article in articles:
            base, suffix = article_parts(article.article_no)
            article_text = article_label(article.article_no) if base else "批复正文（无条号）"
            for paragraph_index, paragraph in enumerate(article.paragraphs):
                matches = list(DEFINITION_RE.finditer(paragraph.text))
                if not matches:
                    continue
                bodies = _definition_bodies(article.paragraphs, paragraph_index, matches)
                for match_index, (match, body) in enumerate(zip(matches, bodies)):
                    term = _normalize_term(match.group("term"))
                    if not term:
                        raise ValueError(f"空术语：{corpus['id']} {article_text}")
                    if not body.strip(TRAILING_PUNCT):
                        raise ValueError(f"空定义：{corpus['id']} {article_text}（{term}）")
                    rows.append(
                        {
                            "law_id": corpus["id"],
                            "law_title_zh": corpus.get("title_zh", ""),
                            "norm_level": corpus.get("norm_level", ""),
                            "article_no": base,
                            "article_suffix": suffix,
                            "article": article_text,
                            "paragraph": paragraph.para_no,
                            "term": term,
                            "marker": match.group("marker"),
                            "verb": match.group("verb"),
                            "definition_zh": body,
                            "source_file": corpus["local_file"],
                            "line_no": paragraph.line_no or article.line_no,
                            "corpus_index": corpus_index,
                            "match_index": match_index,
                        }
                    )
    rows.sort(
        key=lambda row: (
            row["corpus_index"],
            row["article_no"],
            row["article_suffix"],
            row["paragraph"],
            row["line_no"],
            row["match_index"],
            row["term"],
        )
    )
    for row in rows:
        row.pop("corpus_index", None)
        row.pop("match_index", None)
    return rows


def analyze(rows: list[dict[str, Any]]) -> dict[str, Any]:
    by_marker: dict[str, int] = {}
    by_law: dict[str, int] = {}
    by_verb: dict[str, int] = {}
    for row in rows:
        by_marker[row["marker"]] = by_marker.get(row["marker"], 0) + 1
        by_law[row["law_id"]] = by_law.get(row["law_id"], 0) + 1
        by_verb[row["verb"]] = by_verb.get(row["verb"], 0) + 1

    same_law: dict[tuple[str, str], list[dict[str, Any]]] = {}
    by_term: dict[str, list[dict[str, Any]]] = {}
    for row in rows:
        same_law.setdefault((row["law_id"], row["term"]), []).append(row)
        by_term.setdefault(row["term"], []).append(row)

    repeated = [
        {
            "law_id": law_id,
            "term": term,
            "count": len(group),
            "locations": [f"{item['article']}第{item['paragraph']}款" for item in group],
        }
        for (law_id, term), group in sorted(same_law.items())
        if len(group) > 1
    ]

    shared: list[dict[str, Any]] = []
    for term, group in sorted(by_term.items()):
        laws = sorted({item["law_id"] for item in group})
        if len(laws) < 2:
            continue
        normalized = {"".join(item["definition_zh"].split()) for item in group}
        shared.append(
            {
                "term": term,
                "law_ids": laws,
                "occurrences": len(group),
                "identical_wording": len(normalized) == 1,
                "locations": [
                    f"{item['law_id']}{item['article']}第{item['paragraph']}款"
                    for item in group
                ],
            }
        )

    definitions_by_law: dict[str, dict[str, str]] = {}
    for row in rows:
        definitions_by_law.setdefault(row["law_id"], {}).setdefault(row["term"], row["definition_zh"])
    cycles: list[dict[str, Any]] = []
    for law_id, definitions in sorted(definitions_by_law.items()):
        terms = sorted(definitions)
        for left in terms:
            for right in terms:
                if left >= right:
                    continue
                if right in definitions[left] and left in definitions[right]:
                    cycles.append({"law_id": law_id, "terms": [left, right]})

    self_referential = [
        {"law_id": row["law_id"], "term": row["term"], "article": row["article"]}
        for row in rows
        if row["term"] in row["definition_zh"]
    ]

    return {
        "by_marker": dict(sorted(by_marker.items())),
        "by_verb": dict(sorted(by_verb.items())),
        "by_law": dict(sorted(by_law.items())),
        "same_law_repeated_terms": repeated,
        "cross_law_shared_terms": shared,
        "same_law_two_cycles": cycles,
        "term_repeated_in_definiens": self_referential,
    }


def build_report(manifest_path: pathlib.Path, root: pathlib.Path | None = None) -> dict[str, Any]:
    root = root or manifest_path.parent.parent
    manifest = _read_manifest(manifest_path)
    _validate_manifest(manifest, root)
    rows = extract_definitions(manifest, root)
    manifest_bytes = manifest_path.read_bytes()
    return {
        "schema_version": "0.1.0",
        "generator": "scripts/extract_definitions.py",
        "disclaimer": DISCLAIMER,
        "manifest_sha256": _sha256_bytes(manifest_bytes),
        "corpora_count": len(manifest["corpora"]),
        "totals": {"definitions": len(rows), "laws_with_definitions": len({r["law_id"] for r in rows})},
        "definitions": rows,
        "analysis": analyze(rows),
    }


def render(report: dict[str, Any]) -> str:
    return json.dumps(report, ensure_ascii=False, indent=2) + "\n"


def check_output(output: pathlib.Path, rendered: str) -> int:
    if not output.is_file():
        print(f"缺少生成文件：{output}", file=sys.stderr)
        return 1
    try:
        current = output.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        print(f"生成文件不是 UTF-8：{output}", file=sys.stderr)
        return 1
    except OSError as exc:
        print(f"无法读取生成文件：{output}（{exc}）", file=sys.stderr)
        return 1
    if current != rendered:
        print(f"生成文件已过期：{output}（请运行 python scripts/extract_definitions.py）", file=sys.stderr)
        return 1
    return 0


def write_output(output: pathlib.Path, rendered: str) -> int:
    output.parent.mkdir(parents=True, exist_ok=True)
    try:
        if output.is_file() and output.read_text(encoding="utf-8") == rendered:
            print(f"法定定义报告未变化：{output}")
            return 0
    except (OSError, UnicodeDecodeError):
        pass
    output.write_bytes(rendered.encode("utf-8"))
    print(f"已生成 {output}")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Extract statutory definitions deterministically.")
    parser.add_argument("--check", action="store_true", help="Fail if reports/legal_definitions.json is stale.")
    args = parser.parse_args()

    manifest_path = ROOT / "corpus" / "manifest.json"
    output = ROOT / OUTPUT_REL
    try:
        report = build_report(manifest_path, ROOT)
    except (OSError, ValueError) as exc:
        print(f"法定定义抽取失败：{exc}", file=sys.stderr)
        return 2
    rendered = render(report)

    if args.check:
        status = check_output(output, rendered)
        if status == 0:
            print(
                f"法定定义报告一致：{len(report['definitions'])} 条定义，"
                f"{report['totals']['laws_with_definitions']} 部法律。"
            )
        return status

    status = write_output(output, rendered)
    if status == 0:
        print(f"{len(report['definitions'])} 条定义，{report['totals']['laws_with_definitions']} 部法律。")
    return status


if __name__ == "__main__":
    raise SystemExit(main())
