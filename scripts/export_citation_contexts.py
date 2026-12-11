#!/usr/bin/env python3
"""Export deterministic 《...》 citation contexts from the current corpus.

The report is a lexical citation index: it records where a title in angle
brackets appears, together with the surrounding text. It does not decide
whether a citation is valid, current, or legally effective.

Only ``corpora`` from the manifest are scanned. Historical editions are
deliberately excluded so that repealed text cannot leak into the index.

Every corpus file is fail-closed: a missing manifest field, a missing file,
a SHA-256 mismatch, or a parser error aborts the export.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
from typing import Any, Dict, List, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent
if str(ROOT / "scripts") not in sys.path:
    sys.path.insert(0, str(ROOT / "scripts"))

from parsers import (  # noqa: E402
    APPENDIX_STOP_RE,
    Article,
    article_parts,
    parse_china_law_dir,
    parse_single_markdown,
    parse_unnumbered_reply,
)

CITATION_RE = re.compile(r"《([^》]{1,80})》")
CONTEXT_CHARS = 40
TOP_CITED_TITLES = 50
SCHEMA_VERSION = "1"
REQUIRED_FIELDS = ("id", "local_file", "title_zh", "sha256")
DEFAULT_MANIFEST = ROOT / "corpus" / "manifest.json"
DEFAULT_REPORT = ROOT / "reports" / "citation_contexts.json"


class ExportError(RuntimeError):
    """A fail-closed export error."""


def load_manifest(manifest_path: pathlib.Path) -> Dict[str, Any]:
    try:
        data = json.loads(manifest_path.read_text(encoding="utf-8"))
    except FileNotFoundError as exc:
        raise ExportError(f"Missing manifest: {manifest_path}") from exc
    except json.JSONDecodeError as exc:
        raise ExportError(f"Invalid manifest JSON: {manifest_path}: {exc}") from exc
    if not isinstance(data, dict):
        raise ExportError(f"Manifest root must be a JSON object: {manifest_path}")
    corpora = data.get("corpora")
    if not isinstance(corpora, list) or not corpora:
        raise ExportError("Manifest must contain a non-empty 'corpora' list")
    seen = set()
    for entry in corpora:
        if not isinstance(entry, dict):
            raise ExportError("Each corpus entry must be a JSON object")
        for field in REQUIRED_FIELDS:
            if not entry.get(field):
                raise ExportError(f"Corpus entry missing required field {field!r}: {entry!r}")
        if entry["id"] in seen:
            raise ExportError(f"Duplicate corpus id: {entry['id']}")
        seen.add(entry["id"])
    return data


def verify_corpus_file(root: pathlib.Path, entry: Dict[str, Any]) -> pathlib.Path:
    path = root / entry["local_file"]
    if not path.exists():
        raise ExportError(f"Missing corpus file for {entry['id']}: {entry['local_file']}")
    if path.is_file():
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        expected = entry["sha256"]
        if actual != expected:
            raise ExportError(
                f"sha256 mismatch for {entry['id']} ({entry['local_file']}): "
                f"expected {expected}, got {actual}"
            )
    elif entry.get("format") != "per_article_dir":
        raise ExportError(
            f"Corpus path is not a file for {entry['id']}: {entry['local_file']}"
        )
    return path


def parse_corpus(entry: Dict[str, Any], path: pathlib.Path, root: pathlib.Path) -> List[Article]:
    fmt = entry.get("format", "single_md")
    try:
        if fmt == "per_article_dir":
            return parse_china_law_dir(entry["id"], path, rel_root=root)
        if fmt == "unnumbered_reply":
            return parse_unnumbered_reply(entry["id"], path, entry["local_file"])
        if fmt == "single_md":
            return parse_single_markdown(entry["id"], path, entry["local_file"])
        raise ExportError(f"Unknown corpus format for {entry['id']}: {fmt!r}")
    except ExportError:
        raise
    except Exception as exc:
        raise ExportError(
            f"Failed to parse {entry['id']} ({entry['local_file']}): {exc}"
        ) from exc


def _scan_start(lines: List[str]) -> int:
    """0-based index of the first line after the metadata marker."""
    for index, line in enumerate(lines):
        if "<!-- INFO END -->" in line:
            return index + 1
    return 0


def _scan_end(lines: List[str], start: int) -> int:
    """0-based exclusive end, stopping where the statutory parser stops."""
    for index in range(start, len(lines)):
        if APPENDIX_STOP_RE.match(lines[index].strip()):
            return index
    return len(lines)


def _attribution(
    file_articles: List[Article], lines: List[str], scan_end: int
) -> Dict[int, Tuple[Article, int]]:
    """Map 1-based line numbers to the article and paragraph that own them."""
    owners: Dict[int, Tuple[Article, int]] = {}
    for index, article in enumerate(file_articles):
        article_end = (
            file_articles[index + 1].line_no
            if index + 1 < len(file_articles)
            else scan_end + 1
        )
        for p_index, para in enumerate(article.paragraphs):
            para_end = (
                article.paragraphs[p_index + 1].line_no
                if p_index + 1 < len(article.paragraphs)
                else article_end
            )
            for line_no in range(para.line_no, para_end):
                if 1 <= line_no <= len(lines):
                    owners[line_no] = (article, para.para_no)
    return owners


def scan_corpus(entry: Dict[str, Any], articles: List[Article], root: pathlib.Path) -> List[Tuple[tuple, Dict[str, Any]]]:
    by_file: Dict[str, List[Article]] = {}
    for article in articles:
        by_file.setdefault(article.source_file, []).append(article)
    if not by_file and (root / entry["local_file"]).is_file():
        # A valid file may contain no article markers; still index its body.
        by_file[entry["local_file"]] = []

    rows: List[Tuple[tuple, Dict[str, Any]]] = []
    for source_file in sorted(by_file):
        source_path = root / source_file
        if not source_path.is_file():
            raise ExportError(
                f"Missing parsed source file for {entry['id']}: {source_file}"
            )
        lines = source_path.read_text(encoding="utf-8").splitlines()
        file_articles = sorted(
            by_file[source_file], key=lambda article: article_parts(article.article_no)
        )
        scan_start = _scan_start(lines)
        scan_end = _scan_end(lines, scan_start)
        owners = _attribution(file_articles, lines, scan_end)
        for line_no in range(scan_start + 1, scan_end + 1):
            line = lines[line_no - 1]
            article, para_no = owners.get(line_no, (None, None))
            for match in CITATION_RE.finditer(line):
                cited_title = match.group(1)
                record = {
                    "citing_law_id": entry["id"],
                    "citing_title_zh": entry["title_zh"],
                    "article": (
                        str(article.article_no)
                        if article is not None and article.article_no != 0
                        else None
                    ),
                    "paragraph": para_no,
                    "line_no": line_no,
                    "cited_title": cited_title,
                    "context_before": line[
                        max(0, match.start() - CONTEXT_CHARS):match.start()
                    ],
                    "context_after": line[
                        match.end():match.end() + CONTEXT_CHARS
                    ],
                    "source_file": entry["local_file"],
                }
                if article is None:
                    base, suffix = -1, -1
                else:
                    base, suffix = article_parts(article.article_no)
                key = (
                    entry["id"],
                    base,
                    suffix,
                    -1 if para_no is None else para_no,
                    line_no,
                    match.start(),
                    cited_title,
                )
                rows.append((key, record))
    return rows


def build_report(manifest_path: pathlib.Path = DEFAULT_MANIFEST) -> Dict[str, Any]:
    manifest_path = pathlib.Path(manifest_path)
    root = manifest_path.resolve().parent.parent
    manifest = load_manifest(manifest_path)
    corpora = sorted(manifest["corpora"], key=lambda entry: entry["id"])

    rows: List[Tuple[tuple, Dict[str, Any]]] = []
    for entry in corpora:
        path = verify_corpus_file(root, entry)
        articles = parse_corpus(entry, path, root)
        rows.extend(scan_corpus(entry, articles, root))
    rows.sort(key=lambda row: row[0])
    citations = [record for _, record in rows]

    law_titles = {entry["id"]: entry["title_zh"] for entry in corpora}
    law_counts: Dict[str, int] = {}
    title_counts: Dict[str, int] = {}
    for record in citations:
        law_counts[record["citing_law_id"]] = law_counts.get(record["citing_law_id"], 0) + 1
        title_counts[record["cited_title"]] = title_counts.get(record["cited_title"], 0) + 1

    by_citing_law = [
        {"law_id": law_id, "title_zh": law_titles[law_id], "citations": count}
        for law_id, count in sorted(law_counts.items(), key=lambda item: (-item[1], item[0]))
    ]
    ranked_titles = sorted(title_counts.items(), key=lambda item: (-item[1], item[0]))
    by_cited_title = [
        {"cited_title": title, "citations": count}
        for title, count in ranked_titles[:TOP_CITED_TITLES]
    ]

    return {
        "schema_version": SCHEMA_VERSION,
        "generator": "scripts/export_citation_contexts.py",
        "scope": "corpus/manifest.json#corpora (current editions only)",
        "disclaimer": (
            "Lexical citation index only; no judgment of citation validity, "
            "currency, or legal effect."
        ),
        "totals": {
            "corpora_scanned": len(corpora),
            "citations": len(citations),
            "distinct_cited_titles": len(title_counts),
            "citing_laws_with_citations": len(law_counts),
        },
        "by_citing_law": by_citing_law,
        "by_cited_title": by_cited_title,
        "citations": citations,
    }


def render_report(report: Dict[str, Any]) -> str:
    return json.dumps(report, ensure_ascii=False, indent=2) + "\n"


def write_report(path: pathlib.Path, text: str, check: bool) -> bool:
    path = pathlib.Path(path)
    encoded = text.encode("utf-8")
    if check:
        if not path.exists():
            print(f"Citation context report missing: {path}", file=sys.stderr)
            return False
        if path.read_bytes() != encoded:
            print(f"Citation context report out of date: {path}", file=sys.stderr)
            return False
        print(f"Citation context report is up to date: {path}")
        return True
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(encoded)
    print(f"Wrote citation context report: {path}")
    return True


def main(argv: List[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Export deterministic 《...》 citation contexts from the current corpus "
            "(not a legal assessment)."
        )
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Regenerate and compare byte-for-byte with the committed report.",
    )
    parser.add_argument(
        "--manifest",
        type=pathlib.Path,
        default=DEFAULT_MANIFEST,
        help="Corpus manifest to scan (default: corpus/manifest.json).",
    )
    parser.add_argument(
        "--report",
        type=pathlib.Path,
        default=DEFAULT_REPORT,
        help="Report output path (default: reports/citation_contexts.json).",
    )
    args = parser.parse_args(argv)

    try:
        report = build_report(args.manifest)
    except ExportError as exc:
        print(f"citation-context-export: {exc}", file=sys.stderr)
        return 1
    return 0 if write_report(args.report, render_report(report), args.check) else 1


if __name__ == "__main__":
    raise SystemExit(main())
