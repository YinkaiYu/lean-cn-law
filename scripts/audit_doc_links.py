#!/usr/bin/env python3
"""Deterministically audit relative links in repository documentation.

Scans ``docs/*.md``, ``docs/en/*.md`` and the root-level ``AGENTS.md``,
``README.md``, ``README_EN.md``, ``CONTRIBUTING.md`` and ``CONTRIBUTING_EN.md``.
Fenced code blocks and inline code are ignored.  External protocol targets
(``https:``, ``mailto:``, ``paseo:`` ...) are recorded but skipped.  Relative
file targets must exist; ``#anchors`` are checked against GitHub-style heading
slugs of the target Markdown file.

The tool also validates ``corpus/manifest.json`` fail-closed: every current
corpus entry needs its required fields, its file must exist, its SHA-256 must
match and it must parse with ``scripts/parsers.py``.

This is a mechanical screening/index tool.  It makes no legal
characterization; a missing link is a documentation defect, not a statement
about any statute.

Usage::

    python3 scripts/audit_doc_links.py           # write reports/doc_links.json
    python3 scripts/audit_doc_links.py --check   # verify the committed report
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
import sys
import unicodedata
from typing import Dict, List, Optional, Sequence, Set, Tuple
from urllib.parse import unquote

ROOT = pathlib.Path(__file__).resolve().parent.parent
REPORT_PATH = pathlib.Path("reports") / "doc_links.json"
MANIFEST_PATH = pathlib.Path("corpus") / "manifest.json"

ROOT_DOC_FILES = (
    "AGENTS.md",
    "README.md",
    "README_EN.md",
    "CONTRIBUTING.md",
    "CONTRIBUTING_EN.md",
)

# M3.2 audit pages are independent contributions that may land in any order.
# Excluding them by file name keeps this report stable across those branches.
EXCLUDED_DOC_NAMES = frozenset(
    {
        "defs-engine.md",
        "outdated-reference-scan.md",
        "citation-context-export.md",
        "corpus-language-audit.md",
        "doc-link-audit.md",
        "manifest-source-audit.md",
        "open-texture-export.md",
        "legal-date-audit.md",
        "statute-title-audit.md",
        "section-heading-index.md",
    }
)

REQUIRED_CORPUS_FIELDS = ("id", "local_file", "sha256")

SCHEME_RE = re.compile(r"^[A-Za-z][A-Za-z0-9+.\-]*:")
LINE_ANCHOR_RE = re.compile(r"^L\d+(?:-L\d+)?$")
FENCE_RE = re.compile(r"^[ \t]{0,3}(`{3,}|~{3,})(.*)$")
HEADING_RE = re.compile(r"^[ \t]{0,3}(#{1,6})[ \t]+(.*?)[ \t]*#*[ \t]*$")
LINK_RE = re.compile(r"(?<!!)\[([^\[\]]*)\]\(([^()\n]*)\)")


class AuditError(RuntimeError):
    """Raised when an input cannot be validated or read (fail-closed)."""


# ---------------------------------------------------------------------------
# Markdown helpers
# ---------------------------------------------------------------------------


def strip_inline_code(line: str) -> str:
    """Blank out inline code spans while preserving offsets and line length."""
    out = list(line)
    i = 0
    n = len(line)
    while i < n:
        if line[i] != "`":
            i += 1
            continue
        start = i
        while i < n and line[i] == "`":
            i += 1
        run = i - start
        marker = "`" * run
        found = -1
        k = i
        while True:
            k = line.find(marker, k)
            if k == -1:
                break
            end = k + run
            if (k == 0 or line[k - 1] != "`") and (end >= n or line[end] != "`"):
                found = k
                break
            k = end
        if found == -1:
            continue
        for pos in range(start, found + run):
            out[pos] = " "
        i = found + run
    return "".join(out)


def strip_code(text: str) -> str:
    """Remove fenced code blocks and inline code, preserving line numbers."""
    result: List[str] = []
    fence_char: Optional[str] = None
    fence_len = 0
    for line in text.split("\n"):
        match = FENCE_RE.match(line)
        if fence_char is not None:
            if (
                match
                and match.group(1)[0] == fence_char
                and len(match.group(1)) >= fence_len
                and not match.group(2).strip()
            ):
                fence_char = None
                fence_len = 0
            result.append("")
            continue
        if match:
            fence_char = match.group(1)[0]
            fence_len = len(match.group(1))
            result.append("")
            continue
        result.append(strip_inline_code(line))
    return "\n".join(result)


def github_slug(text: str) -> str:
    """Return the GitHub-style heading slug for one heading's text."""
    text = re.sub(r"!\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", text)
    text = text.replace("`", "")
    text = re.sub(r"<[^>]+>", "", text)
    text = text.strip().lower()
    kept = []
    for char in text:
        if char in "-_ ":
            kept.append(char)
        elif char.isspace():
            kept.append(" ")
        elif unicodedata.category(char)[0] in ("L", "N", "M"):
            kept.append(char)
    return "".join(kept).replace(" ", "-")


def heading_slugs(markdown: str) -> Set[str]:
    """Collect GitHub-style slugs for all ATX headings, de-duplicated like GitHub."""
    slugs: Set[str] = set()
    seen: Dict[str, int] = {}
    for line in strip_code(markdown).split("\n"):
        match = HEADING_RE.match(line)
        if not match:
            continue
        base = github_slug(match.group(2))
        if not base:
            continue
        count = seen.get(base, 0)
        seen[base] = count + 1
        slugs.add(base if count == 0 else "{}-{}".format(base, count))
    return slugs


def normalize_target(raw: str) -> str:
    """Extract the link destination, dropping an optional Markdown title."""
    raw = raw.strip()
    if raw.startswith("<") and ">" in raw:
        return raw[1 : raw.index(">")]
    if not raw:
        return ""
    return raw.split(None, 1)[0]


def extract_links(text: str) -> List[Tuple[int, str]]:
    """Return ``(line_number, target)`` pairs for links outside code."""
    stripped = strip_code(text)
    links: List[Tuple[int, str]] = []
    for match in LINK_RE.finditer(stripped):
        target = normalize_target(match.group(2))
        if not target:
            continue
        line = stripped.count("\n", 0, match.start()) + 1
        links.append((line, target))
    return links


# ---------------------------------------------------------------------------
# Corpus validation
# ---------------------------------------------------------------------------


def _sha256(path: pathlib.Path) -> str:
    try:
        return hashlib.sha256(path.read_bytes()).hexdigest()
    except OSError as exc:
        raise AuditError("cannot read corpus file {}: {}".format(path, exc))


def _parse_corpus(root: pathlib.Path, entry: Dict[str, object]) -> None:
    import parsers

    local = root / str(entry["local_file"])
    fmt = entry.get("format", "single_md")
    try:
        if fmt == "per_article_dir":
            articles = parsers.parse_china_law_dir(str(entry["id"]), local, rel_root=root)
        elif fmt == "unnumbered_reply":
            articles = parsers.parse_unnumbered_reply(
                str(entry["id"]), local, str(entry["local_file"])
            )
        elif fmt == "single_md":
            articles = parsers.parse_single_markdown(
                str(entry["id"]), local, str(entry["local_file"])
            )
        else:
            raise AuditError(
                "corpus {!r}: unknown format {!r}".format(entry.get("id"), fmt)
            )
    except AuditError:
        raise
    except Exception as exc:  # parser failures are fail-closed
        raise AuditError(
            "corpus {!r}: parse failed: {}".format(entry.get("id"), exc)
        )
    if not articles:
        raise AuditError(
            "corpus {!r}: parse failed: parser returned no articles".format(entry.get("id"))
        )


def validate_corpus(root: pathlib.Path) -> Dict[str, object]:
    """Fail-closed validation of the manifest and every current corpus file."""
    manifest_path = root / MANIFEST_PATH
    if not manifest_path.is_file():
        raise AuditError("missing manifest: {}".format(MANIFEST_PATH))
    try:
        manifest = json.loads(manifest_path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise AuditError("cannot read {}: {}".format(MANIFEST_PATH, exc))
    if not isinstance(manifest, dict):
        raise AuditError("{} must contain a JSON object".format(MANIFEST_PATH))
    corpora = manifest.get("corpora")
    if not isinstance(corpora, list) or not corpora:
        raise AuditError("{} must contain a non-empty 'corpora' list".format(MANIFEST_PATH))

    seen_ids: Set[str] = set()
    for index, entry in enumerate(corpora):
        if not isinstance(entry, dict):
            raise AuditError("corpora[{}] must be an object".format(index))
        for field in REQUIRED_CORPUS_FIELDS:
            if not entry.get(field):
                raise AuditError(
                    "corpora[{}] missing required field {!r}".format(index, field)
                )
        corpus_id = str(entry["id"])
        if corpus_id in seen_ids:
            raise AuditError("duplicate corpus id {!r}".format(corpus_id))
        seen_ids.add(corpus_id)
        local = root / str(entry["local_file"])
        if not local.is_file():
            raise AuditError(
                "corpus {!r}: missing file {}".format(corpus_id, entry["local_file"])
            )
        actual = _sha256(local)
        if actual != entry["sha256"]:
            raise AuditError(
                "corpus {!r}: sha256 mismatch (expected {}, got {})".format(
                    corpus_id, entry["sha256"], actual
                )
            )
        _parse_corpus(root, entry)

    return {
        "manifest": MANIFEST_PATH.as_posix(),
        "current_corpora": len(corpora),
        "sha256_verified": len(corpora),
        "parsed": len(corpora),
    }


# ---------------------------------------------------------------------------
# Link audit
# ---------------------------------------------------------------------------


def default_doc_files(root: pathlib.Path) -> List[pathlib.Path]:
    files = [
        path
        for path in sorted((root / "docs").glob("*.md"))
        if path.name not in EXCLUDED_DOC_NAMES
    ]
    files += [
        path
        for path in sorted((root / "docs" / "en").glob("*.md"))
        if path.name not in EXCLUDED_DOC_NAMES
    ]
    files += [root / name for name in ROOT_DOC_FILES]
    return files


def _read_text(path: pathlib.Path) -> str:
    try:
        return path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise AuditError("cannot read {}: {}".format(path, exc))


def audit_links(root: pathlib.Path, files: Sequence[pathlib.Path]) -> Dict[str, object]:
    """Audit the given Markdown files and return the deterministic report body."""
    broken_file: List[Dict[str, object]] = []
    broken_anchor: List[Dict[str, object]] = []
    skipped_external: List[Dict[str, object]] = []
    slug_cache: Dict[pathlib.Path, Set[str]] = {}
    internal = 0

    for path in files:
        rel_source = path.relative_to(root).as_posix()
        text = _read_text(path)
        for line, target in extract_links(text):
            scheme_match = SCHEME_RE.match(target)
            if scheme_match:
                skipped_external.append(
                    {
                        "source": rel_source,
                        "line": line,
                        "scheme": scheme_match.group(0)[:-1].lower(),
                        "target": target,
                    }
                )
                continue
            if target.startswith("//"):
                skipped_external.append(
                    {
                        "source": rel_source,
                        "line": line,
                        "scheme": "//",
                        "target": target,
                    }
                )
                continue

            internal += 1
            path_part, _, anchor = target.partition("#")
            anchor = unquote(anchor)
            if not path_part:
                resolved = path
            else:
                decoded = unquote(path_part)
                if decoded.startswith("/"):
                    resolved = (root / decoded.lstrip("/")).resolve()
                else:
                    resolved = (path.parent / decoded).resolve()

            if not resolved.exists():
                broken_file.append(
                    {
                        "source": rel_source,
                        "line": line,
                        "target": target,
                        "resolved": resolved.relative_to(root.resolve()).as_posix()
                        if _is_within(root, resolved)
                        else resolved.as_posix(),
                    }
                )
                continue
            if not anchor or not resolved.is_file():
                continue
            # GitHub line anchors (#L12, #L12-L34) point into any text file.
            if LINE_ANCHOR_RE.match(anchor):
                continue
            if resolved.suffix.lower() != ".md":
                continue
            if resolved not in slug_cache:
                slug_cache[resolved] = heading_slugs(_read_text(resolved))
            if anchor not in slug_cache[resolved]:
                broken_anchor.append(
                    {
                        "source": rel_source,
                        "line": line,
                        "target": target,
                        "anchor": anchor,
                    }
                )

    def sort_key(entry: Dict[str, object]) -> Tuple[str, int, str]:
        return (str(entry["source"]), int(entry["line"]), str(entry["target"]))

    broken_file.sort(key=sort_key)
    broken_anchor.sort(key=sort_key)
    skipped_external.sort(key=sort_key)

    return {
        "summary": {
            "files_scanned": len(files),
            "internal_links": internal,
            "external_links_skipped": len(skipped_external),
            "broken_file": len(broken_file),
            "broken_anchor": len(broken_anchor),
        },
        "broken_file": broken_file,
        "broken_anchor": broken_anchor,
        "skipped_external": skipped_external,
    }


def _is_within(root: pathlib.Path, path: pathlib.Path) -> bool:
    try:
        path.relative_to(root.resolve())
        return True
    except ValueError:
        return False


def build_report(root: pathlib.Path = ROOT) -> Dict[str, object]:
    files = default_doc_files(root)
    if not files:
        raise AuditError("no documentation files found under {}".format(root))
    corpus = validate_corpus(root)
    body = audit_links(root, files)
    report: Dict[str, object] = {
        "schema_version": 1,
        "tool": "scripts/audit_doc_links.py",
        "scope": {"files": [path.relative_to(root).as_posix() for path in files]},
        "corpus": corpus,
    }
    report.update(body)
    return report


def render_report(report: Dict[str, object]) -> bytes:
    return (json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------


def main(argv: Optional[Sequence[str]] = None, root: pathlib.Path = ROOT) -> int:
    parser = argparse.ArgumentParser(
        description="Audit relative links in documentation deterministically."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Regenerate the report and fail if it differs from the committed file.",
    )
    args = parser.parse_args(argv)

    try:
        report = build_report(root)
    except AuditError as exc:
        print("audit_doc_links: {}".format(exc), file=sys.stderr)
        return 2

    rendered = render_report(report)
    report_path = root / REPORT_PATH

    if args.check:
        try:
            committed = report_path.read_bytes()
        except OSError as exc:
            print(
                "audit_doc_links: cannot read {}: {}".format(REPORT_PATH, exc),
                file=sys.stderr,
            )
            return 2
        if committed != rendered:
            print(
                "audit_doc_links: {} is stale; run python3 scripts/audit_doc_links.py".format(
                    REPORT_PATH
                ),
                file=sys.stderr,
            )
            return 1
        print("audit_doc_links: {} is up to date.".format(REPORT_PATH))
        return 0

    report_path.parent.mkdir(parents=True, exist_ok=True)
    report_path.write_bytes(rendered)
    summary = report["summary"]
    print(
        "audit_doc_links: {} files, {} internal links, {} broken files, "
        "{} broken anchors, {} external links skipped -> {}".format(
            summary["files_scanned"],
            summary["internal_links"],
            summary["broken_file"],
            summary["broken_anchor"],
            summary["external_links_skipped"],
            REPORT_PATH,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
