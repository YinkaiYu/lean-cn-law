#!/usr/bin/env python3
"""Deterministic byte-level language and typography audit of the current corpus.

Reads every corpus listed under ``corpora`` in ``corpus/manifest.json``, verifies
it fail-closed against the manifest (fields, presence, sha256, size, UTF-8
decoding), and reports encoding / typography anomalies with law id, source file,
line, column, kind and a short context.  The historical editions are not
scanned.

This is a screening and indexing tool only: it never rewrites text and it does
not make any legal characterisation of the findings.  Every report carries a
deterministic top-level ``disclaimer`` recording this boundary.

Supports ``--check`` to verify that the committed report is byte-identical to a
fresh run without touching the disk.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import pathlib
import re
from typing import Any, Dict, Iterable, List, Optional, Tuple

ROOT = pathlib.Path(__file__).resolve().parent.parent

MANIFEST = ROOT / "corpus" / "manifest.json"
REPORT = ROOT / "reports" / "corpus_language_audit.json"

REQUIRED_FIELDS = (
    "id",
    "local_file",
    "sha256",
    "bytes",
    "lines",
    "title_zh",
    "title_en",
    "norm_level",
)

BOM = b"\xef\xbb\xbf"

ZERO_WIDTH = {
    "\u200b": "zero_width_space",
    "\u200c": "zero_width_non_joiner",
    "\u200d": "zero_width_joiner",
    "\ufeff": "zero_width_no_break_space",
}

KIND_ORDER = (
    "bom",
    "crlf",
    "tab",
    "zero_width",
    "control_char",
    "trailing_whitespace",
    "consecutive_spaces",
    "mixed_digit_width",
)

FULLWIDTH_DIGIT_RE = re.compile(r"[\uff10-\uff19]")
ASCII_DIGIT_RE = re.compile(r"[0-9]")
CONSECUTIVE_SPACES_RE = re.compile(r" {2,}")

CONTEXT_RADIUS = 20

DISCLAIMER = (
    "本报告是确定性筛查/索引，不构成法律定性、效力判断或漏洞认定；"
    "发现项仅为待人工复核线索。 This report is a deterministic screening/index; "
    "it does not constitute legal characterisation, validity assessment, or defect "
    "determination, and findings are leads for human review only."
)


class AuditError(RuntimeError):
    """Fail-closed manifest or corpus validation error."""


def _display(ch: str) -> str:
    code = ord(ch)
    if code < 0x20 or code == 0x7F:
        return "\\x%02x" % code
    if code in (0x200B, 0x200C, 0x200D, 0xFEFF):
        return "\\u%04x" % code
    return ch


def _context(line: str, lo: int, hi: int) -> str:
    """Return a window of ``line`` around ``[lo, hi)`` with the span bracketed."""
    start = max(0, lo - CONTEXT_RADIUS)
    end = min(len(line), hi + CONTEXT_RADIUS)
    prefix = "\\u2026" if start > 0 else ""
    suffix = "\\u2026" if end < len(line) else ""
    before = "".join(_display(c) for c in line[start:lo])
    span = "".join(_display(c) for c in line[lo:hi])
    after = "".join(_display(c) for c in line[hi:end])
    return prefix + before + "[" + span + "]" + after + suffix


def load_manifest(path: pathlib.Path = MANIFEST) -> Dict[str, Any]:
    if not path.exists():
        raise AuditError("Missing manifest: %s" % path)
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise AuditError("Cannot parse manifest %s: %s" % (path, exc))
    if not isinstance(data, dict):
        raise AuditError("Manifest root must be an object")
    corpora = data.get("corpora")
    if not isinstance(corpora, list) or not corpora:
        raise AuditError("Manifest has no 'corpora' list")
    seen = set()
    for entry in corpora:
        if not isinstance(entry, dict):
            raise AuditError("Manifest corpus entry is not an object")
        for field in REQUIRED_FIELDS:
            if field not in entry or entry[field] in (None, ""):
                raise AuditError(
                    "Manifest corpus entry %r missing field %r"
                    % (entry.get("id", "<unknown>"), field)
                )
        if entry["id"] in seen:
            raise AuditError("Duplicate corpus id %r" % entry["id"])
        seen.add(entry["id"])
    return data


def load_corpus_bytes(entry: Dict[str, Any], root: pathlib.Path = ROOT) -> bytes:
    rel = entry["local_file"]
    path = root / rel
    if not path.is_file():
        raise AuditError("Missing corpus file %s (corpus %s)" % (rel, entry["id"]))
    raw = path.read_bytes()
    actual = hashlib.sha256(raw).hexdigest()
    if actual != entry["sha256"]:
        raise AuditError(
            "Checksum mismatch for %s: expected %s, got %s"
            % (rel, entry["sha256"], actual)
        )
    if len(raw) != entry["bytes"]:
        raise AuditError(
            "Size mismatch for %s: expected %s bytes, got %s"
            % (rel, entry["bytes"], len(raw))
        )
    return raw


def decode_corpus(entry: Dict[str, Any], raw: bytes) -> str:
    try:
        text = raw.decode("utf-8")
    except UnicodeDecodeError as exc:
        raise AuditError(
            "UTF-8 decoding failed for %s at byte offset %d: %s"
            % (entry["local_file"], exc.start, exc.reason)
        )
    line_count = len(text.splitlines())
    if line_count != entry["lines"]:
        raise AuditError(
            "Line count mismatch for %s: expected %s, got %s"
            % (entry["local_file"], entry["lines"], line_count)
        )
    return text


def _finding(
    law_id: str,
    source_file: str,
    line_no: int,
    column: int,
    kind: str,
    context: str,
) -> Dict[str, Any]:
    return {
        "law_id": law_id,
        "source_file": source_file,
        "line_no": line_no,
        "column": column,
        "kind": kind,
        "context": context,
    }


def scan_text(law_id: str, source_file: str, text: str) -> List[Dict[str, Any]]:
    """Scan a decoded corpus and return findings, one per anomalous line/kind."""
    findings: List[Dict[str, Any]] = []

    for line_no, line in enumerate(text.split("\n"), start=1):
        if line.endswith("\r"):
            findings.append(
                _finding(law_id, source_file, line_no, len(line) - 1, "crlf",
                         _context(line, len(line) - 1, len(line)))
            )
            body = line[:-1]
        else:
            body = line

        tab = body.find("\t")
        if tab != -1:
            findings.append(
                _finding(law_id, source_file, line_no, tab, "tab",
                         _context(body, tab, tab + 1))
            )

        for index, ch in enumerate(body):
            if ch in ZERO_WIDTH:
                findings.append(
                    _finding(law_id, source_file, line_no, index, "zero_width",
                             _context(body, index, index + 1))
                )
                break

        for index, ch in enumerate(body):
            code = ord(ch)
            if (code < 0x20 and ch != "\t") or code == 0x7F:
                findings.append(
                    _finding(law_id, source_file, line_no, index, "control_char",
                             _context(body, index, index + 1))
                )
                break

        stripped = body.rstrip(" \t")
        if stripped != body:
            findings.append(
                _finding(law_id, source_file, line_no, len(stripped),
                         "trailing_whitespace",
                         _context(body, len(stripped), len(body)))
            )

        spaces = CONSECUTIVE_SPACES_RE.search(body)
        if spaces:
            findings.append(
                _finding(law_id, source_file, line_no, spaces.start(),
                         "consecutive_spaces",
                         _context(body, spaces.start(), spaces.end()))
            )

        has_fullwidth = bool(FULLWIDTH_DIGIT_RE.search(body))
        has_ascii = bool(ASCII_DIGIT_RE.search(body))
        if has_fullwidth and has_ascii:
            first = min(
                m.start()
                for m in (
                    FULLWIDTH_DIGIT_RE.search(body),
                    ASCII_DIGIT_RE.search(body),
                )
                if m is not None
            )
            findings.append(
                _finding(law_id, source_file, line_no, first, "mixed_digit_width",
                         _context(body, first, first + 1))
            )

    return findings


def scan_bom(law_id: str, source_file: str, raw: bytes) -> List[Dict[str, Any]]:
    if raw.startswith(BOM):
        return [_finding(law_id, source_file, 1, 0, "bom", "\\xef\\xbb\\xbf")]
    return []


def _sort_key(row: Dict[str, Any]) -> Tuple[str, str, int, str, int]:
    return (
        row["law_id"],
        row["source_file"],
        row["line_no"],
        row["kind"],
        row["column"],
    )


def build_report(manifest: Dict[str, Any], root: pathlib.Path = ROOT) -> Dict[str, Any]:
    findings: List[Dict[str, Any]] = []
    for entry in manifest["corpora"]:
        law_id = entry["id"]
        source_file = entry["local_file"]
        raw = load_corpus_bytes(entry, root)
        text = decode_corpus(entry, raw)
        findings.extend(scan_bom(law_id, source_file, raw))
        findings.extend(scan_text(law_id, source_file, text))

    findings.sort(key=_sort_key)

    by_kind: Dict[str, int] = {kind: 0 for kind in KIND_ORDER}
    by_law: Dict[str, Dict[str, Any]] = {
        entry["id"]: {
            "title_zh": entry["title_zh"],
            "source_file": entry["local_file"],
            "findings": 0,
        }
        for entry in manifest["corpora"]
    }
    for row in findings:
        by_kind[row["kind"]] = by_kind.get(row["kind"], 0) + 1
        by_law[row["law_id"]]["findings"] += 1

    kinds_with_findings = {k: v for k, v in by_kind.items() if v}
    return {
        "schema_version": "0.1.0",
        "disclaimer": DISCLAIMER,
        "scope": "corpus/manifest.json#corpora (current editions only; historical_editions excluded)",
        "corpora_scanned": len(manifest["corpora"]),
        "kinds": list(KIND_ORDER),
        "totals": {
            "findings": len(findings),
            "laws_with_findings": sum(1 for v in by_law.values() if v["findings"]),
            "kinds_with_findings": len(kinds_with_findings),
        },
        "by_kind": kinds_with_findings,
        "by_law": by_law,
        "findings": findings,
    }


def render_report(report: Dict[str, Any]) -> bytes:
    text = json.dumps(report, ensure_ascii=False, indent=2)
    if not text.endswith("\n"):
        text += "\n"
    return text.encode("utf-8")


def main(argv: Optional[Iterable[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        description="Deterministically audit corpus encoding and typography."
    )
    parser.add_argument(
        "--check",
        action="store_true",
        help="Verify the committed report is up to date without writing it.",
    )
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        manifest = load_manifest()
        data = render_report(build_report(manifest))
    except AuditError as exc:
        print("AUDIT FAILED: %s" % exc)
        return 2

    if args.check:
        if not REPORT.exists() or REPORT.read_bytes() != data:
            print("SYNC CHECK FAILED: %s is out of date" % REPORT.relative_to(ROOT))
            return 1
        print("Sync check passed (%s is up to date)" % REPORT.relative_to(ROOT))
        return 0

    REPORT.parent.mkdir(parents=True, exist_ok=True)
    REPORT.write_bytes(data)
    report = json.loads(data.decode("utf-8"))
    print(
        "Wrote %s (%d findings across %d corpora)"
        % (REPORT.relative_to(ROOT), report["totals"]["findings"], report["corpora_scanned"])
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
