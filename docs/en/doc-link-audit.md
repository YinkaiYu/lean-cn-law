# Documentation Relative-Link Audit

`scripts/audit_doc_links.py` is a deterministic static screening tool that checks whether relative links in repository documentation point at files and heading anchors that actually exist, and validates this repository's corpus manifest fail-closed. This page covers its goal, CLI, report schema and boundaries. [中文](../doc-link-audit.md)

---

## 1. Goal

- **Deterministic**: identical repository content always produces a byte-identical report, so `--check` can compare it in CI.
- **Indexable**: broken files, broken anchors and external links are listed separately for retrieval and maintenance.
- **Fail-closed**: a missing manifest field, a missing corpus file, a SHA-256 mismatch or a parse failure aborts with an error instead of being skipped silently.

## 2. Scope

By default it scans these Markdown files:

- `docs/*.md`
- `docs/en/*.md`
- root-level `AGENTS.md`, `README.md`, `README_EN.md`, `CONTRIBUTING.md`, `CONTRIBUTING_EN.md`

Only current corpora (`corpora`) are validated; `historical_editions` are not scanned.

## 3. Parsing Rules

1. Fenced code blocks (```` ``` ````/```` ~~~ ````) and inline code are removed before `[text](target)` links are parsed.
2. Targets with a protocol prefix such as `https:`, `http:`, `mailto:`, `paseo:`, `tel:` or `data:` are recorded as external and skipped; reachability is not checked.
3. Every other target is resolved as a relative path against the source file's directory.
4. A missing target file is recorded under `broken_file`.
5. When a target carries `#anchor` and resolves to a Markdown file, the anchor is checked against GitHub-style heading slugs; line anchors `#L12`/`#L12-L34` are accepted.
6. Broken links **do not** make the command fail; `--check` only verifies that the committed report is current.

## 4. CLI

```bash
python3 scripts/audit_doc_links.py          # write/overwrite reports/doc_links.json
python3 scripts/audit_doc_links.py --check  # regenerate and compare byte-for-byte; non-zero on drift
```

Exit codes:

| Code | Meaning |
|---:|---|
| 0 | Success (default mode wrote the report; `--check` matched the committed report) |
| 1 | `--check`: report is stale and must be regenerated |
| 2 | Fail-closed error: unreadable input, corpus validation failure or missing report |

## 5. Report Schema

The report is written to [`reports/doc_links.json`](../../reports/doc_links.json) with `ensure_ascii=False`, `indent=2` and a single trailing newline.

```json
{
  "schema_version": 1,
  "tool": "scripts/audit_doc_links.py",
  "scope": { "files": ["docs/...", "README.md"] },
  "corpus": {
    "manifest": "corpus/manifest.json",
    "current_corpora": 52,
    "sha256_verified": 52,
    "parsed": 52
  },
  "summary": {
    "files_scanned": 44,
    "internal_links": 1449,
    "external_links_skipped": 387,
    "broken_file": 0,
    "broken_anchor": 0
  },
  "broken_file": [
    { "source": "docs/x.md", "line": 3, "target": "../missing.md", "resolved": "missing.md" }
  ],
  "broken_anchor": [
    { "source": "docs/x.md", "line": 4, "target": "y.md#bad", "anchor": "bad" }
  ],
  "skipped_external": [
    { "source": "docs/x.md", "line": 5, "scheme": "https", "target": "https://example.com" }
  ]
}
```

All lists are stably sorted by `(source, line, target)`.

## 6. Corpus Validation

For [`corpus/manifest.json`](../../corpus/manifest.json) and every current corpus:

- `corpora` is a non-empty list, each item an object with non-empty `id`, `local_file` and `sha256`;
- `id` values are unique;
- `local_file` exists;
- the file's SHA-256 matches the manifest;
- the file parses through the read-only interface of `scripts/parsers.py` (`single_md` / `per_article_dir` / `unnumbered_reply`).

Any failure exits with code 2.

## 7. Boundaries

- This tool performs **deterministic screening and indexing only**. It does not judge whether a link is legally correct, nor does it evaluate any statute, conclusion or characterization.
- It does not check external URL reachability and does not render Markdown.
- Anchors approximate GitHub-style slugs; non-GitHub renderers (e.g. other site generators) may differ.
- Tests live in [`scripts/tests/test_doc_link_audit.py`](../../scripts/tests/test_doc_link_audit.py).
