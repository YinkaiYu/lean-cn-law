# Deterministic Corpus Encoding & Typography Audit

[中文](../corpus-language-audit.md) · [Audit report](../../reports/corpus_language_audit.json) · [Tool source](../../scripts/audit_corpus_language.py)

## 1. Goal

This tool byte-level screens every **current corpus** listed under `corpora` in `corpus/manifest.json` and produces a reproducible, machine-readable index so maintainers can locate encoding and typography problems before revising the corpus:

- byte order marks (BOM);
- CRLF line endings;
- tab characters;
- zero-width characters (U+200B / U+200C / U+200D / FEFF);
- control characters other than newline;
- trailing whitespace;
- runs of consecutive spaces;
- full-width and half-width digits mixed on the same line.

`historical_editions` (historical versions) are out of scope, preserving the edition isolation boundary.

**Scope statement**: the tool performs deterministic character-level screening and indexing only. It **never rewrites text** and **makes no legal characterisation** of any kind. It does not interpret provisions and does not distinguish legislative defects from interpretive gaps; findings are leads for human review.

**Disclaimer**: the report always carries a top-level bilingual `disclaimer` field: "本报告是确定性筛查/索引，不构成法律定性、效力判断或漏洞认定；发现项仅为待人工复核线索。 This report is a deterministic screening/index; it does not constitute legal characterisation, validity assessment, or defect determination, and findings are leads for human review only." The field is generated deterministically from a tool constant and does not vary with corpus content.

## 2. Fail-closed validation

The manifest and every corpus are validated strictly; any failure aborts with a non-zero exit code:

- manifest missing, not JSON, or root not an object;
- `corpora` missing or empty;
- an entry missing a required field (`id`, `local_file`, `sha256`, `bytes`, `lines`, `title_zh`, `title_en`, `norm_level`), or a duplicate `id`;
- corpus file missing;
- `sha256` mismatch;
- `bytes` size mismatch;
- UTF-8 decoding failure;
- `lines` line-count mismatch.

**Note**: a UTF-8 decoding failure is a fail-closed abort condition: the tool errors out with a non-zero exit code and **never** records it as a finding. Only anomalies detected after successful decoding appear in the report.

## 3. CLI

```bash
# Generate / overwrite the report
python3 scripts/audit_corpus_language.py

# Verify the committed report is up to date (byte comparison, no write)
python3 scripts/audit_corpus_language.py --check
```

`--check` exits non-zero only when the report is **not byte-identical** to a fresh run; it does **not** fail because findings exist in the corpus. The default mode writes `reports/corpus_language_audit.json`.

## 4. Report schema

`reports/corpus_language_audit.json` is written with `ensure_ascii=False`, two-space indentation, a single trailing newline, UTF-8 without BOM, and LF line endings:

```json
{
  "schema_version": "0.1.0",
  "disclaimer": "This report is a deterministic screening/index; it does not constitute legal characterisation, validity assessment, or defect determination, and …",
  "scope": "corpus/manifest.json#corpora (current editions only; historical_editions excluded)",
  "corpora_scanned": 52,
  "kinds": ["bom", "crlf", "tab", "zero_width", "control_char",
            "trailing_whitespace", "consecutive_spaces", "mixed_digit_width"],
  "totals": {"findings": 0, "laws_with_findings": 0, "kinds_with_findings": 0},
  "by_kind": {},
  "by_law": {"<law_id>": {"title_zh": "…", "source_file": "corpus/….md", "findings": 0}},
  "findings": [
    {
      "law_id": "…",
      "source_file": "corpus/….md",
      "line_no": 1,
      "column": 0,
      "kind": "tab",
      "context": "…[\\t]…"
    }
  ]
}
```

- `findings`: stably sorted by `(law_id, source_file, line_no, kind, column)`; at most one row per line per kind, with `column` the first hit in that line (0-based, counted in Unicode code points).
- `kind`: one of the values in `kinds`.
- `context`: roughly 20 code points around the hit, with the matched span bracketed `[...]`; control and zero-width characters are escaped as `\xNN` / `\uNNNN`.
- `by_kind`: only kinds with findings, with counts.
- `by_law`: every current corpus, including zero-finding entries.
- `totals`: total findings, corpora with findings, kinds with findings.

## 5. Tests

Standard-library `unittest`, in `scripts/tests/test_corpus_language_audit.py`:

```bash
python3 -m unittest discover -s scripts/tests -p 'test_corpus_language_audit.py'
```

Coverage: clean corpus has no findings; dirty corpus reports each kind with line/column; stable ordering and deterministic output; historical editions excluded; `--check` byte comparison; bad manifest (missing field, not JSON); bad sha256; size/line mismatch; missing file; invalid UTF-8.

## 6. Boundaries and maintenance

- Read-only: it modifies no corpus and rewrites no text; fixing encoding or typography is done by maintainers on the upstream corpus, after which the report is regenerated.
- Only current corpora are scanned; historical archives are never touched by this tool.
- Findings are screening leads, not legal conclusions; whether something is a legislative defect, an interpretive gap, or an intentional leave must be reviewed by humans separately.
- The top-level `disclaimer` field fixes the tool boundary; consumers must read it together with the findings and must not use findings to make legal characterisations, validity assessments, or defect determinations.
