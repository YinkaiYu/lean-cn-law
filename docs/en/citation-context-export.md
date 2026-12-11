# Citation Context Export

**Nature**: a self-contained contribution to the M3.2 deterministic static-audit tooling. This tool performs deterministic screening and indexing only; it is **not a legal characterization**. It does not decide whether a citation is valid, currently in force, or outdated, and it does not rank the authority of the cited instrument. Any legal conclusion requires human review.

## 1. Goal

- Scan only the `corpora` (current editions) listed in [`corpus/manifest.json`](../../corpus/manifest.json), verifying SHA-256 for each file.
- Reuse the read-only parsing interface of [`scripts/parsers.py`](../../scripts/parsers.py) to locate citations by article, paragraph, and source line.
- Extract title-bracket citations with `《([^》]{1,80})》` and record up to 40 characters of surrounding text on each side.
- Produce a stably sorted, byte-reproducible [`reports/citation_contexts.json`](../../reports/citation_contexts.json).

## 2. Boundaries

- **Current editions only**: `historical_editions` are not scanned, so historical text cannot enter the report.
- **Body text only**: scanning starts after the `<!-- INFO END -->` metadata marker and stops where the parser stops at an appendix (schedules, annexes, appendices).
- **Literal matching only**: no semantic parsing, no disambiguation of same-named instruments, no citation-chain resolution, and no check that the cited instrument exists.
- **Known regex limits**: titles longer than 80 characters or split across lines are not matched; a nested `《》` inside a title is cut at the first `》` (the common inner `〈〉` form is unaffected).
- **Article attribution comes from the parser**: citations outside an article (for example the enacting basis in a preamble, "根据《……》制定本规定") are still indexed, but `article` and `paragraph` are `null`. Unnumbered replies use the parser's article sentinel `0`; the report records `null` and uses `paragraph` for the reply section number.
- **Lines and context**: `line_no` is the 1-based physical line in the source file. Context is taken from that line and truncated to at most 40 characters on each side.
- **Fail-closed**: a missing manifest field, a missing corpus file, a SHA-256 mismatch, or a parse error aborts with a non-zero exit status.

## 3. CLI

```bash
# Write the report (default)
python3 scripts/export_citation_contexts.py

# Regenerate and compare byte-for-byte with the committed report; non-zero on mismatch
python3 scripts/export_citation_contexts.py --check

# Explicit manifest and report paths (tests or temporary exports)
python3 scripts/export_citation_contexts.py \
  --manifest corpus/manifest.json \
  --report reports/citation_contexts.json
```

## 4. Report schema

Top-level fields:

| Field | Type | Meaning |
|---|---|---|
| `schema_version` | string | Report schema version |
| `generator` | string | Path of the generating script |
| `scope` | string | Scan scope, explicitly current editions |
| `disclaimer` | string | States that this is a literal index, not a legal judgment |
| `totals` | object | Aggregate counts |
| `by_citing_law` | array | Counts per citing law, sorted by count descending then `law_id` |
| `by_cited_title` | array | Top 50 cited titles, sorted by count descending then title |
| `citations` | array | Individual citation records in the stable order below |

`totals`:

| Field | Meaning |
|---|---|
| `corpora_scanned` | Number of current corpora scanned |
| `citations` | Total citation occurrences |
| `distinct_cited_titles` | Distinct cited titles |
| `citing_laws_with_citations` | Citing laws with at least one citation |

Each `citations[]` record:

| Field | Type | Meaning |
|---|---|---|
| `citing_law_id` | string | Corpus id from the manifest |
| `citing_title_zh` | string | Chinese title from the manifest |
| `article` | string \| null | Article number (inserted articles look like `17_1`); `null` when unnumbered or outside an article |
| `paragraph` | integer \| null | Paragraph number (reply section for unnumbered replies); `null` outside an article |
| `line_no` | integer | 1-based line in the source file |
| `cited_title` | string | Title inside the angle brackets |
| `context_before` | string | Up to 40 characters before the citation |
| `context_after` | string | Up to 40 characters after the citation |
| `source_file` | string | Corpus path relative to the repository root |

`by_citing_law[]` entries are `{law_id, title_zh, citations}`; `by_cited_title[]` entries are `{cited_title, citations}`.

## 5. Determinism and formatting

- Corpora are scanned in `id` order; citations are stably sorted by `(citing_law_id, article, paragraph, line_no, in-line offset, cited_title)`.
- Output is UTF-8 without BOM, LF line endings, `ensure_ascii=False`, `indent=2`, with exactly one trailing newline.
- Re-running on the same manifest and corpora is byte-identical.

## 6. Tests

```bash
python3 -m unittest discover -s scripts/tests -p 'test_citation_context_export.py'
```

Coverage: synthetic hits and misses, context truncation, preamble citations, historical-edition exclusion, determinism, `--check`, a bad manifest, a missing file, a bad SHA-256, a parse failure, and the presence of 《中华人民共和国证券法》 in the real corpus.
