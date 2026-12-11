# Statutory Definition Extractor (defs-engine)

`scripts/extract_definitions.py` deterministically and offline extracts explicit statutory definitions from the `corpus/` materials and writes `reports/legal_definitions.json`. This page documents its goal, boundaries, CLI, report schema, and verification.

---

## 1. Goal

- Structure explicit definition formulas such as “本法所称 X，是指/包括/为/系 …” into auditable records.
- Provide a stable, machine-readable inventory for later formalisation, terminology-consistency review, and amendment proposals.
- Guarantee byte-identical output for the same corpus and manifest on any machine and on every run.

## 2. Boundaries (what it does not do)

1. **Whitelisted formulas only**: `本法` / `本条例` / `本办法` / `本规定` / `本解释` / `本细则` + `所称` + term + `是指` / `包括` / `为` / `系`.
2. **No inference**: bare colons, quoted phrases, “所称” without a definition verb, and reversed formulas (e.g. “劳务派遣单位是本法所称用人单位”) are not extracted. `前款所称`, `本条所称`, `本编所称`, and `民法所称` are outside the whitelist and are deferred to later milestones.
3. **Conservative continuation**: after a definition paragraph, a following paragraph is merged only when it is a legal-fiction or back-reference continuation (`以……论`, `视为`, or a paragraph starting with `前款` / `本条`). An independent normative paragraph stops the definition even if it contains “包括”.
4. **No synonym merging and no substantive judgement** about whether a definition is correct, and no validity assessment of any provision.

> The output is a **deterministic text index and descriptive review aid**, not a legal classification. Extraction only surfaces explicit definition formulas present in the text; repeated terms within a law, cross-law shared terms, and cycles merely flag material for human review and do not constitute a legal classification, validity assessment, or finding of a defect for any provision. The application of a specific provision remains a matter for external legal judgement. The top-level `disclaimer` field records this boundary verbatim.

## 3. CLI

```bash
# Generate or update reports/legal_definitions.json (no write when unchanged)
python3 scripts/extract_definitions.py

# Verify the checked-in report matches the current corpus and script
python3 scripts/extract_definitions.py --check
```

Exit codes:

| Code | Meaning |
|---|---|
| `0` | Success; with `--check`, the report is up to date |
| `1` | With `--check`: report missing, not UTF-8, or stale |
| `2` | Manifest/corpus validation failed (missing file, digest mismatch, unknown format, …) |

## 4. Inputs and fail-closed validation

- Inputs are `corpus/manifest.json` and the corpus files it lists; parsing reuses `scripts/parsers.py` (single Markdown file, per-article directory, and unnumbered reply formats).
- Every run validates:
  - `corpora` is a non-empty array and each entry has non-empty `id`, `local_file`, `sha256`;
  - `id` and `local_file` are unique;
  - `local_file` is a repository-relative path (absolute paths and `..` are rejected);
  - the corpus file exists and its SHA-256 matches the manifest digest;
  - `format` is one of `single_md`, `per_article_dir`, `unnumbered_reply`.
- Any failure aborts the whole run; no partial report is produced.

## 5. Report schema (`reports/legal_definitions.json`)

```text
{
  "schema_version": "0.1.0",
  "generator": "scripts/extract_definitions.py",
  "disclaimer": "<fixed scope statement, see below>",
  "manifest_sha256": "<SHA-256 of the manifest>",
  "corpora_count": 52,
  "totals": { "definitions": 21, "laws_with_definitions": 7 },
  "definitions": [ ... ],
  "analysis": { ... }
}
```

`disclaimer` is a fixed constant in the script and is byte-identical on every run. It states the nature and limits of the report (the checked-in value is Chinese):

> 本报告是对成文法语料中显式法定定义句式的确定性筛查与文本索引，不构成法律定性、效力判断或漏洞认定；所列发现项（含重复、循环与同名标记）仅为待人工复核的线索，具体条款适用仍由外部法律判断。

In English: this report is a deterministic screening and text index of explicit statutory definition formulas; it is not a legal classification, validity assessment, or finding of a defect. Listed findings (including repetitions, cycles, and same-name markers) are leads for human review only, and the application of any specific provision remains a matter for external legal judgement. Because the field declares the tool's scope, changing its wording requires updating this page and the Chinese page together.

Each `definitions` entry:

| Field | Meaning |
|---|---|
| `law_id` | Corpus id from the manifest |
| `law_title_zh` / `norm_level` | Registered title and norm level |
| `article_no` / `article_suffix` | Base article number and inserted-article suffix |
| `article` | Display label, e.g. `第194条`, `第17条之1` |
| `paragraph` | Paragraph (款) number; items (项) belong to their paragraph |
| `term` | Defined term (leading/trailing 的 and punctuation removed) |
| `marker` / `verb` | Matched whitelist marker and definition verb |
| `definition_zh` | Definiens (including items and conservatively merged continuations) |
| `source_file` / `line_no` | Corpus-relative path and line number |

`analysis` entries:

| Field | Meaning |
|---|---|
| `by_marker` / `by_verb` / `by_law` | Counts by marker, verb, and law |
| `same_law_repeated_terms` | Terms defined more than once in the same law, with locations |
| `cross_law_shared_terms` | Same term across laws, involved laws, and whether wording is identical after whitespace normalisation |
| `same_law_two_cycles` | Two-term cycles inside one law where each definition mentions the other |
| `term_repeated_in_definiens` | Literal term occurrence inside its own definiens (substring heuristic; compound words can cause false positives, review only) |

## 6. Determinism and tests

- Rows are sorted by manifest order, article number, paragraph, line number, and within-paragraph match order. JSON is UTF-8 (no BOM) with LF endings and fixed indentation.
- Tests:

```bash
python3 -m unittest discover -s scripts/tests -p 'test_definition_extraction.py'
```

They cover positive/negative examples, known real-corpus samples (Company Law art. 2; Criminal Law arts. 91–99), continuation boundaries (Company Law art. 194; Criminal Law art. 93), multiple definitions in one paragraph, determinism, `--check`, bad manifests/digests, and false-positive guards.

## 7. Not a legal classification

This report is a text-extraction and indexing result only. Its top-level `disclaimer` field fixes the scope: the report is a deterministic screening/index, not a legal classification, validity assessment, or finding of a defect, and listed findings are leads for human review only. Whether a term legally constitutes a definition, and whether a repetition or cycle warrants an amendment, must be judged independently by qualified people against the official text and legal method; the application of a specific provision remains a matter for external legal judgement, and this tool does not replace that judgement.
