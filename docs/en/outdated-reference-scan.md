# Outdated-Repealed-Law Reference Scan (M3.2)

> Part of the repository's operational documentation. The supreme principles live in [`AGENTS.md`](../../AGENTS.md).
> 中文版：[`docs/outdated-reference-scan.md`](../outdated-reference-scan.md)

## 1. Goal

Article 1260 of the Supplementary Provisions of the Civil Code repealed nine statutes with effect from 1 January 2021. A current text that still cites one of those repealed statutes may contain an outdated reference. This tool performs a **deterministic screen** for that situation:

- The only repeal authority is Article 1260 in `corpus/civil_code_supplementary.md`.
- Only the current texts listed under `corpora` in `corpus/manifest.json` are scanned; `historical_editions` are **never** scanned.
- The machine-readable candidate list is written to `reports/outdated_references.json`.

**The tool produces candidates only; it makes no legal determination.** Every candidate carries `review_status=needs_legal_review` and must be assessed by a human legal reviewer before anyone classifies it as `legislativeDefect` (a drafting defect), `interpretiveGap` (a gap for interpretation), or `constructiveLeave` (deliberate latitude). Citing a repealed statute is not necessarily a defect: transitional provisions, temporal-effect rules, legislative history notes, or intentional reliance on the old law can all be legitimate. The tool must never assert a legislative defect on its own.

## 2. Command line

```bash
python3 scripts/scan_outdated_references.py          # generate/refresh reports/outdated_references.json
python3 scripts/scan_outdated_references.py --check  # verify the report matches the corpus, write nothing
```

Exit codes: `0` success; `1` `--check` found the report missing or stale; `2` a corpus, manifest, or Article 1260 check failed (fail-closed).

The script reuses `scripts/parsers.py` to parse provisions and verifies every current corpus file against the SHA-256 recorded in the manifest. Any digest mismatch, malformed manifest, missing Article 1260, or fewer than nine extracted repealed titles aborts with an error rather than degrading silently.

## 3. Repealed statutes

Article 1260 lists nine statutes in the order they appear in Article 1260 (short titles drop the “中华人民共和国” prefix):

| # | Full title | Short title |
| --- | --- | --- |
| 1 | 中华人民共和国婚姻法 | 婚姻法 |
| 2 | 中华人民共和国继承法 | 继承法 |
| 3 | 中华人民共和国民法通则 | 民法通则 |
| 4 | 中华人民共和国收养法 | 收养法 |
| 5 | 中华人民共和国担保法 | 担保法 |
| 6 | 中华人民共和国合同法 | 合同法 |
| 7 | 中华人民共和国物权法 | 物权法 |
| 8 | 中华人民共和国侵权责任法 | 侵权责任法 |
| 9 | 中华人民共和国民法总则 | 民法总则 |

The nine titles are distinct, and remain distinct after dropping the prefix; otherwise the script fails closed.

## 4. Matching rules

1. **Bracketed titles**: every 《…》/〈…〉 citation in a current text whose content exactly equals one of the full or short titles is a candidate with `citation_form=bracketed_title`.
2. **Bare names in strict context**: an unbracketed short title is a candidate (`citation_form=bare_name_with_context`) only when either:
   - a citation verb (根据, 依照, 按照, 依据, 适用, 参照, 违反, 援引, 因) immediately precedes the name and a continuation (第, 规定, 有关, 施行, 生效, 实施, 适用) follows it; or
   - the name is immediately followed by an operative continuation (第, 规定, 施行, 生效, 实施) and is not preceded by a Han character (so “合同法” inside “劳动合同法” never matches).
   Ordinary prose (for example “合同法是一部重要法律”) does not match.
3. **Exclude itself**: Article 1260 is not scanned, so the nine titles it lists can never appear as candidates.
4. **No false positive for a same-named current law**: The Labor Contract Law (《中华人民共和国劳动合同法》) is current; neither its full nor its short title may match.

## 5. Report structure and fields

Top-level fields:

| Field | Meaning |
| --- | --- |
| `schema_version` | Report structure version (currently `0.1.0`) |
| `generator` | Path of the generating script |
| `review_status` | Always `needs_legal_review`: candidates are not legally classified |
| `disclaimer` | Disclaimer: this report is a deterministic screen/index, not a legal characterisation, validity judgment, or finding of a defect; every hit is only a lead requiring human review |
| `repeal_authority` | Repeal authority: corpus ID, article, paragraph |
| `repealed_laws` | The nine repealed laws with `order`, `title`, `short_title` |
| `scanned_corpus_count` / `scanned_corpora` | Number and sorted IDs of scanned current corpora |
| `excluded_historical_editions` | Sorted IDs of excluded historical editions |
| `candidates` | Candidate list, stably sorted |
| `summary` | `candidate_count`, `by_cited_law`, `by_citation_form` |

Each candidate:

| Field | Meaning |
| --- | --- |
| `review_status` | Always `needs_legal_review`: the hit is only a lead for human review, not a legal characterisation, validity judgment, or finding of a defect |
| `cited_law` / `cited_law_short` | Full and short title of the cited repealed law |
| `citation_form` | `bracketed_title` or `bare_name_with_context` |
| `source_corpus_id` / `source_title_zh` / `source_local_file` | The current corpus containing the citation |
| `article_label` / `article_base` / `article_suffix` | Article number (including inserted-article suffix; an unnumbered reply is `正文（无条号）`) |
| `paragraph` | Paragraph number |
| `line` | Source line number (1-based) |
| `offset` | Start offset of the match within its paragraph text |
| `context` | Roughly 30 characters of surrounding source text, with “…” marking truncation |

Sort key: cited law, source corpus ID, base article, inserted suffix, paragraph, line, offset, citation form. This makes the output byte-stable for a given corpus.

## 6. Boundaries and known limits

- **Only the nine principal statutes**: Article 1260 repealed these nine statutes. Their implementing regulations and supporting interpretations are not on the repeal list, even if individual provisions lapse with the principal law; that is outside this tool's determination.
- **Literal name matching**: aliases beyond the full and short titles, nested abbreviations, typos, or bracketed titles split across lines are not recognized.
- **Bare names rely on strict context**: to avoid a flood of false positives, bare names match only in the two contexts above; looser or longer phrasings may be missed and need human reading.
- **No validity judgment**: the tool does not know whether a text is transitional, whether it states temporal-effect rules, or whether a citation is legitimate.
- **Depends on the manifest and digests**: regenerate after the corpus changes; `--check` fails when the report is stale.

## 7. Why human review is required

A legal reviewer familiar with the field must check each candidate:

1. Whether the citation really points to a repealed statute or to a same-named current law or interpretation.
2. Whether the provision is transitional, a temporal-effect rule, or a history note, so citing the old law is legitimate.
3. If it is genuinely outdated, whether it is a `legislativeDefect`, an `interpretiveGap`, or a `constructiveLeave`, and on what basis.

Until that review is complete, no one may publish a candidate as a legislative defect.
