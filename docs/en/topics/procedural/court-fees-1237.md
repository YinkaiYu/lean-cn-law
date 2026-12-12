## Which amount determines the litigation fee?

Under the ordinary [litigation fee rules](https://ipc.court.gov.cn/zh-cn/news/view-399.html), a CNY 500,000 property claim costs CNY 8,800 at first instance. A sole appellant contesting CNY 100,000 pays CNY 2,300. In another case the claim is CNY 1 million but only CNY 100,000 is preserved, giving a CNY 1,020 preservation fee. Preserving CNY 895,999.99 gives exactly CNY 4,999.99995. One more fen reaches the CNY 5,000 cap. No collection rounding is assumed.

Dividing CNY 300,000 in a divorce adds CNY 500, giving CNY 550–800 while the local rate is unknown. CNY 120,000 in personality rights damages adds CNY 600. Domestic enforcement of CNY 500,000 costs CNY 7,400 payable after enforcement. The application fee for a CNY 100,000 payment order is CNY 2,300/3. An objection alone cannot shift liability to the applicant. Its causal role in ending the procedure must be established. [Rules and scope](../../mapping/procedural/court-fees-1237.md)

## Litigation fees under Articles 10, 13, 14, 17, 20 and 36 (#1237–#1241)

Base commit `292db5af2e172cbaec4a995b969f6b674f4a8c99`. The lead Codex agent handled schedules, procedural facts and integration. Agent `source` registered Order No. 481 and `personal` implemented divorce and personality rights fees. Two independent reviewers had no drafting role and worked read-only. All four subagents used gpt-6.2-sol at medium reasoning effort. Tree IDs below exclude this entry.

- In round one, `review_one` checked all 56 articles against the court publication and independently compared 12,574 rational calculations on `e3cd6025`. The reviewer flagged the distinction between an open objection period and confirmed absence of objection, and between statutory endpoints and local charges. Recheck of `58815ffc` passed both structure tests, both Lean modules and all 27 axiom checks.
- In round two, `review_two` started on `d7fc8631`, checked the revisions and requested clearer English on the excess over CNY 200,000 in divorce cases. The semantic and mapping tree `1f5f037f5a8f3781c024a2e04b8c013925f669a3` passed source comparison, Lean recompilation, seven independent calculations for each of 70 amounts and checks of unresolved facts.

The repository inventory subsequently identified two missing audit entries for generated numbering and increasing-order proofs. Tree `a1ea6d4a` added both, bringing the total to 29 including the 27 semantic theorems.

Both reviewers returned `VERDICT: CONVERGED`. The review covers ordinary statutory charges and makes no finding of a legislative defect.

### Review on the submission base

The topic was integrated on `e6870387c3a28fdc67532212a3344a3701b6450b`. The contract rules, entry points and documentation from #1495, #1500 and #1501 were preserved. The fee text was placed after the Phase 3 marker, and its axiom entries were placed with neighboring civil procedure entries. Both independent reviewers used gpt-6.2-sol at medium reasoning effort.

- In round one, `integration_review1` found a missing final newline in the axiom audit on `f636d238`. The newline was restored. On `1c0df499e4b54bc170df20dfd2d6aa7ebcbe386e`, byte comparisons using `git show` recovered the original four Markdown files and axiom audit after removing the fee blocks. Checks passed for 158 generated skeleton files and 20 site pages.
- In round two, `integration_review2` checked the same corrected tree independently. Removing the added blocks recovered the upstream bilingual research pages and axiom audit. Each of the 29 new theorems was registered once. The Lean sources of the three upstream topics matched byte for byte. Skeleton, site, import registry and diff checks passed.

Both rounds returned `VERDICT: CONVERGED`.
