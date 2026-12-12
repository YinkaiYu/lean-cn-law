## Export Control Law Art. 33 Minimum-Fine Threshold Jump (CnLaw/Semantics/Economic/MarketRegulation/ExportControlFineJump.lean)

Sources: the National People's Congress legal database (flk.npc.gov.cn; promulgated 2020-10-17, effective 2020-12-01) and the MOFCOM China Export Control Information Network statute page, anchored on the in-repo `CnLawNational/S/Economic/S059.lean` Layer-1 skeleton (`lexifina/china-law@8cfb75cfc5`). The Export Control Law is not among the 90 laws in `corpus/*.md`; following the established precedent of `CnLaw/Semantics/NationalSweepDiscoveries.lean` modelling national-sweep laws from the skeleton, this module proceeds from that skeleton anchor. Amounts are in fen. Claimed in [Issue #1081](https://github.com/lean-cn-law/lean-cn-law/issues/1081).

Art. 33 verbatim: "出口经营者未取得相关管制物项的出口经营资格从事有关管制物项出口的，给予警告，责令停止违法行为，没收违法所得，违法经营额五十万元以上的，并处违法经营额五倍以上十倍以下罚款；没有违法经营额或者违法经营额不足五十万元的，并处五十万元以上五百万元以下罚款。"

| Statutory provision / verification purpose | Model symbols | Theorems |
|---|---|---|
| Art. 33 lower branch (no illegal turnover, or illegal turnover below RMB 500,000): minimum fine 50000000 fen (¥500,000), maximum fine 500000000 fen (¥5,000,000); zero turnover (no illegal turnover) falls in this branch, ¥500,000–¥5,000,000 | `minFineFen`, `maxFineFen`, `fineRangeFen` | `art33_minFine_of_below`, `art33_maxFine_of_below` |
| Art. 33 upper branch (illegal turnover of RMB 500,000 or more, inclusive): minimum fine is 5x the illegal turnover; at the threshold the maximum fine is likewise 500000000 fen (¥5,000,000) | `minFineFen`, `maxFineFen` | `art33_minFine_of_atOrAbove`, `art33_maxFine_of_atOrAbove` |
| Threshold-jump cases: turnover of 49999999 fen (¥499,999.99, below RMB 500,000) has a minimum fine of 50000000 fen (¥500,000); exactly 50000000 fen (¥500,000; "RMB 500,000 or more" is inclusive) jumps the minimum to 250000000 fen (¥2,500,000, 5x); +1 more fen jumps it by 200000000 fen (¥2,000,000) | `minFineFen`, `maxFineFen` | `art33_cliff_concrete`, `art33_minFine_jump_at_threshold`, `art33_minFine_below_lt_at_threshold` |
| Consistency invariants: the maximum fine is 500000000 fen (¥5,000,000) on both sides of the threshold with no jump, and the minimum fine is monotone non-decreasing overall (a cliff/discontinuity, not an inversion) | `minFineFen`, `maxFineFen` | `art33_maxFine_step_bound`, `art33_minFine_mono` |
| Amendment patch: aligning the dividing line to RMB 100,000 (10000000 fen) makes 5x exactly equal the RMB 500,000 floor, with each single step increasing by at most 5 fen; the patch agrees with current law on the >= RMB 500,000 interval | `patchedMinFineFen` | `art33_patchedMinFine_step_bound`, `art33_patched_agrees_atOrAbove_threshold` |
| `Option` convention: when `inScope` is false, `fineRangeFen` returns `none` rather than silently zeroing out-of-scope cases | `fineRangeFen` | `art33_fineRange_none_iff` |

**Characterisation:** a `legislativeDefect` candidate (an arithmetic cliff), corresponding to retained national-300-statute semantic-sweep item `e0120b2694c9` (`CONFIRMED_HIGH`, dual-model consensus), **pending legal review**; this module adds no new `SEMANTIC_FAULTS`/core-defect registry entry.

**Scope boundaries:** Art. 33 only; the like-structured Arts. 34-37 are left to follow-up modules. Whether the exporter holds export qualification and the amount of illegal turnover are external facts, supplied as the `inScope` and `turnoverFen` inputs (`fineRangeFen` `Option` convention: false -> `none`).
