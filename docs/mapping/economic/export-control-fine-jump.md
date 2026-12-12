## 《出口管制法》第33条最低罚款临界跳变（CnLaw/Semantics/Economic/MarketRegulation/ExportControlFineJump.lean）

原文依据：全国人大法律数据库（flk.npc.gov.cn，2020-10-17公布/2020-12-01施行）与商务部中国出口管制信息网法条页，并以仓内 `CnLawNational/S/Economic/S059.lean` Layer-1 skeleton 为锚点（`lexifina/china-law@8cfb75cfc5`）。《出口管制法》未收入 `corpus/*.md` 90 部语料；本模块依照既有先例 `CnLaw/Semantics/NationalSweepDiscoveries.lean` 从 skeleton 建模全国扫雷法律的做法处理。金额以分计。认领 [Issue #1081](https://github.com/lean-cn-law/lean-cn-law/issues/1081)。

第33条原文：“出口经营者未取得相关管制物项的出口经营资格从事有关管制物项出口的，给予警告，责令停止违法行为，没收违法所得，违法经营额五十万元以上的，并处违法经营额五倍以上十倍以下罚款；没有违法经营额或者违法经营额不足五十万元的，并处五十万元以上五百万元以下罚款。”

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第 33 条下分支（没有违法经营额或者违法经营额不足五十万元）：最低罚款 50000000 分（¥50万）、最高罚款 500000000 分（¥500万）；零经营额（没有违法经营额）落此分支，¥50万–¥500万 | `minFineFen`, `maxFineFen`, `fineRangeFen` | `art33_minFine_of_below`, `art33_maxFine_of_below` |
| 第 33 条上分支（违法经营额五十万元以上，含本数）：最低罚款为违法经营额的 5 倍；临界点处最高罚款同为 500000000 分（¥500万） | `minFineFen`, `maxFineFen` | `art33_minFine_of_atOrAbove`, `art33_maxFine_of_atOrAbove` |
| 临界跳变算例：经营额 49999999 分（¥499,999.99，不足50万元）最低罚款 50000000 分（¥50万）；恰达 50000000 分（¥50万，五十万元以上含本数）最低跳至 250000000 分（¥250万，5倍）；再 +1 分跳增 200000000 分（¥200万） | `minFineFen`, `maxFineFen` | `art33_cliff_concrete`, `art33_minFine_jump_at_threshold`, `art33_minFine_below_lt_at_threshold` |
| 一致性/不变量：最高罚款两侧均为 500000000 分（¥500万）不跳变，最低罚款整体单调不减（断崖/不连续，非倒挂） | `minFineFen`, `maxFineFen` | `art33_maxFine_step_bound`, `art33_minFine_mono` |
| 修法补丁：分界线对齐至10万元（10000000分）时 5 倍恰等于50万元下限，单步增量恒≤5分；≥50万元区间补丁与现行一致 | `patchedMinFineFen` | `art33_patchedMinFine_step_bound`, `art33_patched_agrees_atOrAbove_threshold` |
| `Option` 口径：`inScope` 为假时 `fineRangeFen` 返回 `none`，schema 外情形不静默归零 | `fineRangeFen` | `art33_fineRange_none_iff` |

**定性：** `legislativeDefect` 候选（算术断崖），对应全国300部语义扫雷留存项 `e0120b2694c9`（`CONFIRMED_HIGH` 双模型共识），**待法学复核**；本模块不新增 `SEMANTIC_FAULTS`/核心缺陷登记。

**建模边界：** 仅第33条；第34–37条同型条款留后续。出口经营资格与违法经营额的认定属外部事实，分别以 `inScope`、`turnoverFen` 输入给出（`fineRangeFen` 的 `Option` 口径：`false`→`none`）。
