## 《行政处罚法》（2021 年修订）加处罚款每日 3% 与封顶线（`CnLaw/Semantics/Administrative/AdministrativePenalty/LateSurcharge.lean`）

语料依据：`corpus/administrative_penalty_law/第072条.md:5`：“（一）到期不缴纳罚款的，每日按罚款数额的百分之三加处罚款，加处罚款的数额不得超出罚款的数额；”。本专题为现行规则正面核验（15 条公开定理），不新增 `SEMANTIC_FAULTS` 或修法草案；与 `AdministrativePenalty/Limitation.lean`（第 29、36、37 条）分工互补、条文不重叠。金额以分（fen）计，加处罚款以 ×100 缩放表示（`surcharge100` 除以 100 即得 fen）。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 72 条第一款第（一）项：到期不缴纳罚款的，每日按罚款数额的百分之三加处罚款；未触顶时按 `3 × daysOverdue × fineFen`（scaled ×100）计，触顶后按罚款数额封顶 | `LateSurchargeFacts`, `surcharge100`（`= min(3 * daysOverdue * fineFen, 100 * fineFen)`，scaled ×100） | `art72_surcharge100_eq_raw_of_within`, `art72_surcharge100_eq_cap_of_reached`, `art72_surcharge100_le_cap` |
| 第 72 条第一款第（一）项封顶时点：恰于第 34 日触顶（第 34 日 raw 为 102%、cap 为 100%），第 33 日仍未触顶且为 99% | `capReached`（`= decide (100 ≤ 3 * days)`） | `art72_capReached_iff`, `art72_cap_iff_day34`, `art72_within_cap_iff_day33`, `art72_surcharge100_eq_cap_iff`, `art72_day33_eq_99pct`, `art72_day34_eq_cap` |
| 第 72 条第一款第（一）项推论：加处罚款不得超出罚款数额，应缴总额不得超出双倍罚款 | `totalPayable100` | `art72_total100_le_double_fine` |
| 逐日与按罚款数额单调不减、零罚款加处罚款为零，以及具体算例悬崖 | `surcharge100`, `totalPayable100`, `lateSurcharge100` | `art72_surcharge100_mono_day`, `art72_surcharge100_mono_fine`, `art72_zero_fine`, `art72_cliff_concrete` |
| 不适用时（`inScope=false`）`lateSurcharge100` 返回 `none` 不作认定，不静默归零 | `lateSurcharge100`（`Option`） | `art72_lateSurcharge100_none_iff` |

**建模边界：**本模块仅建模第 72 条第一款第（一）项；延期/分期缴纳罚款、第（二）至（四）项措施、申请人民法院强制执行的期间，以及到期未缴、逾期日数与罚款数额的事实认定均属外部范围。`daysOverdue` 为已经计数的逾期日数（输入），本模块不计算到期日或期间起算；缩放 ×100 的分表示避免虚构舍入规则，1 fen 罚款第 33 日 0.99 fen 只以 scaled 99 精确呈现，不涉及进位或舍入规则。加处罚款是否属执行罚、以及其与《行政强制法》第 45 条第 2 款的关系不在本模块核验范围。验收算例：罚款 ¥100.00（10000 fen）时，第 0/1/33/34/100 日 `surcharge100` 分别为 0/30000/990000/1000000/1000000，scaled ÷100 = 0/300/9900/10000/10000 fen。
