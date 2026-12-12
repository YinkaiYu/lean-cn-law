## 经营所得的五级超额累进税额

[《个人所得税法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_901ca8faba104739bbf54e22483e6079.html)（2018 年修正，2019 年 1 月 1 日起施行）第 3 条第（二）项、第 6 条第一款第（三）项及[税率表二](../../../corpus/income_tax_law.md)。[BusinessIncome](../../../CnLaw/Semantics/Economic/Taxation/BusinessIncome.lean)以已核定的非负全年应纳税所得额（分）为输入，不处理成本、费用、损失核定及亏损结转。精确结果按百分之一分表示，不推断减免、预缴或取整。

- `scripts/tax_schedules.py` 从表二逐行重建分段和，交给 Lean 核对 `byBracket`。定理 `tax_eq_byBracket` 证明速算式 `tax` 与之全域相等，速算扣除数由级距和税率推得。
- `one_fen` 与 `thresholds` 检验每一分的边际税额、零值及 3 万、9 万、30 万、50 万元各端点和紧邻的下一分。`increase_bounds`、`tax_bounds`、`net_strict` 证明任意增量的税额在增量的 5% 至 35% 之间，扣除此项税额后的余额严格递增。
