## 破产费用优先，破产费用和共益债务各自组内按比例清偿

[企业破产法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（2006 年通过，2007 年 6 月 1 日起施行）第 41–43 条。[EstateProRata](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/EstateProRata.lean) 复用同目录 `Basic.lean` 中 `liquidate` 的清偿顺序，只取前两组。法院受理后发生、依第 41 条或第 42 条归类且同时待清偿的各笔金额与可用财产均已核定，单位为分。

- 第 43 条第 1、2 款。财产不足先付破产费用，余款再付共益债务（`fees_short`、`common_short`、`both_full`）。空组合法，零额明细退回核对，零财产仍有计算结果（`invalid_iff`、`zero_assets`）。
- 第 3 款。同一组各笔以本组清偿额乘该笔金额为分子、以该组总额为分母，空组以 1 为分母。分子按输入顺序排列。任意长度的有效清单均满足逐笔不超额、组内精确守恒、两组加余额覆盖全部财产（`share_at`、`no_excess`、`shares_conserved`、`plan_conserved`）。逐笔向下取整才得到已有 `proRataAll` 的结果（`floor_agrees`）。模型不确定实际支付时尾差归属。
- 第 4 款。仅当财产不足以清偿破产费用时触发本款管理人提请终结义务。恰好足额即不触发，即便共益债务全未清偿（`petition_iff`、`petition_cutoff`）。申请与法院裁定分开，不模拟法院收件后十五日的裁定与公告程序，也不回溯此前随时清偿的款项。
