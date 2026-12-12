## 财产保险的比例赔款与独立施救费限额

[保险法](https://fw.scjgj.sh.gov.cn/alc/law/11/1/20240117133006.html)（2015 年 4 月 24 日修正）第 55、57 条及[保险法解释（四）](https://www.court.gov.cn/fabu/xiangqing/282631.html)（2020 年修正，修正决定自 2021 年 1 月 1 日起施行）第 6 条。[MitigationExpense](../../../CnLaw/Semantics/CivilCommercial/Insurance/MitigationExpense.lean) 限上述版本适用的单一财产保险承保事故，无重复保险、免赔、特别赔付约定或其他抗辩。金额单位为分。

- 第 55 条第 1、2 款。保险价值 v 取合同载明的约定价值，无约定时取事故发生时实际价值。保险金额 s 须为正，且 s 和核定损失 l 均不超过 v。价值待核或数额不合条件时不输出赔付结果（`missing_value`、`invalid_iff`、`accepted_iff`）。第 3 款超额部分无效及退费另行处理。
- 第 55 条第 4 款。不足额保险按 l × s / v 计算赔款，足额时同一算式等于损失额（`underinsured`、`full_cover`）。分数精确保留，不作逐项取整。
- 第 57 条第 2 款。被保险人于事故后为防损减损已支付的必要、合理费用 x，另计 min(s, x)。费用未核时保留损失赔款且合计待核（`expenses_pending`）。两项各自受保险金额限制，合计可超过一倍且至多两倍，全损且合格费用达到限额时取到两倍（`expense_boundary`、`above_one_limit`、`assessed_total_bound`、`both_limits_reached`）。
- 解释（四）第 6 条。已有正额合格费用，保险人仅以措施未见实效抗辩时，法院不予支持，赔付合计不因该抗辩而降低（`defence_iff`、`defence_does_not_reduce`）。费用资格、合理性及损失均由外部审查，不判断第 57 条第 1 款尽力施救义务的履行情况。
