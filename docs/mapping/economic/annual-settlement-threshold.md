## 两处工资与免办汇算双门槛（`CnLaw/Semantics/Economic/Taxation/AnnualSettlementThreshold.lean`）

- 《个人所得税法》（2018 年修正，`corpus/income_tax_law.md`）第 3、6、11 条及税率表一：只计工资，门槛用综合所得收入而非应纳税所得额。`twoJobs` 复用 `IncomeTax.comprehensiveTaxQuickFen`。2025 年两处均全年任职，甲每月工资 6000 元、专项扣除 1000 元，乙每月工资 4000 元、仅 12 月增发普通工资。无其他扣除、减免或收入。
- [总局公告 2018 年第 61 号第 6 条](https://fgk.chinatax.gov.cn/zcfgk/c100012/c5194838/content.html)：假设适用普通累计预扣法。`zero_cumulative_withholding` 核验每家每月累计计税基数归零，故无需从年末零税额反推此前没有扣款。假设双方均依法申报。乙增发最多 12000 元时仍不超过本单位累计减除费用。年度计税只扣一次基本费用；整元增发下本例税款精确到分。
- [财政部、税务总局公告 2023 年第 32 号](https://www.mof.gov.cn/jrttts/202308/t20230828_3904464.htm)适用 2024–2027 所得年度；[总局令第 57 号](https://fgk.chinatax.gov.cn/zcfgk/c100011/c5238560/content.html)第 3、6、7、9 条区分汇算差额、无需办理、必须办理和扣除。`skip_iff`、`pay_iff` 仅对范围内正差额适用：收入不超过 12 万元或差额不超过 400 元即可免办。未依法预扣、存在独立申报义务、非居民或政策期外均返回范围外，不推断免税。退税申请和更正申报不建模。`one_fen_boundaries` 独立改变输入测试分界，并非同一工资轨迹。
- `cash_none_iff`：`cashAfterSettlement` 返回 `none` 当且仅当评估结果为范围外或已多缴。空值表示模型不计算该情形的现金余额，不表示余额为零。
- `net_change`、`reversal_iff`：固定其他现金流，符合时选择免办。增收 1 至 12000 整元时，相对基线变化为增收额的 90% 减 2280 元。`prepaid_cash_examples` 以足额预缴作对照，不主张改变预扣方式。未将门槛定性为立法漏洞。
