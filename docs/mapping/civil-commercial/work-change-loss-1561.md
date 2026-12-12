## 《民法典》第 777 条：定作人中途变更要求与返工损失归因（#1561）

[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)第 777 条与[语料第 1107 行](../../../corpus/civil_code_contracts.md#L1107)逐字核对：

> 第七百七十七条 定作人中途变更承揽工作的要求，造成承揽人损失的，应当赔偿损失。

版本为 2020 年 5 月 28 日通过、2021 年 1 月 1 日起施行的《中华人民共和国民法典》。[模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/WorkChangeLoss.lean)限于该版本适用的同一承揽关系、同一要求变动及同一返工损失项目；适用版本、合同关系及核定事实须由外部查明。

| 原文要素或核验边界 | 建模符号及含义 | 全称证明与验收锚点 |
|---|---|---|
| 定作人中途变更承揽工作的要求 | `qualifyingChange`：包含主体、要求变动和中途时点的核定结论 | `no_qualifying_change`、`compensation_iff` |
| 造成承揽人损失 | `causation`：同一变动与该返工损失的因果；`reworkLossFen`：同项目核定损失，整数分 | `known_values_iff`、`no_causation`、`assessed_amount`、`amount_bounded_by_loss` |
| 应当赔偿损失 | `resolve`、`compensationFen`：本条本项目责任；正值、核定零及要件不成立分别返回 | `compensation_iff`、`assessed_zero`、`one_fen_exact` |
| 已确认无关的支出不计入本项 | `unrelatedExpenseFen`：只接收已查明与本项无关的支出 | `unrelated_expense_invariant`：任意两笔无关支出不改变完整结果及金额 |
| 缺证、冲突及待评价分别留痕 | `Finding` 的 `missing`、`conflicting`、`awaitingAssessment`；`ReviewFlags` 同时保留多种类别 | 三项 `missing_*`、三项 `conflicting_*`、三项 `assessment_*`、`amount_none_iff`、`review_nonempty` |
| 800 元／200 元、零分／一分及非空前提 | `acceptanceFacts`、`demoOutput` | `acceptance_switches`、`acceptance_boundaries`、`missing_differs_from_zero`、`nonvacuous_witnesses` |

`qualifyingChange = known false` 表示该变动不符合本条条件，例如开工前调整；不等于宣称没有任何变动。因此，固定同一变动的因果结论再切换“是否中途”不会改变因果字段含义。对同一事实的相反材料尚未排除时，输入应为 `conflicting`，不能自行选用 `known true` 或 `known false`。

本模型先要求三项核定输入完整；即使一项已经否定、另一项仍待核，也保留待核结果，不据此作确定的零额裁判。`known 0` 是已核定零损失，`missing` 是缺少金额证据；待事实评价、估值或裁量核定不等于法定减赔比例，程序不自行裁量。80000 分是验收核定额，不是法定定额、赔偿上限或全部合同责任。无关支出归类亦为外部结论，不能用该字段排除仍在争议的损失。

本专题仅作现行规则核验，不新增缺陷或修法建议。第 778 条协助义务、催告及解除，第 782 条报酬到期，第 787 条任意解除以及其他损失项目、一般损害赔偿规则的调整均不在模型内；本项金额为零不否定其他请求权。
