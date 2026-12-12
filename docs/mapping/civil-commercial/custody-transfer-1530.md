## 《民法典》第894条：保管物转交第三人的约定与致损因果（#1530）

模型：[`CustodyTransfer.lean`](../../../CnLaw/Semantics/CivilCommercial/Contracts/CustodyTransfer.lean)，命名空间 `CnLaw.Semantics.CustodyTransfer`，34条公开定理。依据2020年5月28日通过、2021年1月1日起施行的[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)；与 `corpus/civil_code_contracts.md` 第1451、1453行逐字核对：

> 第八百九十四条 保管人不得将保管物转交第三人保管，但是当事人另有约定的除外。
>
> 保管人违反前款规定，将保管物转交第三人保管，造成保管物损失的，应当承担赔偿责任。

保管关系及该版本对个案的适用由外部核定。`Agreement.absent` 是已确认无约定；`permitsThisTransfer` 是有效许可覆盖本次第三人、方式和条件；`doesNotPermitThisTransfer` 是另约不许可本次转交。三者均不同于 `Evidence.unresolved`。`ReviewReason` 分别保留缺证、事实冲突、待法律评价，不替审理者作证据取舍或裁量。

| 条款或核验目的 | 实现 | 全称定理与非空见证 |
|---|---|---|
| 第1款：转交事实及许可范围 | `transferDecision` | `unauthorized_iff`、`no_transfer_decision`、`transfer_decision_independent_of_loss` |
| 第1款：事实和许可未核定 | `Evidence`、`ReviewReason` | `transfer_unresolved`、`agreement_unresolved` |
| 第2款：全部成立要件及同额损失 | `compensation` | `liable_iff`、`causal_loss_payable`、`outside_permission_payable`、`liable_exact_loss` |
| 第2款：擅自转交本身不足以赔偿 | 因果独立输入 `causedLoss` | `unauthorized_without_causation`、`causation_switch`、`unauthorized_alone_insufficient` |
| 第1款但书、未转交分支 | `noArticle894Basis` | `permitted_transfer_no_article894_basis`、`not_transferred_no_article894_basis`、`no_transfer_with_irrelevant_unknowns` |
| 输入审查：显式冲突和跨字段矛盾 | `factsConflict` | `conflict_blocks_amount`、`explicit_conflict_detected`、`impossible_transfer_causation`、`positive_causation_with_zero_loss` |
| 第2款：转交、许可、因果、数额分别待核 | `needsReview` | `unresolved_transfer_amount`、`unresolved_agreement_amount`、`unresolved_causation_amount`、`unresolved_loss_amount` |
| 待核不等于金额0 | `article894Amount?` | `review_amount_none`、`amount_none_iff_review`、`distinct_review_reasons_800` |
| 零损失与无关缺证 | 不强行补足已无需判断的事实 | `zero_loss_boundary`、`zero_loss_never_liable`、`zero_loss_with_unresolved_causation`、`unresolved_transfer_zero_loss` |
| 因果已排除而其他资料待核 | 行为判断仍可待核，本条赔偿依据可以确定否定 | `unresolved_permission_no_causation`、`no_causation_with_missing_loss` |
| 800元及一分钱边界 | `knownFacts`、`demoOutput` | `acceptance_800_fen`、`exact_cent_boundaries` |

**金额和因果口径。** 金额是已核定的保管物损失，以整数分输入，800.00元为80000分；不能由物品价值或未经审核的请求额推定。`causedLoss = known true` 表示本次转交确已造成所列全部正损失。部分因果及赔偿范围、酌减等须外部先行核定，布尔开关不估算比例。`known false` 表示这笔损失与转交的因果已被排除；`unresolved` 表示尚未作出相应认定。肯定致损同时输入未转交或零损失时，返回事实冲突。

**结论的限定。** `noArticle894Basis` 和其金额投影 `some 0` 仅排除第894条第2款依据，保留其他请求权。`none` 仅为待核，所有显式冲突先拦截；非冲突的未知资料按具体分支处理。一般保管过错及第897条的有偿/无偿、故意/重大过失规则、第三人过错、合同成立和时际适用不在本模块内。此为正面规则核验，不新增缺陷登记或修法建议。
