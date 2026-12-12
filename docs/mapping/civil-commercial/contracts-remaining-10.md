## 仓储物提取与提存资格（`CnLaw/Semantics/CivilCommercial/Contracts/WarehousePickup.lean`）

[《民法典》第 914–916 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限仓储合同。请求人资格、期限、凭证效力、必要准备时间、催告效力、合理期限及加收金额均由外部核实。按分计费。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 无约定或约定不明确时，存货人、仓单持有人可随时提取，保管人请求提取须给必要准备时间。缺证不视为期限未约定 | `access` | `open_term_parties`、`unknown_timing` |
| 到期凭仓单、入库单等有效凭证提取。提前不减收，逾期提取须加收，增额未核定时待核 | `access`、`fee` | `sufficient_voucher`、`no_early_reduction`、`late_unpriced`、`positive_increment` |
| 期满未取可催告，催告合理期限届满仍未取可提存。费用与提存条件分开 | `nextStep`、`assess` | `deposit_iff`、`picked_ends_notice`、`fee_ignores_notice`、`notice_ignores_fees`、`collection_examples` |

提取时间仅用于实际提取后的收费核验。提存资格不证明已实际提存、提存成立或债务消灭。

## 赠与财产瑕疵责任（`CnLaw/Semantics/CivilCommercial/Contracts/GiftDefect.lean`）

[《民法典》第 662 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限金钱责任，不处理撤销。附义务限度、与出卖人相同的责任折算额、因故意不告知瑕疵或保证无瑕疵造成的可赔损失和重合额均须核实，金额单位为分。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 普通赠与无第一款瑕疵责任，附义务时以该义务为限 | `seller` | `ordinary_no_seller`、`burden_limit`、`unknown_burden` |
| 第二款单独审查损害事由及因果，不受第一款限额改变影响 | `damages`、`assess` | `damages_independent`、`ground_suffices`、`missing_link`、`cause_excluded` |
| 两项正额仅在重合额核实时合计并扣重。重合额缺证或超出任一分项时总额待核 | `combine` | `unknown_overlap`、`invalid_overlap`、`net_conservation`、`full_overlap`、`defect_examples` |

扣重是对已核实金额的算术核对，不预设请求权竞合的裁判方式。

## 民法典第712、713条：租赁维修、自行维修费用与使用影响

[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) · [语料](../../../corpus/civil_code_contracts.md) · [模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/LeaseRepair.lean) · [验收例](../../../scripts/judgments/lease_repair_rule_examples.lean) · [认领正文](https://github.com/lean-cn-law/lean-cn-law/issues/1428)

版本为2020年5月28日通过、2021年1月1日起施行的《民法典》。本项属于规则核验，不登记法律漏洞。调用方须核定同一租赁、同一维修事项及该版本的个案适用；生效日不代替时际适用判断。

| 法条位置 | 已核定事实与结论 | 主要证明 |
|---|---|---|
| 第712条、第713条第二款 | 适用范围、维修必要性、无另约及无承租人过错因果均核定时，进入出租人法定维修义务。另约存在须解释实际条款，不直接认定承租人承担费用。 | `repair_duty_iff`、`other_agreement_controls`、`other_agreement_does_not_identify_payer` |
| 第713条第一款第一句 | 请求时间、合理期限末时点、观察时间及履行记录分别输入。期限合理性由外部核定，不预设统一天数；末时点仍属期限内。 | `within_period`、`cutoff_is_still_in_period`、`first_instant_after_cutoff`、`timely_fulfillment`、`late_fulfillment` |
| 第713条第一款第二句 | 出租人义务成立，在自行维修开始时已过合理期限且仍未履行，实际自行维修及金额已核定的，出租人负担该项费用。800元为80000分。 | `lessor_expense_iff`、`expense_exact`、`acceptance_800_yuan`、`ordinary_family`、`nonempty_reimbursement` |
| 第713条第二款 | 已核定承租人过错导致维修需要时，催告、期限届满、维修记录及费用金额不能恢复该法定维修义务。其他有效约定的责任独立核定。 | `fault_never_creates_default_duty`、`notice_cannot_override_fault` |
| 第713条第一款第三句 | 维修实际导致使用受影响的通常适用情形，单列相应减租或者延长租期；维修费用不充当减租金额。专门调整约定与维修义务约定分开。 | `relief_iff`、`relief_independent_of_notice_and_expense`、`repair_allocation_does_not_set_adjustment_terms`、`expense_independent_of_use_impact` |

金额使用自然数分；外部金额接收整数，负数拒绝，未知为待核，已核定零元和一分钱均保留。`missing_amount_is_not_zero` 在费用负担依据成立时只保留数额待核；`zero_and_one_fen`、`negative_amount_rejected`、`one_fen_sensitivity` 覆盖边界。`ordinary_family` 对任意自然数金额构造真实可满足的正向输入，避免仅以800元单点或不可满足前提作证。

`stageAt` 按同一已核定时间尺度回查自行维修开始时的状态，而不是使用后来观察到的逾期倒推。`premature_repair_not_cured_by_later_delay` 排除提前维修被后来迟延追认；`later_completion_preserves_history` 保留后来履行之前已经形成的历史状态。记录仅知同日而先后未明时，应细化时间或保留履行未知；`completedAt` 表示该时点已经完成的确定事实，不推断同日内的先后。

`missing_reasonable_deadline` 将合理期限证据不足保留为待核；请求或履行未知同样独立处理。无请求、期限内、已履行及未证明自行维修均不产生本模型的费用转移结论。它们不排除紧急维修或其他独立请求权。倒置期限、未来请求、未来履行、未来自行维修、同一维修事项的履行早于请求等矛盾记录均有显式异常分支。

第713条第二款明文免除的是前款维修义务。本模型没有将其扩大为一切使用救济的否定：过错情形的减租/延租进入 `faultInteractionReview`，另约的调整效果亦另核。通常分支只输出“相应减租或者延长租期”的救济方向，不自行选择、计算数额或期限，不凭800元费用推定减租800元，也不自动累计两项救济。实际维修与使用影响的因果关系须核实；影响未知不同于无影响。

## 运输路线偏离与增加运费（`CnLaw/Semantics/CivilCommercial/Contracts/RouteFreight.lean`）

[《民法典》第 812、813 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限单段货运，适用的约定路线或通常路线、是否遵守、可归因于偏离的新增运费均由外部核实。金额为分。排除联运和不可抗力返还。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 路线合规或无增量时本项拒付额为零，路线和履行证据不足待核 | `Route`、`assess` | `compliant_route`、`no_extra`、`missing_route`、`missing_compliance` |
| 偏离时仅可拒付因果增量，正增费缺因果或归因额超过增费待核 | `Bill`、`Assessment` | `causal_split`、`cap_and_conservation`、`missing_causation`、`inconsistent_increment` |

## 托运人交付前变更指令（`CnLaw/Semantics/CivilCommercial/Contracts/ConsignorInstructions.lean`）

[《民法典》第 829 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。以承运人交付收货人为界，固定请求主体为托运人。按分输入完整且不重叠的承运人损失明细，因果关系由外部核实。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 交付前可要求中止、返还、变更到达地或改交其他收货人，交付后退出本条，先后不明待核 | `Instruction`、`assess` | `before_all_instructions`、`permission_iff`、`delivery_cutoff` |
| 指令不以先赔偿为前提，无关损失不计入，缺台账或正金额因果不明时赔偿总额待核 | `compensation` | `missing_ledger`、`causal_addition`、`unrelated_excluded`、`unknown_positive_loss`、`zero_neutral` |

## 普通保管的领取与原物孳息返还（`CnLaw/Semantics/CivilCommercial/Contracts/CustodyCollection.lean`）

[《民法典》第 899、900 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限普通保管，排除仓储、第 901 条替代返还及保管过错。原物身份、孳息及返还数量须核实。特别事由存在时另行复核请求效力。第 896 条下，第三人仅主张权利不免除返还义务，依法采取的保全或执行措施须另核。第 903 条所涉欠费留置及当事人另约也须另核。`returnBoth` 仅列原物与孳息的未返数量，不判断能否立即交付。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 寄存人可随时领取，保管人须区分未约定、约定不明、定期及缺证 | `collection` | `depositor_anytime`、`unbounded_request`、`asymmetry_iff`、`missing_term`、`fixed_exceptions` |
| 届满或提前领取触发返还，分项核算原物与孳息，超量记录待核 | `assess`、`outstanding` | `due_iff`、`incomplete_trigger`、`separate_accounts`、`item_conservation`、`invalid_count` |

## 合作开发申请专利（`CnLaw/Semantics/CivilCommercial/Contracts/JointPatent.lean`）

[《民法典》第 860 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限合作开发完成的发明创造，名册须完整去重。每人一项意思表示，默认放弃路径只处理一人声明放弃。另约按申请和转让分别核实。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 默认共有，一人放弃时其余单独或共同申请，已确认的反对阻止申请 | `file` | `single_waiver`、`objection_blocks`、`three_party_example` |
| 人数不足、个人表态冲突及缺证分流 | `Position` | `bad_roster`、`conflict_separate`、`missing_position` |
| 放弃方免费实施须核实该路径下申请人已获专利；转让共有申请权另查其他合作方同等条件优先受让 | `freeUse`、`priority` | `free_use_iff`、`grant_missing`、`priority_iff` |

## 技术秘密成果使用和转让（`CnLaw/Semantics/CivilCommercial/Contracts/DevelopmentSecret.lean`）

[《民法典》第 861、510 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限委托或合作开发已完成的技术秘密成果。约定及补充确定的内容按行为核实，不计算收益分配。交付前对外转让禁限单独先查，同一技术方案已获专利仅退出默认授权判断。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 仅委托开发的研究开发人向第三人转让受交付时点限制 | `deliveryBar` | `prior_delivery_bar`、`delivery_pending`、`use_independent`、`other_actors` |
| 无交付限制时先看约定及第 510 条补充结果，仍无法确定方核对同方案授权状态 | `assess` | `terms_priority`、`default_iff`、`patent_boundary`、`transfer_example` |

## 技术咨询和服务的新成果与工作费用（`CnLaw/Semantics/CivilCommercial/Contracts/ConsultingOutcome.lean`）

[《民法典》第 885、886 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限合同履行中新技术成果及受托人正常开展工作所需费用。由外部核实完成主体、使用的资料和条件及另约效力，费用按分计。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 成果另约优先，分别核验受托人利用委托人技术资料和工作条件、委托人利用受托人工作成果 | `ownership` | `terms_priority`、`provider_iff`、`client_iff`、`joint_separate`、`missing_evidence` |
| 正常费用无约定或约定不明确时受托人负担，约定情况未知待核，费用与归属独立 | `costs`、`assess` | `normal_costs`、`normality_boundary`、`cost_terms_independent`、`creator_independent`、`consulting_example` |
