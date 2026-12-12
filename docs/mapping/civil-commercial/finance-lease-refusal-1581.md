## 民法典第740条：融资租赁拒收与独立通知（`CnLaw/Semantics/CivilCommercial/Contracts/FinanceLeaseRefusal.lean`）

法源：2021年1月1日起施行的《中华人民共和国民法典》第740条；[官方文本](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)与[仓库语料](../../../corpus/civil_code_contracts.md#L987-L993)逐字一致。作用域：已核定的融资租赁关系及相应适用版本。本项仅正面规则核验，无 `SEMANTIC_FAULTS` 或修法建议。

| 原文位置 / 核验目标 | 模型 | 公开定理 |
|---|---|---|
| 第1款前段：出卖人违反向承租人交付标的物的义务 | `sellerDeliveryBreach`, `requireFact`, `refusalRight` | `art740_right_iff`, `art740_breach_gates_both_routes` |
| 第1款第（一）项：标的物严重不符合约定，无附加催告要求 | `seriousNonconformity` | `art740_serious_sufficient`, `art740_serious_examples` |
| 第1款第（二）项：未按约交付＋任一主体催告后合理期限内仍未交付 | `delayGround`, `afterDemand`, `lesseeDemand`, `lessorDemand` | `art740_either_demander_sufficient`, `art740_agreed_delivery_blocks_delay`, `art740_demanders_symmetric`, `art740_lessee_demand_example`, `art740_lessor_demand_example` |
| 各催告与截止点成对；截止点未过；期限内、期限后交付 | `Demand`, `elapsedNonDelivery` | `art740_window_not_expired`, `art740_no_delivery_after_window`, `art740_timely_delivery_blocks_delay`, `art740_late_delivery_preserves_window_failure`, `art740_window_examples` |
| 无催告、缺证、冲突、待评价独立保留 | `Evidence`, `Check` | `art740_no_demand`, `art740_demand_unresolved`, `art740_deadline_unresolved`, `art740_delivery_unresolved`, `art740_window_invalid`, `art740_future_delivery_conflicts`, `art740_evidence_examples` |
| 第2款：实际拒收触发向出租人的及时通知义务 | `NoticeInput`, `noticeDuty`, `noticeCompliance` | `art740_notice_duty_iff`, `art740_notice_satisfied_iff`, `art740_notice_violated_iff`, `art740_no_actual_refusal`, `art740_actual_refusal_unresolved`, `art740_notification_unresolved`, `art740_timeliness_unresolved`, `art740_notification_examples` |
| 尚未通知时，及时通知机会未过、已过及未决分离 | `timelyOpportunityExpired`, `NoticeCompliance.pending` | `art740_no_notice_still_timely`, `art740_no_notice_expired`, `art740_notice_window_unresolved` |
| 通知不创设/消灭拒收资格，资格不反向消灭通知义务 | `assess` 的独立分量 | `art740_refusal_independent_of_notice`, `art740_notice_independent_of_right`, `art740_absent_notice_does_not_remove_right` |
| 逻辑组合完整性与非空见证（模型证明，非新增法条） | `requireFact`, `eitherRoute` | `require_established_iff`, `either_established_iff`, `either_commutes`, `art740_nonempty_witnesses` |

**输入与边界。** `known none` 是已经核实的无催告或截至查询点未交付，`missing` 才是缺证；事实冲突为 `conflict`，尚待外部评价为 `reserved`。前提未成立时不借下游事实补足；汇总支持任一已成立路径，另一分项仍保留未决结果。合理截止点使用包含端点的窗口，不内置日数。当前模型对单次相关交付履行和每主体一项相关催告作核验；复杂多次催告应由调用者分别提交并核对案件一致性，不能跨记录拼接。尚未通知不自动构成违反及时通知义务；须另核定及时通知机会已过。已通知时核对该通知的及时性，尚未通知时核对机会是否已过，两字段不跨分支借用。严重性、催告效力、合理期限、及时性与通知机会、适用版本及后续受领或弃权均由外部认定。无金额字段，不推定解除、停租或损害赔偿。
