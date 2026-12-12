### 《民法典》第 628 条：买卖价款支付时点与实际收取（#1577）

[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)与[合同编语料](../../../corpus/civil_code_contracts.md#L637)逐字核对，适用 2021 年 1 月 1 日起施行的文本（第 1260 条）。第 628 条原文：

> 买受人应当按照约定的时间支付价款。对支付时间没有约定或者约定不明确，依据本法第五百一十条的规定仍不能确定的，买受人应当在收到标的物或者提取标的物单证的同时支付。

模型为 [`SalePaymentTime.lean`](../../../CnLaw/Semantics/CivilCommercial/Contracts/SalePaymentTime.lean)，命名空间 `CnLaw.Semantics.SalePaymentTime`。仅处理已确认适用本条的一笔价款的付款时点；`Nat` 表示在同一尺度精确排序的时点，19、20、21 不是法定天数，不合并同日内的不同时刻。

`Evidence (Option Nat)` 区分已核定时间 `known (some t)`、已核查仍不能确定 `known none`、缺证 `missing`、材料冲突 `conflict`、待外部裁量或定性 `needsAssessment`。约定层的 `known none` 表示已查明没有约定或约定不明确；第 510 条层的 `known none` 须以[第 510 条](../../../corpus/civil_code_contracts.md#L209)规定的补充协议，以及不能达成补充协议后的相关条款或交易习惯均已核查为前提。未查证不得填作 `known none`。

| 法定要求或核验边界 | 可执行接口 | 全称证明与非空见证 |
|---|---|---|
| 约定优先；约定已确定时下位事实不改变付款时点 | `resolveTime`, `atTime` | `art628_agreement_priority` |
| 约定不能确定时采用第 510 条已经核定的时间 | `resolveTime` | `art628_article510_priority` |
| 仅在两层均已核查仍不能确定时进入实际收取路径 | `Decision.stage` | `art628_default_requires_both_checks` |
| 高位层缺证、冲突或待评价不得擅自回退 | `Evidence`, `Status` | `art628_agreement_unresolved_stops`, `art628_article510_unresolved_stops` |
| 收到标的物或提取标的物单证任一路径足够 | `receiptStatus`, `eitherReceipt` | `receiptStatus_reached_iff`, `eitherReceipt_reached_iff`, `art628_either_actual_receipt_suffices` |
| 已核实未收取、缺证、冲突及待评价分别报告 | `defaultReceipt` | `eitherReceipt_notReached_iff`, `eitherReceipt_unresolved_states`, `art628_receipt_absence_and_unresolved` |
| 发出信息不替代实际收取 | `goodsDispatched`, `documentsDispatched` | `art628_dispatch_is_not_receipt` |
| 全部已达时点路径的充要条件；等号与其后均已达时点 | `resolveTime` | `art628_reached_iff`, `atTime_reached_iff`, `atTime_notReached_iff`, `art628_exact_boundary`, `art628_reached_persists` |
| 整数分金额原样保留；未知金额不归零 | `assess`, `Assessment.priceFen` | `art628_price_evidence_preserved`, `art628_price_does_not_determine_time`, `art628_zero_one_and_unknown_price` |
| 约定、510 及默认路径均有任意时点与金额的可满足实例 | `receivedGoods` | `art628_nonempty_default`, `art628_nonempty_priority_paths` |

收取记录中的 `known none` 指已核实截至评估时点该途径尚未收取。`known (some t)` 为实际收取时间，可回看早于 t 的时点。任一已确认途径在评估时点前或同时发生即可支持“已达时点”；另一途径未决不否定这项充分证据。如果没有充分收取证据，报告顺序为冲突、待评价、缺证，只有两途径都已核实尚未收取才报告未到达。冲突是输入材料状态，不是立法矛盾。

#### 验收算例与边界

固定价格 800.00 元（80,000 分），由 `art628_acceptance_priority_and_receipt`、`art628_acceptance_unresolved` 核对：

| 输入与评估时点 | 输出 |
|---|---|
| 两层已核查仍不能确定；货物在 20 实际收到；分别在 19 / 20 / 21 评估 | 未到达 / 已到达 / 已到达 |
| 约定 30、第 510 条候选 25、货物在 20 收到；在 20 评估 | 按约定仍未到达 |
| 约定 30，货物在 40 才收到；在 30 评估 | 按约定已到达 |
| 无明确约定、第 510 条核定 25；在 20 / 25 评估 | 按第 510 条未到达 / 已到达 |
| 货物尚未收到，提取标的物单证在 20 实际收到；在 20 评估 | 默认路径已到达 |
| 两途径仅有发出信息，收取均缺证 | 缺证，不认定已到达或未到达 |
| 两途径均已核实尚未收取，即便已经发出 | 默认路径未到达 |
| 货物在 20 收到而单证缺证；在 19 / 20 评估 | 缺证 / 已到达 |
| 约定是否明确或第 510 条结果缺证，即便已收货 | 在相应高位层保留缺证 |
| 必要的约定或收取材料冲突 / 需外部评价 | 事实冲突 / 待评价 |
| 时点已到达但金额缺证 | 时点已到达、金额仍缺证 |

约定效力、收取主体和法律性质、单证是否确属提取标的物单证、争议证据采信与交易习惯均是外部输入。`needsAssessment` 保留需要裁量或定性的事实，不把它认定为规范空白。金额零分、一分、缺证、冲突和待评价均有全称规格；模型不计算应付余额，也不据“已达时点”认定已经支付或违约。第 627 条付款地点、分期给付、履行抗辩、风险转移和利息不在本认领范围。现行规则核验不新增缺陷登记或修法建议。
