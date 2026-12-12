## 买卖标的物的孳息（`CnLaw/Semantics/CivilCommercial/Contracts/SaleFruits.lean`）

[《民法典》第 630 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行），见 [合同编语料](../../../corpus/civil_code_contracts.md)。模型假设已核实孳息性质、批次互不重叠、交付的法律效力以及另约的效力和覆盖范围。顺序键只表达先后，同类孳息按整数单位计量。

| 规则或核验条件 | 模型 | 定理 |
| --- | --- | --- |
| 无另约时，交付前归出卖人，交付后归买受人 | `defaultDecision` | `default_seller_iff`、`default_buyer_iff`、`delivery_order_changes_allocation` |
| 数量及产生时间已知时，适用于该批的无条件另约优先，约定总量不符待核 | `decideBatch` | `agreement_priority`、`inconsistent_agreement_pending` |
| 同刻无法排序、缺交付证据或另约情况不明 | `PendingReason` | `default_coincident`、`missing_delivery`、`unknown_agreement` |
| 适用性待核或排除、批号重复、已知量守恒及未知量单列 | `assess` | `applicability_unknown`、`applicability_excluded`、`duplicate_ids_rejected`、`case_quantity_conserved`、`case_unknown_quantities_preserved`、`positive_case_witness` |
