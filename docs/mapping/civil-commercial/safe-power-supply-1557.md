---

## 《民法典》第651条安全供电与致损因果（`CnLaw/Semantics/CivilCommercial/Contracts/SafePowerSupply.lean`）

关联 [#1557](https://github.com/lean-cn-law/lean-cn-law/issues/1557)。法源为 [广东省通信管理局公布的《民法典》全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) 第651条，2020年5月28日通过、2021年1月1日起施行；2026年12月12日与 `corpus/civil_code_contracts.md` 第707行逐字核对一致。语料 SHA-256：`364c933616570b699df229b796c8f6aa85d89587c9963d4c97fba6b80aa97363`。

> 第六百五十一条 供电人应当按照国家规定的供电质量标准和约定安全供电。供电人未按照国家规定的供电质量标准和约定安全供电，造成用电人损失的，应当承担赔偿责任。

本专题为现行规则核验，30条公开定理全部登记公理审计；不新增 `SEMANTIC_FAULTS` 或修法建议。

| 法条层次或建模边界 | 可执行符号 | 定理映射 |
|---|---|---|
| 国家质量要求与有效约定同时适用；合规、违反、缺证、冲突四态 | `QualityFinding`, `combineQuality` | `quality_compliant_iff`, `quality_violated_iff`, `quality_conflict_iff`, `quality_missing_iff` |
| 无额外约定仍须遵守国家要求；一侧明确违反不被另一侧合规或缺证覆盖 | `AgreementFinding`, `agreementQuality`, `combineQuality` | `no_agreement_preserves_national`, `quality_symmetric`, `established_breach_survives_other_missing`, `independent_requirements_cases` |
| 安全供电义务履行与损害后果分层 | `supplyStatus` | `supply_status_independent_of_damage` |
| 违反、致损因果与已核定正额损失构成责任成立及金额提取的充要条件 | `evalLiability`, `evaluate`, `assessedLossFen` | `assessed_duty_iff`, `evaluate_assessed_duty_iff`, `assessed_loss_projection_iff` |
| 任意正整数分值下仅切换因果；无因果、因果缺证、违反事实缺证分别处理 | `CausationFinding`, `evalLiability` | `causation_switch_all_positive`, `unrelated_not_triggered`, `missing_causation_pending`, `missing_quality_pending` |
| 责任成立后金额仍可能缺证或待裁量，保留不同状态，不填零 | `LossFinding`, `LiabilityOutcome` | `unresolved_loss_preserved`, `missing_loss_duty_iff`, `awaiting_assessment_duty_iff`, `unresolved_amount_not_defaulted`, `evidence_assessment_and_zero_distinct` |
| 明示冲突、合规却称违反致损、零金钱损失却称造成该损失；已知零损失未肯定致损 | `evalLiability` | `explicit_conflict_preserved`, `compliant_causal_claim_conflicts`, `zero_causal_loss_conflicts`, `zero_loss_not_triggered` |
| 固定800元验收与正常、异常边界；四类结论和每一正整数金额均有见证 | `fixedLossCase`, `evaluate` | `fixed_800_causation_cases`, `quality_acceptance_cases`, `zero_one_and_unresolved_cases`, `all_outcomes_inhabited`, `every_positive_amount_inhabited` |

**外部核定与输出含义。** 国家供电质量标准的适用版本、技术阈值及测量事实、合同约定的效力与范围、违反及因果认定均由外部输入。`noAdditionalTerms` 表示已核实没有额外适用约定，与约定缺证不同。任何明示冲突优先复核；无冲突时，明确不成立的要件足以得出本条不触发，即使另一要件缺证，原始输入和供电履行状态仍保留。`linked` 表示违反行为已被认定造成了本次金钱损失，所以金额未决不妨碍责任成立。零金额与肯定造成该项金钱损失同时输入时，属于本模型事实不一致，不评价其他非金钱损害。

**金额和范围。** 金额采用 `Nat` 整数分。`compensationDuty (.assessed 80000)` 表示本条责任已成立且本次损失已核定为800元，**不等于法院最终判赔800元或已经支付**；损失仅部分归因时，应输入经外部核定的相应损失部分。`assessedLossFen` 仅提取该核定损失；`none` 不是零元，须连同责任状态读取。第584条可预见性、第591条减损、第592条过失相抵、其他抗辩和实际履行另行处理。本专题排除第652、653条中断通知、抢修（#1386）。`notTriggered` 仅为第651条局部否定结论，不是全面免责；本模型不作立法缺陷认定。
