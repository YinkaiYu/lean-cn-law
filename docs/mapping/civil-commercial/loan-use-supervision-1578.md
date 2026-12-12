## 《民法典》第672条：约定监督权限、资料范围与逐期报送（`CnLaw/Semantics/CivilCommercial/Contracts/LoanUseSupervision.lean`）

法源：`corpus/civil_code_contracts.md`第777行，2021年1月1日起施行；2026年12月12日与[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)逐字核对。语料SHA-256为`364c933616570b699df229b796c8f6aa85d89587c9963d4c97fba6b80aa97363`。第672条仅作正面核验，40条公开定理均纳入实时清单与公理审计。

| 法条及核验目的 | 模型 | 公开定理 |
|---|---|---|
| 第一句：按照约定检查、监督借款使用 | `AccessKey`, `reviewAccess` | `access_allowed_iff`, `access_no_agreement`, `each_agreed_access_permitted`, `inspection_does_not_grant_supervision`, `supervision_does_not_grant_inspection`, `unrelated_use_not_authorized` |
| 第一句：约定与用途关联缺证、冲突或待核 | `Evidence`, `ScopeResult` | `access_unknown_states`, `loan_use_unknown_states` |
| 第二句：有关报表或其他资料的约定范围；类别和标识不混同 | `Material`, `Requirement.includes`, `reviewMaterial` | `material_scope_iff`, `material_unknown_and_absent`, `material_categories_distinct`, `access_and_material_boundaries` |
| 第二句：依约任选或并交；非空要求和额外资料 | `Requirement.metBy` | `alternatives_are_disjunctive`, `joint_requirement_needs_both`, `requirement_not_vacuous`, `agreed_item_with_extras_satisfies`, `alternative_and_joint_examples` |
| 第二句：截至约定时点的累积提供，按时与迟延 | `providedBy`, `classifyPeriod` | `on_time_iff`, `late_iff`, `single_provision_deadline_boundary`, `nonempty_on_time_and_late_witnesses`, `accumulated_delivery_and_later_extras` |
| 第二句：截止前待履行、截止后未提供/内容不全、零时点 | `PeriodResult` | `empty_before_deadline_pending`, `empty_after_deadline_unprovided`, `incomplete_after_deadline`, `deadline_and_zero_boundaries` |
| 第二句：无报送约定与约定、截止日、核验日、提供记录的未决状态 | `PeriodFacts`, `reviewPeriodFacts`, `reviewPeriod` | `no_agreed_report_duty`, `report_agreement_unknown_states`, `provision_unknown_states`, `deadline_unknown_states`, `assessment_time_unknown_states`, `missing_is_not_proven_nonprovision` |
| 第二句：错误资料与未来已提供记录 | `hasFutureProvision`, `classifyPeriod` | `future_provision_is_conflict`, `wrong_content_and_future_provision` |
| 每季约定验收：按时、按时、迟延、缺证四期完整保留 | `Quarterly`, `reviewQuarters`, `quarterRows` | `four_quarter_acceptance`, `fourth_period_keeps_first_three`, `all_quarters_retained` |
| 两句各依约核验，权限与报送不相互推定 | `assess` | `access_independent_of_reporting`, `reporting_independent_of_access` |

**输入与结论边界：**条文未规定统一季度天数。`either`仅在已查明约定可任选时使用；`both`仅承载另行查明的并交约定。`known none`是查明无本项约定，并非缺证；`known []`是查明完整空提供记录，并非尚未取得记录。依约提供完成时间、材料内容与期间对应、合同效力及适用前提由外部核定。缺证、事实冲突与解释/裁量待核独立编码；同一期多种未决事实按冲突、缺证、解释待核顺序返回，原始输入仍完整保留。缺证期不影响其他期。此模型不产生第673条救济，不作立法缺陷认定，无金额计算。


`agreed_completion_basis_examples`分别核验发送即完成、收讫才完成及完成标准待核：第365日截止、365日发送、366日收讫，前两种约定分别输出按时、迟延；标准未定保留待核。此处比较外部核定的约定事实，不设置法定完成方式默认值。
