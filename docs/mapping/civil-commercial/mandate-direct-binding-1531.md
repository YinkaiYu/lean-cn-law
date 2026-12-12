---

## 《民法典》第925条：受托人自己名义订约的直接约束与例外（#1531）

模块：[MandateDirectBinding.lean](../../../CnLaw/Semantics/CivilCommercial/Contracts/MandateDirectBinding.lean)。依据[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)及[库内第925条](../../../corpus/civil_code_contracts.md#L1545)，2020年5月28日通过、2021年1月1日起施行。对照条号后的排版空白后，正文及标点逐字一致；条文 UTF-8 SHA-256（含条号，条号后一个空格，无尾换行）为 `1ed5059e81779b3f63c6f29b95ebdc97e52acd545fd2cf4de9f06d8fee768e74`。本专题是规则核验，不登记立法缺陷或修法建议。

> 第九百二十五条 受托人以自己的名义，在委托人的授权范围内与第三人订立的合同，第三人在订立合同时知道受托人与委托人之间的代理关系的，该合同直接约束委托人和第三人；但是，有确切证据证明该合同只约束受托人和第三人的除外。

适用前提是已经核实委托关系及所涉合同的订立。本模型仅回答第925条的约束对象分流，不自行确认合同成立或效力。`Evidence` 的 `established`、`refuted`、`missing`、`conflict`、`requiresAssessment` 分别为命题已确认、已否定、材料缺失、相反事实认定冲突、材料已有但证明力或法律评价待人工处理。缺证、冲突和裁量评价不会相互替代。

| 条文及核验目的 | 输入或函数 | 全称定理及边界证明 |
|---|---|---|
| 自己名义、授权范围内、订约时知道代理关系三个独立要件 | `Case`, `coreReady` | `coreReady_iff`, `direct_binding_requires_all_three` |
| 主规则与确切证据例外的精确条件、互斥 | `evaluate`, `exceptionOutcome` | `direct_binding_iff`, `exclusive_exception_iff`, `direct_and_exception_exclusive` |
| 非自己名义、授权外、订约时不知情及任一要件未确认 | `ownName`, `withinAuthority`, `knowledgeAtConclusion` | `core_unready_no_binding`, `not_own_name_no_binding`, `outside_authority_no_binding`, `not_known_at_conclusion_no_binding`, `unestablished_core_no_binding` |
| 例外缺证、冲突及待评价，不推定成立或不存在 | `exclusiveException`, `unresolved` | `unresolved_exception_no_binding`, `missing_exception_pending`, `conflicting_exception_pending`, `unassessed_exception_pending` |
| 主规则的冲突、已否定、缺证、待评价分流 | `coreHas` | `core_conflict_reported`, `refuted_core_outside`, `missing_core_pending`, `unassessed_core_pending` |
| 事后记录不回填订约时知情；明确事后才知道与只有事后记录分开 | `laterKnowledgeRecorded` | `later_knowledge_irrelevant`, `only_later_known_outside`, `later_record_alone_pending` |
| 所有未决项目完整保留，包括已排除本条时的例外问题 | `review`, `reviewIssues` | `review_issues_exact`, `unresolved_exception_retained`, `mixed_review_preserves_diagnostics` |
| 正常、异常分支均有可构造见证 | `readyCase` | `ready_cases_all_exception_states`, `authority_outside_case`, `other_name_case`, `all_outcomes_inhabited`, `core_review_boundaries` |

### 验收对照

下表未改变的主规则事实均为已确认。前五行仅切换例外状态；所有算例同时保存在 Lean 中并由 `Main.lean` 演示主要分支。

| 变化 | 结果 |
|---|---|
| 例外经核验不成立 | 直接约束委托人与第三人 |
| 确切证据证明合同只约束受托人与第三人 | 进入该例外 |
| 例外材料缺失 | 缺证待核，两个确定结论均不输出 |
| 例外存在事实冲突 | 事实冲突待核 |
| 例外证明力尚待人工评价 | 待人工评价 |
| 授权外，例外取任意状态 | 不由第925条确认约束对象；保留未决例外项目 |
| 非自己名义订约，例外取任意状态 | 不由第925条确认约束对象 |
| 明确事后才知道，即订约时已核定不知情 | 不由第925条确认约束对象 |
| 只有事后知道的材料，订约时仍缺证 | 缺证待核；事后记录不能倒推订约时知道或不知道 |
| 自己名义缺证、授权事实冲突、订约时知情待评价，分别单独切换 | 分别为缺证、事实冲突、待人工评价 |
| 非自己名义已确认；授权待评价且例外缺证 | 主结论为不由第925条确认；诊断同时保留授权待评价及例外缺证 |

**证据与范围边界：**`exclusiveException.established` 专指已认定有确切证据证明合同**只**约束受托人与第三人；自己名义签字、单方主张或一般材料不能自动填入此值。`.refuted` 是完成核验后例外不成立的输入状态，不是“未提供例外证据”，也不创设委托人须反向举证排除一切例外的实体法义务。确切性、授权范围及知情证据的评价均由外部查明。

`evaluate` 先检查主规则要件；齐备时再检查例外；否则以主规则冲突、已否定要件、缺证、待评价的顺序报告一个主结果。这个顺序是工作流，不是法定证据优先规则。`reviewIssues` 独立保留全部四项的未决问题，故一个主结果不代表其他材料已经核清。`laterKnowledgeRecorded=false` 仅表示没有录入事后知情记录，不表示事后不知情。

本模型不推断授权外合同无效、委托人永不受约束或受托人当然独负全部责任，不实现第926条披露、介入、选择，也不实现追认或表见代理。第925条本身无金额计算，故没有虚构金额字段；若将来连接价款上下文，金额仍须用整数分表达，不改变本条要件。
