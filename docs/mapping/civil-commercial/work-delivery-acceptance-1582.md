## 《民法典》第780条：承揽成果交付、随附资料与验收（#1582）

**法源和版本。** [广东省通信管理局公布的《中华人民共和国民法典》](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)第780条与 [corpus/civil_code_contracts.md](../../../corpus/civil_code_contracts.md#L1113) 逐字一致，适用自2021年1月1日起施行的文本：“承揽人完成工作的，应当向定作人交付工作成果，并提交必要的技术资料和有关质量证明。定作人应当验收该工作成果。”本项是现行规则核验，不新增立法瑕疵、解释空白或修法建议。

[模型](../../../CnLaw/Semantics/CivilCommercial/Contracts/WorkDeliveryAcceptance.lean)的命名空间为 `CnLaw.Semantics.WorkDeliveryAcceptance`。`scope` 是外部已核定的时际、承揽合同和本次履行范围；限没有第783条留置/拒绝交付等其他规则阻却本次履行的单项核验。范围未查明或冲突分别保留，不从本模块推定其他抗辩成立或不成立。`Fact.no` 表示已查明否定事实，`missing` 表示缺证，`conflict` 表示证据冲突；技术资料是否必要、质量证明是否有关使用 `Need`，另有 `awaitingAssessment` 保留人工定性。`notRequired` 必须来自已核定的资料范围，不是缺证时的默认值。

| 第780条对应内容 | 模型与结果 | 定理与非空算例 |
|---|---|---|
| 完成工作后承担本条义务 | `activation`；范围、完成、缺证、冲突分别返回 | `activation_iff`、`before_completion`、`unknown_completion`、`scope_boundaries` |
| 交付工作成果 | `resultDelivery` 独立检查实际交付事实 | `delivery_performed_iff`、`delivered_without_quality` |
| 提交必要技术资料 | `technicalNeed` 与 `technicalSubmitted` 分开核验 | `technical_performed_iff`、`unnecessary_document`、`unresolved_need` |
| 提交有关质量证明 | `qualityNeed` 与 `qualitySubmitted` 分开核验 | `quality_performed_iff`、`quality_evidence_distinguished` |
| 缺项不得被其他项目覆盖 | 不将“已交成果”折叠为全部交付完成；原始事实全部保留 | `quality_isolated`、`technical_isolated`、`evidence_preserved`、`required_check`、`performance_boundaries` |
| 定作人应当验收工作成果 | 规范义务 `acceptanceDuty`、已实施验收 `acceptance`、实际机会 `acceptanceOpportunity` 各自保留 | `acceptance_duty_iff`、`acceptance_performed_iff`、`acceptance_independent_of_submissions`、`opportunity_preserved` |
| 验收不免除随附资料义务 | 验收状态不改变三项承揽人履行结果 | `acceptance_does_not_discharge_documents` |
| 前提可满足，正常和异常有具体实例 | `ordinary` 为完整输入；已交成果且已验收仍可缺质量证明 | `nonempty_witnesses`、`delivery_and_documents_examples`、`missing_conflict_assessment_examples`、`completion_and_acceptance_examples` |

**验收例。** 工作完成、两类资料均经认定需要时，成果和技术资料均已交付而质量证明已查明未提交，三个结果为 `(performed, performed, notPerformed)`。即使定作人已经验收，质量证明缺项仍在；若只是质量证明提交事实缺证，第三项改为 `missing qualitySubmission`，有矛盾证据则为 `conflict qualitySubmission`。质量证明的相关性尚待人工核定时为 `awaitingAssessment qualityScope`，即使已有提交记录也不把相关性当作已核定。技术资料相同规则，且不影响其余两项。

**解释边界。** `acceptance` 中的 `performed` 只指已经实施验收，不表示质量合格；`notPerformed` 只指已经查明尚未实施，不自动认定逾期或违约。未交付或未具备验收机会时，规范义务与机会仍分别显示，不推定定作人承担责任。不设固定验收日数，不从验收沉默推定合格，不计算质量责任或报酬。第781条质量救济、第782条报酬到期和 [#1388](https://github.com/lean-cn-law/lean-cn-law/issues/1388) 全部在范围外；本模块没有金额运算或报酬输出，不能用交付、资料齐备、验收作为付款结论。确需连接金额模块时应沿用整数分，缺证不能作零。 [认领 #1582](https://github.com/lean-cn-law/lean-cn-law/issues/1582)
