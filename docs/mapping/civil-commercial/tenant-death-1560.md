---

## 承租人死亡后按原合同租赁房屋的主体资格（民法典第732条）

[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)与[合同编语料](../../../corpus/civil_code_contracts.md)第732条逐字核对，适用自2021年1月1日起施行的文本：

> 第七百三十二条 承租人在房屋租赁期限内死亡的，与其生前共同居住的人或者共同经营人可以按照原租赁合同租赁该房屋。

[模型及证明](../../../CnLaw/Semantics/CivilCommercial/Contracts/TenantDeath.lean) · [认领与验收 #1560](https://github.com/lean-cn-law/lean-cn-law/issues/1560)

| 条文或核验目的 | 字段、函数与结果 | 定理 |
|---|---|---|
| 房屋租赁，包括经营用途房屋 | `Facts.housing`；不是仅住宅用途 | `non_housing_refutes`、`permission_requires_statutory_facts` |
| 承租人在原房屋租赁期限内死亡 | `deathDuringTerm` 是外部核定结论；已否定、缺证、冲突分别记录 | `death_outside_term_refutes`、`unresolved_time_blocks_permission` |
| 生前共同居住或共同经营，两条独立路径 | `livedTogetherBeforeDeath`、`operatedTogetherBeforeDeath`、`eitherEvidence` | `co_resident_qualifies`、`co_operator_qualifies`、`eligibility_established_iff` |
| 仅亲属身份不能替代共同关系；非亲属也不被排除 | `kinship` 仅保留为对照信息，不进入资格或本条诊断 | `kinship_irrelevant`、`neither_relationship_refutes` |
| 两路关系均未确认时，不得生成肯定资格 | `refuted` 必须是已核定不满足，不能由没有材料推定 | `unresolved_relationships_block_permission`、`eligibility_refuted_iff` |
| 证据合取、析取的完整四态分支 | `established`、`refuted`、`missing`、`conflicting` | `either_*_iff`、`both_*_iff`（各四条） |
| 资格结果与证据状态逐一对应 | `mayLeaseOnOriginalContract`、`noEligibilityUnder732`、`needsEvidence`、`conflictingEvidence` | `permission_iff`、`no_eligibility_iff`、`needs_evidence_iff`、`conflicting_evidence_iff` |
| 缺证与冲突清单完整保留，时间与关系分列 | `missingFacts`、`conflictingFacts`；每一项对应一个具体事实字段 | `diagnostic_membership_iff`、`time_and_relationship_missing_separately`、`independent_route_retains_conflict` |
| 按原合同租赁，不改原租期、原租金等载荷 | `Terms` 是调用方已确认的原合同；肯定结果原样返回 | `original_contract_preserved`、`contract_projection_preserved` |
| 多名主体逐一核验，不产生优先顺位或唯一承租人 | `assessPeople` 保留输入展示次序，不把次序解释为法律顺位 | `people_assessed_independently`、`multiple_people_no_selection` |
| 正常、否定、缺证、冲突分支都有非空见证 | 同住人、共同经营人、仅亲属、时间缺证、时间冲突；均对任意原合同成立 | `outcome_witnesses` |

**可复现验收：**原合同示例载荷为末日第300日、租金12345分（123.45元），两个数字仅为测试数据。房屋租期内死亡时，已核定的生前共同居住人和共同经营人分别取得按原合同租赁的资格，均无须亲属身份；仅有亲属身份且两种共同关系均已否定的，没有本条资格。死亡已核定在租期外时没有本条资格；死亡与租期关系缺证、关系缺证分别列出相应字段。两种共同关系均缺证的亲属仍待补证，不能被当作“关系均已否定”。时间冲突或没有其他已确认路径的关系冲突列为事实冲突。两种关系都成立仍只生成一个原合同资格；两个人分别满足两路时各自核验，不选出赢家。

**证据路由与裁量边界：**已确认的一条独立关系路径足够，另一条缺证或冲突不额外增加法定条件，但其问题清单仍保留。已否定的必要条件可决定本条资格不成立；其他缺证或冲突仍在清单中。没有决定性肯定或否定时，冲突优先于缺证显示。这是明确公开的诊断策略，不是证据采信规则、举证责任分配或司法裁量标准。原合同的存在、适用状态、期限、死亡事实与关系事实均须外部核定；不从未经认定的日期自行推算“租期内”，也不创设统一同住年限、房东另行同意或亲属顺位。第732条本身不计算金额，示例仅用整数分携带原租金，任意载荷投影均保持不变。

**结论边界：**“可以”只建模主体资格，不证明已经选择承租或实际承租手续已经完成。多人协调、实际行使、续租、原租期届满后其他法律依据均须另查；本条否定结果也不排除其他法律依据。本专题是规则核验，不认定 `legislativeDefect`，也不把事实未明等同于 `interpretiveGap` 或把留待个案认定的事项误报为立法漏洞。
