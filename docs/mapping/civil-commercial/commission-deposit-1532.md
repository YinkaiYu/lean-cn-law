---

## 《民法典》第957条：行纪委托物两路提存资格（#1532）

[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2020年5月28日通过，2021年1月1日起施行）与 `corpus/civil_code_contracts.md` 第957条两款逐字核对。模型为 [`CommissionDeposit.lean`](../../../CnLaw/Semantics/CivilCommercial/Contracts/CommissionDeposit.lean)，25条公开定理逐一登记公理审计；仅作现行规则核验，不新增缺陷登记或修法建议。

> 第九百五十七条 行纪人按照约定买入委托物，委托人应当及时受领。经行纪人催告，委托人无正当理由拒绝受领的，行纪人依法可以提存委托物。
>
> 委托物不能卖出或者委托人撤回出卖，经行纪人催告，委托人不取回或者不处分该物的，行纪人依法可以提存委托物。

| 条款与核验问题 | 输入或函数 | 全称证明与非空见证 |
| --- | --- | --- |
| 第一款：依约买入、相关催告后的当前拒领、无正当理由缺一不可 | `PurchaseFacts`, `purchaseFinding`, `assess` | `purchase_eligible_iff`, `purchase_nonconforming`, `purchase_without_demand`, `purchase_no_current_refusal`, `purchase_justified` |
| 第一款：理由缺证不等于无理由；催告证据、事实冲突及法律评价分开 | `Finding`, `qualifyingDemand`, `justifiedRefusal` | `purchase_reason_status`, `purchase_demand_status` |
| 第二款：不能卖出或撤回出卖，任一已证实事由即可，两者也可并存 | `SaleFacts`, `either` | `sale_eligible_iff`, `sale_either_ground_suffices`, `sale_no_ground`, `sale_unsettled_ground` |
| 第二款：无相关催告、已取回、已妥善处分均排除本路径当前资格 | `qualifyingDemand`, `takenBack`, `properlyDisposed` | `sale_without_demand`, `sale_taken_back`, `sale_properly_disposed`, `sale_demand_status`, `sale_handling_status` |
| 两路仅判断可依法提存，不认定已提存、视为交付或债务消灭 | `Qualification`, `Assessment` | `effects_remain_unassessed`, `eligibility_without_effect_findings` |
| 两款三种正向场景都可实际满足 | `purchaseWitness`, `cannotSellWitness`, `withdrawnWitness` | `all_routes_inhabited` |

**第二款的处理方式。** 原文“不取回或者不处分”保持原样引用。这里将取回与妥善处分作为处理同一委托物的替代方式；已完成其中任一方式便不再将该物视为仍待处理。实现要求当前既未取回、也未妥善处分，防止把“已取回但没有另行处分”或“已妥善处分但没有取回”误判为可继续提存，并未要求委托人同时完成两种处理。`properlyDisposed` 指已核定足以解决该物处理义务的处分；单纯口头承诺、无效指示或仍有争议的处分不得直接填为 `confirmed`。该限定对应本议题“已妥处”的验收边界。[江苏法院网王睿冰2013年释义](https://www.jsfy.gov.cn/article/55623.html)对旧《合同法》第420条相同句式的说明可作背景佐证，**不是司法解释或独立有拘束力法源**，本模块不据其增加固定期限。

**证据与认定边界。** `Finding.confirmed/refuted/missing/conflicting/reserved` 分别表示肯定、否定、缺证、同一命题同一时点的证据冲突，以及材料已有但法律评价待核。只有外部核定“理由不成立”才能输入 `justifiedRefusal = refuted`。`qualifyingDemand = confirmed` 要求行纪人对同一物的本次受领或取回/处分已作有效催告，而且当前不履行属于该催告之后应处理而未处理的状态；仅曾发通知、只有催告前拒领、尚未届可评价时点均不满足，先后顺序缺证用 `missing`，适当性待评价用 `reserved`。没有内置统一天数。

`both` 在有已证实否定要件时直接排除本路径；没有确定阻断时，相关未决要件依次保留冲突、缺证、认定待核。`either` 在一个独立事由已经成立时，不因另一事由未知而撤销已充分成立的前提。这是资格判定的关联性规则，输入记录仍须保留；输出不是完整证据台账，也不自动识别原始材料的矛盾。相同输入项的冲突须由输入者明确标记，先拒领后已经妥处则应更新当前事实，不应误记为冲突。第二款的结构没有第一款的“正当理由”字段，不机械增设该要件。

**适用范围。** 行纪关系、该版本适用、同一委托物及同一判断时点由外部核实。`conditionsNotMet` 仅否定所选第957条路径；不排除第570条等其他依据。第955条买卖效力、第570—574条依法提存程序及后果、第557条债务终止另核，不把本条资格等同于这些事项。`Assessment` 的提存成立与债务消灭均为 `none`，含义为“本模块未作认定”，不是认定二者不存在。本条没有金额计算，未人为引入价值、费用或金额门槛。

[合成验收回放](../../../scripts/judgments/commission_deposit_1532.lean)覆盖40项资格组合及3项后果边界，明确不是裁判案例。三种正向见证以及无催告、正当理由、已取回、已处分、缺证、冲突、评价待核均有覆盖；一般性质由上述非空全称定理保证。
