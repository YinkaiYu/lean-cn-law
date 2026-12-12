---

## 法源与范围

- 《中华人民共和国民法典》第958、959条，自2021年1月1日起施行。
- [官方全文（天津市通信管理局）](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)
- 仓库语料：`corpus/civil_code_contracts.md`
- 模块：`CnLaw.Semantics.CivilCommercial.Contracts.CommissionSettlement`
- 命名空间：`CnLaw.Semantics.CommissionSettlement`

第958条分为两款，第959条为同一自然段中的两句。

## 事实与判定

`Facts` 仅接受已核实且相互一致的事实。布尔值 `false` 表示事实已核定为否，不表示缺证。事实缺失、矛盾或约定效力不明时，应先补证或审查。

`Completion` 的 `.none`、`.partDone`、`.full` 分别表示未完成、部分完成、全部完成。

- 第958条第一款：行纪人与第三人订立合同后，行纪人直接享有该合同权利、承担该合同义务。不排除委托人依据其他规范享有的权利。
- 第958条第二款：订约、第三人不履行、委托人受损及因果关系均成立时，触发法定赔偿规则。有相关另约时转入约定审查，不直接认定免责。
- 第959条第一句：部分或全部完成委托事务均产生支付相应报酬的义务，不推定报酬金额、比例或付款期限。
- 第959条第二句：已独立核定报酬逾期未支付，且对象为委托物时，进入特别留置规则。有相关另约时转入约定审查。

`compensationAgreement` 与 `lienAgreement` 分别表示赔偿规则与留置规则的相关另约，两者独立。

`Outcome.notTriggered` 表示本模型所对应的规则未触发；`statutoryDefault` 表示法定默认规则触发，在留置分支仅表示特别条件满足；`reviewAgreement` 表示须审查相关约定。

报酬义务与到期事实分别判断，不从完成程度推定逾期，也不从逾期反推完成程度。

## 定理映射

| 法条 | 定理名 | 证明内容与边界 |
| --- | --- | --- |
| 958第一款 | `direct_rights_and_duties_iff` | 直接权利、直接义务分别等价于已订约，不判断具体合同内容。 |
| 958第二款 | `compensation_basis_iff` | 四项赔偿基础事实须同时成立。 |
| 958第二款 | `compensation_default_iff` | 赔偿基础成立且无相关另约，触发法定默认赔偿。 |
| 958第二款 | `compensation_review_iff` | 赔偿基础成立且有相关另约，转入约定审查。 |
| 958第二款 | `compensation_not_triggered_iff` | 赔偿基础不成立时本规则不触发。 |
| 958第二款 | `no_damage_no_compensation` | 无损害不触发本赔偿规则。 |
| 958第二款 | `no_causation_no_compensation` | 无因果关系不触发本赔偿规则。 |
| 959第一句 | `remuneration_duty_iff` | 部分或全部完成触发相应报酬义务，不定金额或期限。 |
| 959第一句 | `no_completion_no_remuneration` | 未完成不触发本句报酬义务。 |
| 959第二句 | `lien_basis_iff` | 报酬逾期、未支付及对象为委托物三条件并存。 |
| 959第二句 | `lien_default_iff` | 三条件成立且无相关另约，特别留置条件满足。 |
| 959第二句 | `lien_review_iff` | 三条件成立且有相关另约，转入约定审查。 |
| 959第二句 | `lien_not_triggered_iff` | 特别条件不齐备时本规则不触发。 |
| 959第二句 | `not_overdue_no_special_lien` | 未逾期不触发特别留置规则。 |
| 959第二句 | `paid_no_special_lien` | 无未付报酬不触发特别留置规则。 |
| 959第二句 | `other_property_no_special_lien` | 非委托物不满足特别留置条件。 |
| 958–959 | `compensation_agreement_independent` | 单独改变赔偿另约不影响直接权义、报酬和留置判定。 |
| 958–959 | `lien_agreement_independent` | 单独改变留置另约不影响直接权义、赔偿和报酬判定。 |
| 958–959 | `positive_witness` | 具体正例验证直接权义、法定赔偿、报酬义务及特别留置条件，避免空真。 |
| 958–959 | `agreement_witness` | 分别及同时设置两种另约，验证各自独立的约定审查结果。 |
| 958–959 | `negative_witness` | 验证未订约、无不履行、无损害、无因果、未完成、全部完成、未逾期、已支付及非委托物的边界。 |

## 排除与边界

不计算报酬金额或赔偿数额，不判断约定效力及具体法律后果，不将特别条件满足等同于完整留置权成立或可实现。

留置权的一般要件（包括合法占有）、限制、实现程序及优先顺位不在本模块内。不触发本模型规则不等于排除其他法律依据。

排除第955条的价格偏离与差额补偿、第957条的提存。

## 验证命令

`lake env lean CnLaw/Semantics/CivilCommercial/Contracts/CommissionSettlement.lean`
