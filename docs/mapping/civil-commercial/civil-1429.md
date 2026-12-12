## 租赁物毁损、灭失（`CnLaw/Semantics/CivilCommercial/Contracts/LeaseCasualty.lean`）

[《民法典》第 729 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行），见[合同编语料](../../../corpus/civil_code_contracts.md)。仅在租赁关系和本条适用范围已确认时使用。输入分别记录毁损或灭失、致损事由能否归责于承租人，以及该事件是否导致合同目的不能实现。

| 规则与核验范围 | 模型 | 定理 |
| --- | --- | --- |
| 第一句的减租或不支付租金请求资格，不计算比例 | `rentRequest` | `rent_iff`、`rent_independent_of_purpose` |
| 第二句的解除条件，限不可归责已确认的肯定筛查 | `termination` | `termination_iff`、`purpose_switch`、`partial_and_total_examples` |
| 事件缺证、未发生、目的因果不明或目的仍可实现 | `assess` | `missing_event`、`intact_excludes_both`、`missing_purpose`、`purpose_preserved` |
| 归责缺证、争议或已认定可归责时分别核验两项请求 | `Finding.review` | `unresolved_cause`、`attributable_review` |

第二句未重述第一句的归责限定。对目的已落空但归责缺证、有争议或可归责于承租人的情形，解除问题留待法律复核。`termination_iff` 仅刻画模型肯定输出，不推导法定解除权必须以租金请求权为前提。
