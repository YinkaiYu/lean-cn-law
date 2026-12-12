## 打印遗嘱见证人的逐页签名与身份核验

[《民法典》第 1136、1140 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)与[最高人民法院继承编解释（一）第 24 条](https://www.court.gov.cn/zixun/xiangqing/282091.html)均自 2021 年 1 月 1 日施行。[PrintedWillWitnesses.lean](../../../CnLaw/Semantics/CivilCommercial/Succession/PrintedWillWitnesses.lean)假定已确定适用上述规则，同一身份编号在各页指向同一人。

| 核验内容 | 模型 | 定理 |
|---|---|---|
| 第 1140 条与解释第 24 条。继承人、受遗赠人的债权人、债务人及共同经营的合伙人均排除，保留其他已认定的利害关系 | `Witness.assessed` | `qualified_iff` |
| 在场名单中身份重复或混入遗嘱人时返回 `none`，需先核清名单。每页重复签名不增加人数，未在场者不计入 | `check` | `check_none_iff`、`identity_boundaries` |
| 第 1136 条。名单无冲突、页集非空、每页均有遗嘱人签名及年月日，且至少两名不同的合格在场者各自签遍每页，恰好对应 `some true` | `check`、`witnessedEveryPage` | `check_iff`、`empty_pages`、`incomplete_page` |
| 新检查通过必能通过原人数检查。反向不成立，甚至任意两页都有两名共同签名者，也可能只有一人签遍三页 | `toCounts`、`twoPages` | `implies_counts`、`same_counts_different_signers`、`pairwise_is_not_global` |

`some false` 表示名单无冲突但必要条件未满足。身份、在场见证、签名真伪及关系事实由外部核定。模型只检查日期要素是否齐全，不判断日期是否合法、其他人员漏签的后果或遗嘱最终效力。
