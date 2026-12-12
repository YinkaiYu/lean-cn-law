## 教唆、帮助侵权中的对外赔偿与监护人追偿

[《民法典》第 1169 条第二款](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)自 2021 年 1 月 1 日施行。[最高人民法院侵权责任编解释（一）第 11、12 条](https://www.court.gov.cn/fabu/xiangqing/443891.html)自 2024 年 9 月 27 日施行。假定已按解释第 26 条确定适用。被侵权人合并请求一名教唆人或帮助人与一名监护人承担责任，行为人无民事行为能力或为限制民事行为能力人。

[Instigation.lean](../../../CnLaw/Semantics/CivilCommercial/Tort/Instigation.lean)以分记账，先记录监护人先付，再记教唆人或帮助人的给付。应受偿损失及监护人未尽职责的责任额由外部核定，不涉及受托人、其他赔付来源或已结清的内部追偿。

| 核验 | 模型与定理 |
|---|---|
| 解释第 11 条。教唆人、帮助人以不知道且不应当知道行为人能力状况为由主张免责或与监护人连带，两种主张均不改变给付计算 | `Plea`、`plea_iff`、`plea_preserves_amounts` |
| 解释第 12 条第一款。教唆人或帮助人负全部责任。监护人的剩余给付上限取尚未受偿额与自身责任未付额之小者，两方追加给付合计不得超过尚未受偿额 | `fits`、`fits_iff`、`full_balance` |
| 解释第 12 条第二款。监护人仅对先付超过自身责任的部分追偿。教唆人或帮助人补足对外余额并清偿追偿额后，两人净负担之和等于损失 | `recourse_amount`、`recourse_iff`、`recourse_one_fen`、`net_conservation` |
| 监护人责任额或对外已付总额超过损失时，`assess` 返回 `none` 供核对。另检验零损失、零责任及多付一分 | `invalid_iff`、`zero_loss`、`zero_share`、`payment_examples` |
