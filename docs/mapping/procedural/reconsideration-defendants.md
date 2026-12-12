## 复议后行政诉讼的共同被告与举证

[行政诉讼法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_ba3b20d736d14aeeb1ace665f0f51a21.html)第 26 条第 2 款（2017 年修正，2017 年 7 月 1 日施行）与[最高人民法院关于适用行政诉讼法的解释](https://www.court.gov.cn/zixun/xiangqing/80342.html)第 22、133–135 条（2018 年 2 月 8 日施行）。[Lean 模型](../../../CnLaw/Semantics/Procedural/AdministrativeLitigation/ReconsiderationDefendants.lean)按同一原机关、同一复议机关的一份复议决定逐项归类，处理内容的顺序不影响结果（`order_independent`）。法条款位由 `sources_live` 核验，解释另据最高法院原文。

| 依据 | 条件与效果 | 定理 |
|---|---|---|
| 法第 26 条第 2 款，解释第 22 条 | 主要事实证据或规范依据改变而处理结果不变，按维持处理。改变结果、确认无效、确认违法通常由复议机关单独作被告。仅因违反法定程序确认违法且处理结果不变，适用例外。 | `revisions`、`changed_iff`、`declarations` |
| 解释第 133、134 条 | 驳回申请或请求通常计入维持。因不符受理条件驳回或理由不明则另核。维持并存改变或不予受理内容，两机关仍为共同被告，按原机关确定级别管辖。 | `dismissal_exception`、`mixed_iff`、`joint_iff`、`original_level_iff` |
| 解释第 134 条第 1 款 | 单纯维持时，只诉一方应先告知追加。原告不同意，法院将另一方列为共同被告。 | `advise_first`、`court_adds_iff`、`refusal_after_revision` |
| 解释第 135 条 | 维持时一并审查两行为。原行为由两机关共同负举证责任，可由其中一家实施举证。复议决定由复议机关负责举证。共同被告案中，复议机关在复议程序中依法收集、补充的证据可用作认定二者合法的依据。 | `both_reviewed`、`original_shared`、`review_burden`、`evidence_iff` |

空输入、内容未明、单独不予受理、只有改变与不予受理并存的案件均另核。因不符受理条件驳回与不予受理分开录入。混合决定只推共同被告、级别管辖依据及第 135 条第 3 款的证据使用规则，追加与审查范围留待另核。未推定证据必被采信。
