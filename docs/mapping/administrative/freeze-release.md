## 存款、汇款冻结的延长与解除

[行政强制法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html)第 32、33、69 条（2011 年通过，2012 年 1 月 1 日施行）。[Lean 模型](../../../CnLaw/Semantics/Administrative/Enforcement/FreezeRelease.lean)限合法冻结的存款、汇款且无特别期限。冻结日记作 0，输入外部已核定的期间日序，观察点取所标日期结束时，含该日全部决定。第 69 条针对法定十日以内的期限，模型不把法定三十日自动换算成工作日。短期延长的历法问题在输入前核定。

| 依据 | 核验范围 | 定理 |
|---|---|---|
| 第 32 条第 1 款 | 原期三十日。仅核原期内单次延期，情况复杂且经行政机关负责人批准才加实际获准的 1 至 30 日。无法确认的延期交回核查。 | `valid_extension`、`needs_review`、`capped`、`zero_days`、`upper_edge` |
| 第 32 条第 2 款 | 及时、书面并说明理由须同时满足。单独检查告知义务，不推定告知瑕疵对延期效力的影响。 | `notice_iff` |
| 第 33 条第 1、2 款 | 无违法、款项无关、已作处理且无需继续冻结、期满、其他无需冻结情形均触发及时解除。作出解除决定后应及时通知金融机构和当事人。 | `agency_release_iff`、`processing_alone`、`release_requires_notice` |
| 第 33 条第 2、3 款 | 金融机构接解除通知即应解除。若截至期满仍无处理或解除决定，起点为期满日。后作决定不抹去此前义务。 | `bank_expiry_iff`、`last_day_processing`、`timely_release`、`late_decisions`、`no_decisions` |

仅记录首次处理、解除与收到解除通知的日期。`invalid_iff`、`bad_receipt` 拦截观察日之后的事件及早于解除决定的收件。期限待核时仍保留收到通知的立即解除义务（`unresolved_period_notice`）。结果表示义务触发，不认定已履行，也不为“及时”指定天数。
