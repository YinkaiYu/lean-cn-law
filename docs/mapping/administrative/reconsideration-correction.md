## 行政复议的网上申请、补正和重新审查

[行政复议法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_70518816df484be18f6b38fa295750bb.html)第 30、31、88 条（2023 年修订，2024 年 1 月 1 日施行）与[行政复议法实施条例](https://www.beijing.gov.cn/zhengce/gwywj/202611/t20261117_4949299.html)第 28、77 条。[Lean 模型](../../../CnLaw/Semantics/Administrative/Reconsideration/Correction.lean)限 **2026 年 7 月 1 日新条例施行后** 通过机关指定互联网渠道提出的申请，只核一轮补正。法律款位用 `sources_live` 核验，条例另据国务院文本。按法第 88 条和[民事诉讼法第 85 条](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5220330/content.html)，起算当日不计，五日、十日均用工作日序号，法定休假、同日顺序、在途、提交及送达日已在外部核定。

| 依据 | 条件与效果 | 定理 |
|---|---|---|
| 条例第 28 条，法第 30 条 | 初次收件取材料到达特定系统之日。符合要求的网上材料不得另索纸本。已能判断的按七项受理条件处理，不受理应说明理由，欠缺管辖还要告知有管辖权的机关。 | `paper_iff`、`ordinary`、`accept_iff`、`must_identify` |
| 法第 31 条第 1 款 | 不齐全或表述不清，且无法判断是否符合受理条件，才触发补正。机关须在收件后五个工作日内书面一次告全。通知日与申请人收到日分列。 | `trigger_iff`、`notice_iff`、`notice_edge`、`notice_defect` |
| 第 31 条第 2 款 | 申请人收到后十个工作日内提交，末日仍可提交。有正当理由不能按期补正的，只有获准后才使用核定的合理新末日。无正当理由且过期仍未补正，视为放弃并记录。 | `bad_extension_iff`、`approved_extension`、`abandonment_iff` |
| 第 31 条第 3 款，第 30 条 | 按期提交后尚在途则等待收件。机关收到补正材料后再核五个工作日。对未明示受理的案件，审查期届满仍未决定不予受理，自期满日起视为受理。 | `reversed_receipt`、`last_day_in_transit`、`receipt_starts_review`、`deemed_iff`、`deemed_none_iff` |

补正进度按观察当日判断，视为受理按观察日结束时判断。受理条件各项与正当理由须外部认定。通知瑕疵、正当理由未明、逾期后实际提交及延期后再次逾期均保留待核，模型不将上述情形直接推成放弃，也不在补正途中推定受理。
