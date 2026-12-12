## 《核安全法》建造许可证有效期与审查时钟专题（CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyTimeline.lean）

定位与认领：本模块与 `CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean`（第 27–28、79/90/93、66/75–77 条）分工互补，同属认领 [#1249](https://github.com/lean-cn-law/lean-cn-law/issues/1249)。《中华人民共和国核安全法》（2018-01-01 施行，编号 `cn_04_066`，94 条/181 款）不在 `corpus/*.md` 主 90 部语料之列，文本来源为仓内骨架 `CnLawNational/N/Administrative/S066/Part001.lean`（第 26 条第 2 款 i_49、第 32 条第 1、2 款 i_62、i_63）。分工互补：Core 已建模第 27 条第 3 款运行许可证有效期（设计寿期）与第 28 条届满前五年延期申请；本模块只建模第 26 条建造许可证有效期上限与延期建造例外，以及第 32 条两项审查时钟，不重复 Core 口径。分类为 positive verification（正向核验）兼第 32 条两钟量化关系，共 11 条公开定理。

| 法定条款项 / 问题组 | 建模符号 | 证明定理 |
|---|---|---|
| 第 26 条第 2 款·建造许可证有效期上限：以月计，十年 = 120 个月，「不得超过十年」含端点——恰 120 个月有效、121 个月无效（悬崖算例，并含 0 个月下界在上限内） | `constructionLicenceValid` | `art26_validity_cap_iff`, `art26_validity_cliff_concrete` |
| 第 26 条第 2 款后半·延期建造例外：届满需延期者须报国务院核安全监督管理部门审查批准，但「有下列情形之一且经评估不存在安全风险的除外」——免报须两要件同时成立（`exceptionApplies` 属列举情形之一且 `noSafetyRiskAssessed` 经评估不存在安全风险），仅具其一仍须报请，未届满时永远不须报请。列举四情形逐字为：「国家政策或者行为导致核设施延期建造」「用于科学研究的核设施」「用于工程示范的核设施」「用于乏燃料后处理的核设施」；`exceptionApplies` 为外部认定的“属四情形之一”，模型内不展开个案认定 | `ConstructionExtensionFacts`, `extensionApprovalRequired` | `art26_extension_required_iff`, `art26_extension_exception_concrete`, `art26_extension_not_expired_never_required` |
| 第 32 条第 1 款·决策时钟：满足核安全要求的，自技术审查完成之日起二十日内依法作出准予许可的决定——截止 = 完成日 + 20 日，决策及时当且仅当决策日不超过截止日；完成于第 100 日则截止第 120 日，第 120 日及时、第 121 日不及时；较早决策日单调保持及时 | `decisionDeadlineDay`, `decisionTimely` | `art32_decision_timely_iff`, `art32_decision_cliff_concrete`, `art32_timely_mono` |
| 第 32 条第 2 款·征询答复时钟与两钟差：被征询单位「在三个月内给予答复」，本模块**声明约定三个月 ≈ 90 日**——截止 = 征询日 + 90（建模日），征询于第 10 日则截止第 100 日、第 101 日答复不及时；同一日为起点时答复截止比决策截止晚 70 个建模日（`replyDeadline(x) = decisionDeadline(x) + 70`） | `opinionReplyDeadlineDay`, `opinionReplyTimely` | `art32_reply_timely_iff`, `art32_reply_cliff_concrete`, `art32_clock_gap_quantified` |

**建模边界：**第 26 条以月计（条文以年表述、无日数细节可锚，十年 = 120 个月且含端点）；第 32 条两钟均以日计、不混月计，以保证可比。90 日仅为本模块统一的建模时钟（声明约定），定理只关于这一建模时钟，不主张与日历「三个月」等价。两钟并行关系（答复三个月与决策二十日的程序衔接）待法学核查，本模块只作 +70 的量化事实记录，不提出立法缺陷主张。四项列举情形的个案归属与「不存在安全风险」的评估结论均为外部认定事实。
