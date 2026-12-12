## 《核安全法》第四十三条放射性废物许可与豁免专题（CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyWasteExemption.lean）

定位与认领：本模块与 `CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean` 分工互补，同属认领 [#1249](https://github.com/lean-cn-law/lean-cn-law/issues/1249)，文本来源为仓内骨架 `CnLawNational/N/Administrative/S066/Part001.lean`（第 43 条 i_83–i_85，并对照第 22 条第 2 款 i_43、第 44 条第 1 款 i_86、第 48 条第 1 款 i_95 作边界说明）。其中 `isNuclearOperator` 的认定标准对应 Core 对第 93 条第 4 款「核设施营运单位」的处理，本模块不重定义。分类为 positive boundary verification（正向边界核验），共 10 条公开定理。

| 法定条款项 / 问题组 | 建模符号 | 证明定理 |
|---|---|---|
| 第 43 条第 2 款·放射性废物许可要求：「专门从事放射性废物处理、贮存、处置的单位，应当向国务院核安全监督管理部门申请许可」——按 `WasteFacts` 构造约定活动预设落在条文三动词范围内，故许可要求恰由「专门从事」刻画，非专门单位时第 2 款不课许可。本款许可与第 22 条核设施安全许可（选址、建造、运行、退役）是两个不同制度，不混同 | `WasteActivity`, `WasteFacts`, `requiresWasteLicence` | `art43_specialized_needs_licence` |
| 第 43 条第 3 款·豁免合取四条件：「核设施营运单位利用与核设施配套建设的处理、贮存设施，处理、贮存本单位产生的放射性废物的，无需申请许可」——营运单位身份 ∧ 利用配套设施 ∧ 本单位产生的废物 ∧ 活动为处理或贮存；处理、贮存两活动下豁免当且仅当前三条件齐备，任一缺失（非营运单位、未用配套设施、非本单位废物）豁免不成立 | `art43Exempt` | `art43_exempt_processing_iff`, `art43_exempt_storage_iff`, `art43_exempt_requires_operator`, `art43_exempt_requires_auxiliary`, `art43_exempt_requires_own_waste` |
| 处置不在豁免内·范围不对称：第 2 款动词为处理、贮存、处置三动词，第 3 款只有处理、贮存二动词，故处置活动永不获第 3 款豁免（与三条件是否成立无关，全称命题）；同组事实由处理改为处置时许可要求仍为真而豁免翻转为假、净义务翻转为真，证豁免范围窄于许可范围。该不对称是否构成体系缺口列为 `interpretiveGap` 候选待法学复核，本模块不作已确认缺陷（confirmed defect）主张。候选强度较弱：第 40 条对放射性废物实行分类处置、规定高水平放射性废物集中深地质处置并由国务院指定单位专营，第 42 条另设处置场所选址规划，第 86 条第（一）项对未经许可从事放射性废物处理、贮存、处置直接设罚——处置环节另有专门规则与罚则，可能正是第 3 款不列「处置」的立法理由 | `WasteActivity.disposal` | `art43_disposal_not_exempt`, `art43_exemption_narrower_than_licence_scope` |
| 豁免后净义务与重叠假设：净许可义务当且仅当第 2 款要求成立且第 3 款豁免不成立；单位既「专门从事」又满足第 3 款四条件时，建模为具体豁免覆盖一般许可要求（exemption overrides），豁免成立即净义务为假——重叠见证算例中专门处理者的净义务为假、改为处置时为真。此覆盖假设是解释口径而非条文复述，其正当性以 flagged assumption 标记待法学复核 | `needsLicenceAfterExemption` | `art43_needs_licence_after_exemption_iff`, `art43_exempt_concrete` |

**建模边界：**活动枚举封闭为处理/贮存/处置三动词，全部事实参数（专门从事、营运单位身份、配套设施利用、本单位废物）均由外部认定。第 3 款豁免的只是第四十三条项下的申请许可义务；第 44 条及时送交处置单位处置、第 48 条缴纳乏燃料处理处置费用等许可外独立义务不受影响，仅作边界声明、不在本模块建模。
