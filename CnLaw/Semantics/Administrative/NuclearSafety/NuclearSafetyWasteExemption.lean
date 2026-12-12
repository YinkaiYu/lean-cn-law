import Init

/-!
# CnLaw.Semantics.NuclearSafetyWasteExemption — 《中华人民共和国核安全法》第四十三条放射性废物许可与豁免

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`）。文本来源为仓库骨架
CnLawNational/N/Administrative/S066/Part001.lean，本模块逐字引文抄自该骨架，不另行编造；
建模约定与本仓库 CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean 一致，全部事实参数均由外部认定。

## 逐字文本（骨架核对）

第四十三条第 1 款（骨架 `s_43`，i_83）：
「国家建立放射性废物管理许可制度。」

第四十三条第 2 款（骨架 i_84）：
「专门从事放射性废物处理、贮存、处置的单位，应当向国务院核安全监督管理部门申请许可。」

第四十三条第 3 款（骨架 i_85）：
「核设施营运单位利用与核设施配套建设的处理、贮存设施，处理、贮存本单位产生的放射性废物的，无需申请许可。」

对照条文（仅作边界说明，本模块不建模）：第二十二条第 2 款（骨架 `s_22`，i_43）：
「核设施营运单位进行核设施选址、建造、运行、退役等活动，应当向国务院核安全监督管理部门申请许可。」
此为核设施安全许可（选址、建造、运行、退役），与第四十三条放射性废物管理许可是两个不同的
许可制度，不得混同：本模块的 `requiresWasteLicence` 只对应第四十三条第 2 款，
不对应第二十二条。

## 建模边界、假设与分类

- 正向边界核验（positive boundary verification）：本模块以封闭的活动枚举
  `processing`（处理）/ `storage`（贮存）/ `disposal`（处置）复刻第四十三条第 2、3 款的
  活动动词集合，并逐项证明豁免的合取条件与活动范围。`WasteFacts` 按构造预设
  `activity` 落在第四十三条范围内；非专门单位时第 2 款不课许可（见
  `requiresWasteLicence` 的 docstring）。
- 解释性边界注记（interpretive boundary note）：「处置」不在第 3 款豁免动词
  （处理、贮存）内，是文本动词集合的事实比较（第 2 款为处理、贮存、处置三动词，
  第 3 款为处理、贮存二动词）。该不对称是否构成体系缺口，属于法学复核事项，
  列为 interpretiveGap 候选；本模块不作已确认缺陷（confirmed defect）主张。
- 重叠情形假设：单位既属「专门从事」又属核设施营运单位且满足第 3 款条件时，
  本模块将第 3 款建模为具体豁免、覆盖一般许可要求（exemption overrides），即
  豁免成立时 `needsLicenceAfterExemption` 为假。理由与风险见
  `needsLicenceAfterExemption` 的 docstring；该重叠口径的最终正当性待法学复核。
- 张力候选的边界注记（仅注记，不建模）：第四十三条第 3 款豁免的只是
  第四十三条项下的申请许可义务，其他义务不受影响。第四十四条第 1 款
  （骨架 `s_44`，i_86）逐字文本：
  「核设施营运单位应当对其产生的放射性固体废物和不能经净化排放的放射性废液进行处理，
  使其转变为稳定的、标准化的固体废物后，及时送交放射性废物处置单位处置。」
  其中「及时送交放射性废物处置单位处置」的交付处置义务，与第四十八条第 1 款
  （骨架 `s_48`，i_95）「核设施营运单位应当按照国家规定缴纳乏燃料处理处置费用，
  列入生产成本。」同属许可豁免之外的独立义务（本模块不建模第四十四条及之后条文）；
  获豁免单位在处理自产废物之外，仍受这些义务约束。此点仅作边界声明，
  不在本模块参数、定义或定理中表达。
-/

namespace CnLaw.Semantics.NuclearSafetyWasteExemption

/-- 第四十三条的活动动词枚举：第 2 款三动词处理、贮存、处置。 -/
inductive WasteActivity where
  | processing
  | storage
  | disposal
  deriving Repr, DecidableEq

/-- 外部认定的事实参数：是否专门从事放射性废物处理、贮存、处置；是否为核设施营运单位；
是否利用与核设施配套建设的处理、贮存设施；处理、贮存的是否为本单位产生的放射性废物；
以及活动类别。`isNuclearOperator` 的认定标准对应核安全法对「核设施营运单位」的定义
（见 CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean 对第 93 条第 4 款的处理），本模块不重定义。 -/
structure WasteFacts where
  specializedOperator : Bool
  isNuclearOperator : Bool
  usesAuxiliaryFacilities : Bool
  ownUnitWaste : Bool
  activity : WasteActivity
  deriving Repr, DecidableEq

/-- 第四十三条第 2 款的许可要求：专门从事放射性废物处理、贮存、处置的单位应当申请许可。
按 `WasteFacts` 的构造约定，`activity` 预设已落在第四十三条范围内
（处理、贮存、处置三者之一），故第 2 款要求恰由 `specializedOperator` 刻画，
不随活动三选一而变化；非专门单位时第 2 款不课许可。 -/
def requiresWasteLicence (f : WasteFacts) : Bool :=
  f.specializedOperator

/-- 第四十三条第 3 款豁免：核设施营运单位利用与核设施配套建设的处理、贮存设施，
处理、贮存本单位产生的放射性废物的，无需申请许可。合取四条件：
营运单位身份、利用配套处理/贮存设施、本单位产生、活动为处理或贮存。
第 3 款动词集合只有处理、贮存，处置不在其内（文本事实比较，见文件头边界注记）。 -/
def art43Exempt (f : WasteFacts) : Bool :=
  f.isNuclearOperator && f.usesAuxiliaryFacilities && f.ownUnitWaste &&
    (match f.activity with
     | .processing => true
     | .storage => true
     | .disposal => false)

/-- 豁免后的净许可义务：第 2 款要求且未获第 3 款豁免。
重叠情形假设：同一单位既满足第 2 款（专门从事）又满足第 3 款四条件时，
文本上「无需申请许可」被建模为具体豁免覆盖一般许可要求，故豁免成立即净义务为假
（`art43_exempt_concrete` 的专门处置对照项以外的重叠算例见证该假设）。
该假设是本模块的解释口径而非条文复述，其正当性待法学复核；
此处仅按第 3 款的规范强度（specific exemption）建模。 -/
def needsLicenceAfterExemption (f : WasteFacts) : Bool :=
  requiresWasteLicence f && !art43Exempt f

/-- 处理活动下，豁免当且仅当营运单位、配套设施、本单位废物三条件同时成立。 -/
theorem art43_exempt_processing_iff (f : WasteFacts)
    (h : f.activity = WasteActivity.processing) :
    art43Exempt f = true ↔
      f.isNuclearOperator = true ∧ f.usesAuxiliaryFacilities = true ∧ f.ownUnitWaste = true := by
  simp [art43Exempt, h, and_assoc]

/-- 贮存活动下，豁免当且仅当营运单位、配套设施、本单位废物三条件同时成立。 -/
theorem art43_exempt_storage_iff (f : WasteFacts)
    (h : f.activity = WasteActivity.storage) :
    art43Exempt f = true ↔
      f.isNuclearOperator = true ∧ f.usesAuxiliaryFacilities = true ∧ f.ownUnitWaste = true := by
  simp [art43Exempt, h, and_assoc]

/-- 处置活动永不获第 3 款豁免（全称命题）：第 3 款动词集合不含处置，
与营运单位身份、配套设施、本单位废物三条件是否成立无关。 -/
theorem art43_disposal_not_exempt (f : WasteFacts)
    (h : f.activity = WasteActivity.disposal) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 豁免以本单位产生为必要条件：非本单位产生的放射性废物不获豁免。 -/
theorem art43_exempt_requires_own_waste (f : WasteFacts)
    (h : f.ownUnitWaste = false) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 豁免以利用配套处理、贮存设施为必要条件。 -/
theorem art43_exempt_requires_auxiliary (f : WasteFacts)
    (h : f.usesAuxiliaryFacilities = false) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 豁免以核设施营运单位身份为必要条件。 -/
theorem art43_exempt_requires_operator (f : WasteFacts)
    (h : f.isNuclearOperator = false) :
    art43Exempt f = false := by
  simp [art43Exempt, h]

/-- 专门从事放射性废物处理、贮存、处置者，第 2 款许可要求成立。 -/
theorem art43_specialized_needs_licence (f : WasteFacts)
    (h : f.specializedOperator = true) :
    requiresWasteLicence f = true := by
  simp [requiresWasteLicence, h]

/-- 净许可义务当且仅当第 2 款要求成立且第 3 款豁免不成立。 -/
theorem art43_needs_licence_after_exemption_iff (f : WasteFacts) :
    needsLicenceAfterExemption f = true ↔
      requiresWasteLicence f = true ∧ art43Exempt f = false := by
  simp [needsLicenceAfterExemption]

/-- 具体算例（决定性判定）：
- 重叠见证：专门从事 = true、营运单位、配套设施、本单位废物齐备、活动为处理时，
  豁免成立且净义务为假（豁免覆盖一般许可要求的解释口径，见 `needsLicenceAfterExemption`）；
- 同一事实组改为处置：豁免不成立、净义务为真；
- 非本单位废物（`ownUnitWaste = false`）：豁免不成立；
- 专门处置者（`specializedOperator = true`）：第 2 款许可要求成立。 -/
theorem art43_exempt_concrete :
    art43Exempt ⟨true, true, true, true, WasteActivity.processing⟩ = true ∧
    needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.processing⟩ = false ∧
    art43Exempt ⟨true, true, true, true, WasteActivity.disposal⟩ = false ∧
    needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.disposal⟩ = true ∧
    art43Exempt ⟨true, true, true, false, WasteActivity.processing⟩ = false ∧
    requiresWasteLicence ⟨true, false, false, false, WasteActivity.disposal⟩ = true := by
  decide

/-- 豁免范围窄于许可范围（显式见证）：事实组
`⟨true, true, true, true, WasteActivity.disposal⟩`（专门从事、营运单位、配套设施、
本单位废物、活动为处置）落在第 2 款范围内——许可要求为真；但处置不在第 3 款动词内，
豁免为假。同组事实改为处理时豁免为真（对照项）。此为动词集合的文本比较事实；
该不对称是否构成体系缺口待法学复核（interpretiveGap 候选），本模块不作缺陷主张。 -/
theorem art43_exemption_narrower_than_licence_scope :
    requiresWasteLicence ⟨true, true, true, true, WasteActivity.disposal⟩ = true ∧
    art43Exempt ⟨true, true, true, true, WasteActivity.disposal⟩ = false ∧
    art43Exempt ⟨true, true, true, true, WasteActivity.processing⟩ = true := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用）：第四十三条第 2 款许可要求、
第 3 款豁免（含处置对照）与豁免后净义务。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第43条放射性废物处理/贮存/处置许可与营运单位配套设施豁免"
  IO.println s!"    - 专门处理者(营运单位/配套设施/本单位废物): 第2款许可要求={requiresWasteLicence ⟨true, true, true, true, WasteActivity.processing⟩} / 第3款豁免={art43Exempt ⟨true, true, true, true, WasteActivity.processing⟩} / 豁免后净义务={needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.processing⟩}"
  IO.println s!"    - 同组事实改为处置: 第2款许可要求={requiresWasteLicence ⟨true, true, true, true, WasteActivity.disposal⟩} / 第3款豁免={art43Exempt ⟨true, true, true, true, WasteActivity.disposal⟩} / 豁免后净义务={needsLicenceAfterExemption ⟨true, true, true, true, WasteActivity.disposal⟩}"
  IO.println s!"    - 非本单位废物的处理: 第3款豁免={art43Exempt ⟨true, true, true, false, WasteActivity.processing⟩}; 非专门单位的贮存: 第2款许可要求={requiresWasteLicence ⟨false, true, true, true, WasteActivity.storage⟩} / 第3款豁免={art43Exempt ⟨false, true, true, true, WasteActivity.storage⟩}"

end CnLaw.Semantics.NuclearSafetyWasteExemption
