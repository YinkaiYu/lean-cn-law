import Init

/-!
# CnLaw.Semantics.NuclearSafetyLiabilityReferrals — 《中华人民共和国核安全法》责任转致与赔偿分配（第 75、76、90、91、92 条）

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`）；逐字引文来源骨架
CnLawNational/N/Administrative/S066/Part002.lean：i_150（第 75 条）、i_151（第 76 条）、
i_165（第 90 条第 1 款）、i_166（第 90 条第 2 款）、i_167（第 90 条第 3 款）、
i_168（第 91 条）、i_169（第 92 条）。本模块 conventions 承
CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean 与 NuclearSafetyPenalties.lean：`import Init`、
中文逐字引文、外部认定 Bool 事实参数、iff 全称定理、`decide` 具体算例与 `demoOutput`。

分类总声明（本模块收口范围）：
- 第 75 条：转致（程序性指引，无量化）——对直接负责的主管人员和其他直接责任人员依法给予处分；
- 第 76 条：治安转致——构成违反治安管理行为的，由公安机关依法给予治安管理处罚；
- 第 90 条第 1–2 款：责任分配与追偿（民事分配规则）——营运单位赔偿责任、供应商不负赔偿、
  营运单位承担赔偿后的约定追偿；
- 第 90 条第 3 款：`constructiveLeave`（立法有意留白）——财务保证义务存在，但数额与方式
  无量化边界，仅作义务存在标注，不建模为谓词，不得升级认定为立法缺陷；
- 第 91 条：刑事转致——构成犯罪的，依法追究刑事责任；
- 第 92 条：范围衔接——军工、军事核安全另行规定的适用范围衔接条款，非责任条款。

与第 77–89 条罚款表的关系：本模块不主张与第 77–89 条罚款表的叠加关系。行政处罚
（第 77–89 条罚款）与处分（第 75 条）、治安管理处罚（第 76 条）、刑事责任（第 91 条）
可否并处，原文未明言，本模块不臆断。

建模边界：各外部认定要件（是否属列举情形、是否构成治安管理行为、是否构成犯罪、
除外情形是否成立等）均为 Bool 外部认定字段，由有权机关或外部事实认定，本模块只刻画
条文的合取／析取结构与转致要件的不可缺性，不判定外部要件本身。
-/

namespace CnLaw.Semantics.NuclearSafetyLiabilityReferrals

/-! ## 第 75 条 — 转致处分（程序性指引，无量化） -/

/-- 第 75 条逐字文本（骨架 i_150，标题行）：
「违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接责任人员依法给予处分：」

诚信约束：骨架 Norm 只有此标题行，六项列举情形的逐字文本不在本仓库骨架 Norm 数据内
（骨架 s_75 枚举计数为 [1,1]–[1,6]，但条文文本未入库）。本模块不枚举、不臆断六项内容，
不声称为骨架分类核验；`hasEnumeratedCircumstance` 为外部认定：是否属第 75 条列举情形之一，
`isDirectlyResponsiblePerson` 为外部认定单 Bool：是否属直接负责的主管人员和其他直接责任人员。
本模块只刻画「有情形之一 ∧ 人员适格 → 处分对象成立」的标题结构。
与 `NuclearSafetyCore` 中就第 75 条第（三）项「未征求意见」所作的窄口径
单项候选解释（`art75Art77PenaltyCovers`）并存：该窄口径不蕴含人员适格，
本标题结构也不断言任一单项情形，二者互不取代、互不蕴含。 -/
structure Art75Facts where
  hasEnumeratedCircumstance : Bool
  isDirectlyResponsiblePerson : Bool
  deriving Repr, DecidableEq

/-- 第 75 条处分对象成立：有列举情形之一且人员适格（仅标题结构，不枚举六项）。 -/
def disciplinarySanctionApplies (f : Art75Facts) : Bool :=
  f.hasEnumeratedCircumstance && f.isDirectlyResponsiblePerson

/-- 第 75 条处分对象成立当且仅当有列举情形之一且人员适格。 -/
theorem art75_disciplinary_iff (f : Art75Facts) :
    disciplinarySanctionApplies f = true ↔
      f.hasEnumeratedCircumstance = true ∧ f.isDirectlyResponsiblePerson = true := by
  simp [disciplinarySanctionApplies]

/-- 边界算例：有情形且人员适格则成立；缺任一要件则不成立。 -/
theorem art75_boundary_concrete :
    disciplinarySanctionApplies ⟨true, true⟩ = true ∧
    disciplinarySanctionApplies ⟨true, false⟩ = false ∧
    disciplinarySanctionApplies ⟨false, true⟩ = false ∧
    disciplinarySanctionApplies ⟨false, false⟩ = false := by
  decide

/-! ## 第 76 条 — 治安管理处罚转致 -/

/-- 第 76 条逐字文本（骨架 i_151）：
「违反本法规定，危害核设施、核材料安全，或者编造、散布核安全虚假信息，构成违反治安管理
行为的，由公安机关依法给予治安管理处罚。」
三要件合取：触发（危害核设施核材料安全或编造散布虚假信息）∧ 构成违反治安管理行为
（`constitutesSecurityViolation` 为外部认定）。引文首「违反本法规定」为本条全部
要件的共同前提，折叠入触发字段的外部认定而不另设字段重复计入（与第 91 条显式
`violatesThisLaw` 字段的写法差异仅在明示程度，不在要件范围）。 -/
structure Art76Facts where
  harmNuclearSafety : Bool
  fabricatesFalseInfo : Bool
  constitutesSecurityViolation : Bool
  deriving Repr, DecidableEq

/-- 第 76 条治安管理处罚成立：触发成立且构成违反治安管理行为。 -/
def publicSecurityPunishmentApplies (f : Art76Facts) : Bool :=
  (f.harmNuclearSafety || f.fabricatesFalseInfo) && f.constitutesSecurityViolation

/-- 治安管理处罚成立当且仅当触发成立（两支取一）且构成治安管理行为。 -/
theorem art76_public_security_iff (f : Art76Facts) :
    publicSecurityPunishmentApplies f = true ↔
      (f.harmNuclearSafety = true ∨ f.fabricatesFalseInfo = true) ∧
      f.constitutesSecurityViolation = true := by
  simp [publicSecurityPunishmentApplies]

/-- 危害支成立：仅危害触发且构成成立 → 治安管理处罚成立。 -/
theorem art76_harm_branch_applies (f : Art76Facts)
    (h1 : f.harmNuclearSafety = true) (h2 : f.constitutesSecurityViolation = true) :
    publicSecurityPunishmentApplies f = true := by
  simp [publicSecurityPunishmentApplies, h1, h2]

/-- 散布虚假信息支成立：仅编造散布虚假信息触发且构成成立 → 治安管理处罚成立。 -/
theorem art76_false_info_branch_applies (f : Art76Facts)
    (h1 : f.fabricatesFalseInfo = true) (h2 : f.constitutesSecurityViolation = true) :
    publicSecurityPunishmentApplies f = true := by
  simp [publicSecurityPunishmentApplies, h1, h2]

/-- 转致要件不可缺：触发成立但不构成治安管理行为 → 治安管理处罚不成立。 -/
theorem art76_trigger_without_violation_not_applies (f : Art76Facts)
    (h1 : f.harmNuclearSafety = true ∨ f.fabricatesFalseInfo = true)
    (h2 : f.constitutesSecurityViolation = false) :
    publicSecurityPunishmentApplies f = false := by
  cases h1 with
  | inl h => simp [publicSecurityPunishmentApplies, h, h2]
  | inr h => simp [publicSecurityPunishmentApplies, h, h2]

/-- 无触发 → 治安管理处罚不成立（即使构成要件字段为真）。 -/
theorem art76_no_trigger_not_applies (f : Art76Facts)
    (h1 : f.harmNuclearSafety = false) (h2 : f.fabricatesFalseInfo = false) :
    publicSecurityPunishmentApplies f = false := by
  simp [publicSecurityPunishmentApplies, h1, h2]

/-- 边界算例：危害支、虚假信息支、仅触发不构成、无触发四象限。 -/
theorem art76_boundary_concrete :
    publicSecurityPunishmentApplies ⟨true, false, true⟩ = true ∧
    publicSecurityPunishmentApplies ⟨false, true, true⟩ = true ∧
    publicSecurityPunishmentApplies ⟨true, true, false⟩ = false ∧
    publicSecurityPunishmentApplies ⟨false, false, true⟩ = false := by
  decide

/-! ## 第 90 条第 1 款 — 核设施营运单位赔偿责任 -/

/-- 第 90 条第 1 款逐字文本（骨架 i_165）：
「因核事故造成他人人身伤亡、财产损失或者环境损害的，核设施营运单位应当按照国家核损害
责任制度承担赔偿责任，但能够证明损害是因战争、武装冲突、暴乱等情形造成的除外。」
「等」字使除外情形列举非封闭：`warExceptionProven` 为涵盖「等」的外部认定 Bool，
是否属战争、武装冲突、暴乱等情形并能证明，由外部认定，本模块不封闭枚举。 -/
structure Art90Para1Facts where
  causedByNuclearAccident : Bool
  personalInjury : Bool
  propertyLoss : Bool
  environmentalDamage : Bool
  warExceptionProven : Bool
  deriving Repr, DecidableEq

/-- 营运单位赔偿责任：核事故因果 ∧ 损害类型之一 ∧ 除外未成立。 -/
def operatorCompensationLiable (f : Art90Para1Facts) : Bool :=
  f.causedByNuclearAccident &&
    (f.personalInjury || f.propertyLoss || f.environmentalDamage) &&
    !f.warExceptionProven

/-- 赔偿责任成立当且仅当核事故因果成立、损害类型至少一项成立且除外未成立。 -/
theorem art90para1_liable_iff (f : Art90Para1Facts) :
    operatorCompensationLiable f = true ↔
      f.causedByNuclearAccident = true ∧
      (f.personalInjury = true ∨ f.propertyLoss = true ∨ f.environmentalDamage = true) ∧
      f.warExceptionProven = false := by
  simp [operatorCompensationLiable, and_assoc, or_assoc]

/-- 除外成立则不负赔偿责任（本条意义上；不言及行政责任或刑事责任，本模块不判定）。 -/
theorem art90para1_war_exception_not_liable (f : Art90Para1Facts)
    (h : f.warExceptionProven = true) :
    operatorCompensationLiable f = false := by
  simp [operatorCompensationLiable, h]

/-- 无核事故因果则不负赔偿责任。 -/
theorem art90para1_no_causation_not_liable (f : Art90Para1Facts)
    (h : f.causedByNuclearAccident = false) :
    operatorCompensationLiable f = false := by
  simp [operatorCompensationLiable, h]

/-- 损害类型三项全假则不负赔偿责任。 -/
theorem art90para1_no_damage_type_not_liable (f : Art90Para1Facts)
    (h1 : f.personalInjury = false) (h2 : f.propertyLoss = false)
    (h3 : f.environmentalDamage = false) :
    operatorCompensationLiable f = false := by
  simp [operatorCompensationLiable, h1, h2, h3]

/-- 边界算例：无除外加人身伤亡成立、仅财产损失成立、除外成立不成立、
无核事故因果不成立、损害类型三项全假不成立（环境损害支一并钉定）。 -/
theorem art90para1_boundary_concrete :
    operatorCompensationLiable ⟨true, true, false, false, false⟩ = true ∧
    operatorCompensationLiable ⟨true, false, true, false, false⟩ = true ∧
    operatorCompensationLiable ⟨true, false, false, true, false⟩ = true ∧
    operatorCompensationLiable ⟨true, true, true, true, true⟩ = false ∧
    operatorCompensationLiable ⟨false, true, true, true, false⟩ = false ∧
    operatorCompensationLiable ⟨true, false, false, false, false⟩ = false := by
  decide

/-! ## 第 90 条第 2 款 — 供应商不负赔偿与营运单位追偿 -/

/- 第 90 条第 2 款逐字文本（骨架 i_166）：
「为核设施营运单位提供设备、工程以及服务等的单位不承担核损害赔偿责任。核设施营运单位
与其有约定的，在承担赔偿责任后，可以按照约定追偿。」
骨架 i_166 将本款拆为两个 Norm 条目（供货单位免责、营运单位追偿），此处按「款」合并引用。 -/

/-- 核损害赔偿责任主体的角色（第 90 条第 1、2 款）：营运单位、为其提供设备、工程以及服务
等的单位（供应商）、其他主体。角色归属为外部认定事实。 -/
inductive DamageLiabilityRole where
  | operator
  | supplier
  | other
  deriving Repr, DecidableEq

/-- 第 90 条第 1、2 款的共同事实参数：责任主体角色、核事故因果、损害类型之一（人身伤亡、
财产损失或者环境损害）、除外情形是否成立。 -/
structure DamageLiabilityFacts where
  role : DamageLiabilityRole
  causedByNuclearAccident : Bool
  damageType : Bool
  warExceptionProven : Bool
  deriving Repr, DecidableEq

/-- 核损害赔偿责任：营运单位角色承担，供货单位角色不承担（本条第 1、2 款的分工逐支照抄）。
`other` 分支是对非营运单位主体的路由假设——第 2 款只就「为核设施营运单位提供设备、工程以及
服务等的单位」免责，对第三类主体无一字，此处取不承担系立法集中责任（channeling）的解读口径，
属 flagged assumption，其正当性待法学复核；角色归属一律由外部认定。定理只在该角色分支上
给出定向推论（`arts 90(1)(2)`），不额外主张条文未写的结论。 -/
def liableForNuclearDamage (f : DamageLiabilityFacts) : Bool :=
  match f.role with
  | .operator => f.causedByNuclearAccident && f.damageType && !f.warExceptionProven
  | .supplier => false
  | .other => false

/-- 营运单位追偿可得：有约定 ∧ 已在承担赔偿责任后。 -/
def operatorRecourseAvailable (hasRecourseAgreement operatorPaidCompensation : Bool) : Bool :=
  hasRecourseAgreement && operatorPaidCompensation

/-- 第 90 条第 2 款：供应商不承担核损害赔偿责任。角色为供应商时，无论核事故因果、损害
类型与除外情形如何，赔偿责任谓词恒为假。 -/
theorem art90para2_supplier_not_liable (f : DamageLiabilityFacts)
    (h : f.role = DamageLiabilityRole.supplier) :
    liableForNuclearDamage f = false := by
  unfold liableForNuclearDamage
  rw [h]

/-- 第 90 条第 1 款在**责任主体角色**维度的充要刻画：角色确定为营运单位时，赔偿责任成立
当且仅当核事故因果成立、损害类型成立且除外情形未成立。与 `art90para1_liable_iff` 的关系：
后者按损害类型三项分别建模（人身伤亡／财产损失／环境损害），本定理把三类折叠为单一
`damageType` 字段并引入角色维度，两者是同一规则的不同读法，本模块不另证等价性。 -/
theorem art90para1_operator_role_liable_iff (f : DamageLiabilityFacts)
    (h : f.role = DamageLiabilityRole.operator) :
    liableForNuclearDamage f = true ↔
      f.causedByNuclearAccident = true ∧ f.damageType = true ∧
        f.warExceptionProven = false := by
  unfold liableForNuclearDamage
  rw [h]
  simp [and_assoc]

/-- 追偿可得当且仅当有约定且营运单位已承担赔偿责任。 -/
theorem art90para2_recourse_iff (hasRecourseAgreement operatorPaidCompensation : Bool) :
    operatorRecourseAvailable hasRecourseAgreement operatorPaidCompensation = true ↔
      hasRecourseAgreement = true ∧ operatorPaidCompensation = true := by
  simp [operatorRecourseAvailable]

/-- 边界算例（角色 × 因果 × 损害 × 除外、追偿时序）：
供应商角色即使其余要件全备亦不承担赔偿（本款）；营运单位角色要件全备则承担；
除外成立、其他角色均不承担；未先承担赔偿（或无约定）不可追偿，有约定且已赔偿可追偿。 -/
theorem art90para2_boundary_concrete :
    liableForNuclearDamage ⟨DamageLiabilityRole.supplier, true, true, false⟩ = false ∧
    liableForNuclearDamage ⟨DamageLiabilityRole.operator, true, true, false⟩ = true ∧
    liableForNuclearDamage ⟨DamageLiabilityRole.operator, true, true, true⟩ = false ∧
    liableForNuclearDamage ⟨DamageLiabilityRole.other, true, true, false⟩ = false ∧
    operatorRecourseAvailable true false = false ∧
    operatorRecourseAvailable false true = false ∧
    operatorRecourseAvailable true true = true := by
  decide

/-! ## 第 90 条第 3 款 — 财务保证（constructiveLeave，不建模为谓词） -/

/- 第 90 条第 3 款逐字文本（骨架 i_167）：
「核设施营运单位应当通过投保责任保险、参加互助机制等方式，作出适当的财务保证安排，
确保能够及时、有效履行核损害赔偿责任。」

处置（disposition）：本款审计分类为 `constructiveLeave`（立法有意留白），仅作义务存在标注，
不建模为谓词。财务保证的数额与方式、期限等均无量化边界（条文只言「适当的财务保证安排」），
无金额、无期限可钉定，故本模块不写谓词、不写量化 def，不得将此留白升级认定为立法缺陷。 -/

/-! ## 第 91 条 — 刑事责任转致 -/

/-- 第 91 条逐字文本（骨架 i_168）：
「违反本法规定，构成犯罪的，依法追究刑事责任。」
本法未在该条对犯罪构成要件化：`constitutesCrime`（构成犯罪）为外部认定，由刑法认定。 -/
structure Art91Facts where
  violatesThisLaw : Bool
  constitutesCrime : Bool
  deriving Repr, DecidableEq

/-- 刑事责任转致成立：违反本法且构成犯罪。 -/
def criminalLiabilityReferral (f : Art91Facts) : Bool :=
  f.violatesThisLaw && f.constitutesCrime

/-- 刑事责任转致成立当且仅当违反本法且构成犯罪。 -/
theorem art91_criminal_referral_iff (f : Art91Facts) :
    criminalLiabilityReferral f = true ↔
      f.violatesThisLaw = true ∧ f.constitutesCrime = true := by
  simp [criminalLiabilityReferral]

/-- 违反本法但不构成犯罪 → 本条转致不成立。 -/
theorem art91_violates_without_crime_not_referred (f : Art91Facts)
    (h1 : f.violatesThisLaw = true) (h2 : f.constitutesCrime = false) :
    criminalLiabilityReferral f = false := by
  simp [criminalLiabilityReferral, h1, h2]

/-- 边界算例：违反且构成犯罪成立；仅违反、仅构成犯罪、无违反均不成立。 -/
theorem art91_boundary_concrete :
    criminalLiabilityReferral ⟨true, true⟩ = true ∧
    criminalLiabilityReferral ⟨true, false⟩ = false ∧
    criminalLiabilityReferral ⟨false, true⟩ = false ∧
    criminalLiabilityReferral ⟨false, false⟩ = false := by
  decide

/-! ## 第 92 条 — 军工、军事核安全范围衔接（非责任条款） -/

/-- 第 92 条逐字文本（骨架 i_169，以骨架原文为准）：
「军工、军事核安全，由国务院、中央军事委员会依照本法规定的原则另行规定。」
本条为适用范围衔接条款，非责任条款：事项属军工、军事核安全（`isMilitaryNuclearSafety`
为外部认定）即依照本法原则另行规定。 -/
structure Art92Facts where
  isMilitaryNuclearSafety : Bool
  deriving Repr, DecidableEq

/-- 军工、军事核安全事项依照本法原则另行规定。本谓词只是事项归属的记号投影
（条文本身为适用范围衔接、不含量化结构），故不另立与其定义同义的 iff 定理，
只保留一个决定算例钉定成员资格。 -/
def militaryNuclearSafetySeparatelyRegulated (f : Art92Facts) : Bool :=
  f.isMilitaryNuclearSafety

/-- 边界算例：军工、军事核安全事项适用另行规定；非该范围事项不适用本条衔接。 -/
theorem art92_boundary_concrete :
    militaryNuclearSafetySeparatelyRegulated ⟨true⟩ = true ∧
    militaryNuclearSafetySeparatelyRegulated ⟨false⟩ = false := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用）：第 75 条处分结构、
第 76 条治安转致四象限、第 90 条第 1–2 款责任分配与追偿、第 91 条刑事转致、
第 92 条范围衔接算例。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第75/76/90/91/92条责任转致与赔偿分配"
  IO.println s!"    - 第75条 有情形且人员适格/有情形不适格={disciplinarySanctionApplies ⟨true, true⟩}/{disciplinarySanctionApplies ⟨true, false⟩}"
  IO.println s!"    - 第76条 危害支/虚假信息支/仅触发不构成/无触发={publicSecurityPunishmentApplies ⟨true, false, true⟩}/{publicSecurityPunishmentApplies ⟨false, true, true⟩}/{publicSecurityPunishmentApplies ⟨true, true, false⟩}/{publicSecurityPunishmentApplies ⟨false, false, true⟩}"
  IO.println s!"    - 第90条第1款 人身伤亡成立/仅财产成立/除外成立/无因果/无损害类型={operatorCompensationLiable ⟨true, true, false, false, false⟩}/{operatorCompensationLiable ⟨true, false, true, false, false⟩}/{operatorCompensationLiable ⟨true, true, true, true, true⟩}/{operatorCompensationLiable ⟨false, true, true, true, false⟩}/{operatorCompensationLiable ⟨true, false, false, false, false⟩}"
  IO.println s!"    - 第90条第2款 供应商角色(其余要件全备)负赔偿={liableForNuclearDamage ⟨DamageLiabilityRole.supplier, true, true, false⟩}; 营运单位角色同事实={liableForNuclearDamage ⟨DamageLiabilityRole.operator, true, true, false⟩}; 追偿 有约定未赔偿/无约定已赔偿/有约定已赔偿={operatorRecourseAvailable true false}/{operatorRecourseAvailable false true}/{operatorRecourseAvailable true true}; 第90条第3款财务保证=constructiveLeave仅作义务存在标注"
  IO.println s!"    - 第91条 违反且构成犯罪/违反不构成犯罪={criminalLiabilityReferral ⟨true, true⟩}/{criminalLiabilityReferral ⟨true, false⟩}; 第92条 军工军事核安全另行规定(是/否)={militaryNuclearSafetySeparatelyRegulated ⟨true⟩}/{militaryNuclearSafetySeparatelyRegulated ⟨false⟩}"

end CnLaw.Semantics.NuclearSafetyLiabilityReferrals
