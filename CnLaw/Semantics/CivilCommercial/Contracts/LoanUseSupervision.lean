import Init

/-!
# 《民法典》第 672 条：贷款用途监督与逐期报送

法源：2020 年 5 月 28 日通过、2021 年 1 月 1 日起施行的《中华人民共和国民法典》，
`corpus/civil_code_contracts.md` 第 777 行；官方全文：
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

“第六百七十二条 贷款人按照约定可以检查、监督借款的使用情况。借款人应当按照约定向贷款人定期提供有关财务会计报表或者其他资料。”

本模块仅在适用该版本且借款合同关系、当事人身份和约定效力已经外部核定的范围内，核验
约定权限、约定材料及履行时间，不判断上述基础事实。资料标识代表经外部核对的完整材料
项目；同类不同标识不互相替代。检查/监督方式及事项标识也须外部核对。
`either` 表示约定允许任选其一；`both` 仅表达另经查明的并交约定，绝非从法条“或者”推定。

各期 `provisions` 为截至 `asOf` 的已查明完整提供记录；`providedAt` 必须是依约外部
核定的提供完成时点。约定发送即完成时采用核定发送时点，约定收讫才完成时采用核定收讫
时点；本条不统一选择其中一种。完成标准未定时输入 `needsAssessment`，记录不完整时
输入 `missing`，明确尚未完成任何提供时才可输入 `known []`。多次提供可以累积补齐
同一期要求，后一笔迟延补充不抹去先前已经完成的报送。
期间与截止时点由合同外部核定，以同一时间轴的非负整数表示；不推定每季固定 90 天。
`needsAssessment` 保留合同解释或裁量待核，与证据缺失和事实冲突不同。

仅为正面规则核验，不登记立法缺陷，不计算金额或引入第 673 条停止放款、提前收回或解除救济。
-/

namespace CnLaw.Semantics.LoanUseSupervision

/-- 已核定、缺证、事实冲突、合同解释或裁量待核分别编码。 -/
inductive Evidence (α : Type) where
  | known (value : α)
  | missing
  | conflict
  | needsAssessment
  deriving Repr, DecidableEq

inductive AccessMode where
  | inspect
  | supervise
  deriving Repr, DecidableEq

/-- 方式与具体事项共同构成约定权限，事项标识不由模型自行推断。 -/
structure AccessKey where
  mode : AccessMode
  matter : Nat
  deriving Repr, DecidableEq

inductive ScopeResult where
  | withinAgreement
  | outsideAgreement
  | noAgreement
  | outsideLoanUse
  | missingEvidence
  | conflictingEvidence
  | requiresAssessment
  deriving Repr, DecidableEq

/-- `known none` 表示已查明没有本项约定；不等于无法查明有无约定。 -/
def reviewAccess (agreement : Evidence (Option (List AccessKey)))
    (request : AccessKey) (concernsLoanUse : Evidence Bool) : ScopeResult :=
  match agreement with
  | .missing => .missingEvidence
  | .conflict => .conflictingEvidence
  | .needsAssessment => .requiresAssessment
  | .known none => .noAgreement
  | .known (some allowed) =>
    match concernsLoanUse with
    | .missing => .missingEvidence
    | .conflict => .conflictingEvidence
    | .needsAssessment => .requiresAssessment
    | .known false => .outsideLoanUse
    | .known true => if request ∈ allowed then .withinAgreement else .outsideAgreement

inductive Material where
  | financialStatements (scopeId : Nat)
  | otherMaterial (scopeId : Nat)
  deriving Repr, DecidableEq

/-- 非空材料要求树；选择关系和并交关系均来自已查明约定。 -/
inductive Requirement where
  | item (material : Material)
  | both (left right : Requirement)
  | either (left right : Requirement)
  deriving Repr, DecidableEq

def Requirement.metBy : Requirement → List Material → Bool
  | .item material, provided => provided.contains material
  | .both left right, provided => left.metBy provided && right.metBy provided
  | .either left right, provided => left.metBy provided || right.metBy provided

/-- 仅核验项目是否在约定范围/备选范围中，不把备选项目变成全部必交。 -/
def Requirement.includes : Requirement → Material → Bool
  | .item material, requested => material == requested
  | .both left right, requested => left.includes requested || right.includes requested
  | .either left right, requested => left.includes requested || right.includes requested

def reviewMaterial (agreement : Evidence (Option Requirement))
    (requested : Material) : ScopeResult :=
  match agreement with
  | .missing => .missingEvidence
  | .conflict => .conflictingEvidence
  | .needsAssessment => .requiresAssessment
  | .known none => .noAgreement
  | .known (some requirement) =>
    if requirement.includes requested then .withinAgreement else .outsideAgreement

structure Provision where
  providedAt : Nat
  materials : List Material
  deriving Repr, DecidableEq

structure PeriodFacts where
  deadline : Evidence Nat
  asOf : Evidence Nat
  provisions : Evidence (List Provision)
  deriving Repr, DecidableEq

inductive PeriodResult where
  | noAgreedDuty
  | onTime
  | late
  | pending
  | overdueUnprovided
  | overdueIncomplete
  | missingEvidence
  | conflictingEvidence
  | requiresAssessment
  deriving Repr, DecidableEq

/-- 按依约核定的完成时点累积本期材料；额外项目不抵销已完成的约定项目。 -/
def providedBy (time : Nat) (provisions : List Provision) : List Material :=
  (provisions.filter fun provision => provision.providedAt ≤ time).flatMap (·.materials)

def hasFutureProvision (asOf : Nat) (provisions : List Provision) : Bool :=
  provisions.any fun provision => asOf < provision.providedAt

/-- 完整已核定事实的时间分类；未来“已完成提供”记录构成输入事实冲突。 -/
def classifyPeriod (requirement : Requirement) (deadline asOf : Nat)
    (provisions : List Provision) : PeriodResult :=
  if hasFutureProvision asOf provisions then .conflictingEvidence
  else if requirement.metBy (providedBy deadline provisions) then .onTime
  else if requirement.metBy (providedBy asOf provisions) then .late
  else if asOf ≤ deadline then .pending
  else if provisions.isEmpty then .overdueUnprovided else .overdueIncomplete

/-- 本期必需事实冲突优先于缺证，缺证优先于解释待核；不向其他期传播。 -/
def reviewPeriodFacts (requirement : Requirement) (facts : PeriodFacts) : PeriodResult :=
  match facts.deadline, facts.asOf, facts.provisions with
  | .conflict, _, _ | _, .conflict, _ | _, _, .conflict => .conflictingEvidence
  | .missing, _, _ | _, .missing, _ | _, _, .missing => .missingEvidence
  | .needsAssessment, _, _ | _, .needsAssessment, _ | _, _, .needsAssessment =>
    .requiresAssessment
  | .known deadline, .known asOf, .known provisions =>
    classifyPeriod requirement deadline asOf provisions

def reviewPeriod (agreement : Evidence (Option Requirement))
    (facts : PeriodFacts) : PeriodResult :=
  match agreement with
  | .missing => .missingEvidence
  | .conflict => .conflictingEvidence
  | .needsAssessment => .requiresAssessment
  | .known none => .noAgreedDuty
  | .known (some requirement) => reviewPeriodFacts requirement facts

/-- 固定保留四期槽位，不可通过省略缺证行伪装全年履行。 -/
structure Quarterly (α : Type) where
  q1 : α
  q2 : α
  q3 : α
  q4 : α
  deriving Repr, DecidableEq

def reviewQuarters (agreement : Evidence (Option Requirement))
    (facts : Quarterly PeriodFacts) : Quarterly PeriodResult :=
  ⟨reviewPeriod agreement facts.q1, reviewPeriod agreement facts.q2,
   reviewPeriod agreement facts.q3, reviewPeriod agreement facts.q4⟩

def quarterRows (results : Quarterly PeriodResult) : List (Nat × PeriodResult) :=
  [(1, results.q1), (2, results.q2), (3, results.q3), (4, results.q4)]

structure Assessment where
  access : ScopeResult
  periods : Quarterly PeriodResult
  deriving Repr, DecidableEq

def assess (accessAgreement : Evidence (Option (List AccessKey)))
    (request : AccessKey) (concernsLoanUse : Evidence Bool)
    (reportAgreement : Evidence (Option Requirement)) (periods : Quarterly PeriodFacts) :
    Assessment :=
  ⟨reviewAccess accessAgreement request concernsLoanUse, reviewQuarters reportAgreement periods⟩

/-! ## 全称定理：约定权限及资料范围 -/

theorem access_allowed_iff (allowed : List AccessKey) (request : AccessKey) :
    reviewAccess (.known (some allowed)) request (.known true) = .withinAgreement ↔
      request ∈ allowed := by
  simp [reviewAccess]

theorem access_no_agreement (request : AccessKey) (purpose : Evidence Bool) :
    reviewAccess (.known none) request purpose = .noAgreement := rfl

theorem access_unknown_states (request : AccessKey) (purpose : Evidence Bool) :
    reviewAccess .missing request purpose = .missingEvidence ∧
    reviewAccess .conflict request purpose = .conflictingEvidence ∧
    reviewAccess .needsAssessment request purpose = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl⟩

theorem loan_use_unknown_states (allowed : List AccessKey) (request : AccessKey) :
    reviewAccess (.known (some allowed)) request .missing = .missingEvidence ∧
    reviewAccess (.known (some allowed)) request .conflict = .conflictingEvidence ∧
    reviewAccess (.known (some allowed)) request .needsAssessment = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl⟩

theorem unrelated_use_not_authorized (allowed : List AccessKey) (request : AccessKey) :
    reviewAccess (.known (some allowed)) request (.known false) = .outsideLoanUse := rfl

theorem inspection_does_not_grant_supervision (matter requestedMatter : Nat) :
    reviewAccess (.known (some [⟨.inspect, matter⟩]))
      ⟨.supervise, requestedMatter⟩ (.known true) = .outsideAgreement := by
  simp [reviewAccess]

theorem supervision_does_not_grant_inspection (matter requestedMatter : Nat) :
    reviewAccess (.known (some [⟨.supervise, matter⟩]))
      ⟨.inspect, requestedMatter⟩ (.known true) = .outsideAgreement := by
  simp [reviewAccess]

theorem each_agreed_access_permitted (request : AccessKey) :
    reviewAccess (.known (some [request])) request (.known true) = .withinAgreement := by
  simp [reviewAccess]

theorem material_scope_iff (requirement : Requirement) (requested : Material) :
    reviewMaterial (.known (some requirement)) requested = .withinAgreement ↔
      requirement.includes requested = true := by
  simp [reviewMaterial]

theorem material_unknown_and_absent (requested : Material) :
    reviewMaterial (.known none) requested = .noAgreement ∧
    reviewMaterial .missing requested = .missingEvidence ∧
    reviewMaterial .conflict requested = .conflictingEvidence ∧
    reviewMaterial .needsAssessment requested = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem material_categories_distinct (statement other : Nat) :
    reviewMaterial (.known (some (.item (.financialStatements statement))))
      (.otherMaterial other) = .outsideAgreement ∧
    reviewMaterial (.known (some (.item (.otherMaterial other))))
      (.financialStatements statement) = .outsideAgreement := by
  simp [reviewMaterial, Requirement.includes]

theorem alternatives_are_disjunctive (left right : Requirement) (provided : List Material) :
    (Requirement.either left right).metBy provided = true ↔
      left.metBy provided = true ∨ right.metBy provided = true := by
  simp [Requirement.metBy]

theorem joint_requirement_needs_both (left right : Requirement) (provided : List Material) :
    (Requirement.both left right).metBy provided = true ↔
      left.metBy provided = true ∧ right.metBy provided = true := by
  simp [Requirement.metBy]

theorem requirement_not_vacuous (requirement : Requirement) :
    requirement.metBy [] = false := by
  induction requirement with
  | item material => rfl
  | both left right ihLeft ihRight => simp [Requirement.metBy, ihLeft, ihRight]
  | either left right ihLeft ihRight => simp [Requirement.metBy, ihLeft, ihRight]

theorem agreed_item_with_extras_satisfies (material : Material) (extra : List Material) :
    (Requirement.item material).metBy (material :: extra) = true := by
  simp [Requirement.metBy]

/-! ## 全称定理：逐期核验及异常状态 -/

theorem future_provision_is_conflict (requirement : Requirement) (deadline asOf : Nat)
    (provisions : List Provision) (h : hasFutureProvision asOf provisions = true) :
    classifyPeriod requirement deadline asOf provisions = .conflictingEvidence := by
  simp [classifyPeriod, h]

theorem on_time_iff (requirement : Requirement) (deadline asOf : Nat)
    (provisions : List Provision) (h : hasFutureProvision asOf provisions = false) :
    classifyPeriod requirement deadline asOf provisions = .onTime ↔
      requirement.metBy (providedBy deadline provisions) = true := by
  cases hDue : requirement.metBy (providedBy deadline provisions) <;>
    cases hNow : requirement.metBy (providedBy asOf provisions) <;>
    by_cases hTime : asOf ≤ deadline <;>
    cases hEmpty : provisions.isEmpty <;>
    simp [classifyPeriod, h, hDue, hNow, hTime, hEmpty]

theorem late_iff (requirement : Requirement) (deadline asOf : Nat)
    (provisions : List Provision) (h : hasFutureProvision asOf provisions = false) :
    classifyPeriod requirement deadline asOf provisions = .late ↔
      requirement.metBy (providedBy deadline provisions) = false ∧
      requirement.metBy (providedBy asOf provisions) = true := by
  cases hDue : requirement.metBy (providedBy deadline provisions) <;>
    cases hNow : requirement.metBy (providedBy asOf provisions) <;>
    by_cases hTime : asOf ≤ deadline <;>
    cases hEmpty : provisions.isEmpty <;>
    simp [classifyPeriod, h, hDue, hNow, hTime, hEmpty]

theorem empty_before_deadline_pending (requirement : Requirement) (deadline asOf : Nat)
    (h : asOf ≤ deadline) :
    classifyPeriod requirement deadline asOf [] = .pending := by
  simp [classifyPeriod, hasFutureProvision, providedBy, requirement_not_vacuous, h]

theorem single_provision_deadline_boundary (material : Material) (providedAt deadline asOf : Nat)
    (h : providedAt ≤ asOf) :
    classifyPeriod (.item material) deadline asOf [⟨providedAt, [material]⟩] =
      if providedAt ≤ deadline then .onTime else .late := by
  have hn : ¬ asOf < providedAt := by omega
  by_cases hd : providedAt ≤ deadline <;>
    simp [classifyPeriod, hasFutureProvision, providedBy, Requirement.metBy, h, hn, hd]

theorem empty_after_deadline_unprovided (requirement : Requirement) (deadline asOf : Nat)
    (h : deadline < asOf) :
    classifyPeriod requirement deadline asOf [] = .overdueUnprovided := by
  have hn : ¬ asOf ≤ deadline := by omega
  simp [classifyPeriod, hasFutureProvision, providedBy, requirement_not_vacuous, hn]

theorem incomplete_after_deadline (requirement : Requirement) (deadline asOf : Nat)
    (provisions : List Provision) (hValid : hasFutureProvision asOf provisions = false)
    (hDue : requirement.metBy (providedBy deadline provisions) = false)
    (hNow : requirement.metBy (providedBy asOf provisions) = false)
    (hTime : deadline < asOf) (hNonempty : provisions.isEmpty = false) :
    classifyPeriod requirement deadline asOf provisions = .overdueIncomplete := by
  have hn : ¬ asOf ≤ deadline := by omega
  simp [classifyPeriod, hValid, hDue, hNow, hn, hNonempty]

theorem no_agreed_report_duty (facts : PeriodFacts) :
    reviewPeriod (.known none) facts = .noAgreedDuty := rfl

theorem report_agreement_unknown_states (facts : PeriodFacts) :
    reviewPeriod .missing facts = .missingEvidence ∧
    reviewPeriod .conflict facts = .conflictingEvidence ∧
    reviewPeriod .needsAssessment facts = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl⟩

theorem provision_unknown_states (requirement : Requirement) (deadline asOf : Nat) :
    reviewPeriodFacts requirement ⟨.known deadline, .known asOf, .missing⟩ = .missingEvidence ∧
    reviewPeriodFacts requirement ⟨.known deadline, .known asOf, .conflict⟩ = .conflictingEvidence ∧
    reviewPeriodFacts requirement ⟨.known deadline, .known asOf, .needsAssessment⟩ = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl⟩

theorem deadline_unknown_states (requirement : Requirement) (asOf : Nat)
    (provisions : List Provision) :
    reviewPeriodFacts requirement ⟨.missing, .known asOf, .known provisions⟩ = .missingEvidence ∧
    reviewPeriodFacts requirement ⟨.conflict, .known asOf, .known provisions⟩ = .conflictingEvidence ∧
    reviewPeriodFacts requirement ⟨.needsAssessment, .known asOf, .known provisions⟩ = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl⟩

theorem assessment_time_unknown_states (requirement : Requirement) (deadline : Nat)
    (provisions : List Provision) :
    reviewPeriodFacts requirement ⟨.known deadline, .missing, .known provisions⟩ = .missingEvidence ∧
    reviewPeriodFacts requirement ⟨.known deadline, .conflict, .known provisions⟩ = .conflictingEvidence ∧
    reviewPeriodFacts requirement ⟨.known deadline, .needsAssessment, .known provisions⟩ = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl⟩

theorem fourth_period_keeps_first_three (agreement : Evidence (Option Requirement))
    (facts : Quarterly PeriodFacts) (replacement : PeriodFacts) :
    let updated := reviewQuarters agreement { facts with q4 := replacement }
    let original := reviewQuarters agreement facts
    updated.q1 = original.q1 ∧ updated.q2 = original.q2 ∧ updated.q3 = original.q3 := by
  exact ⟨rfl, rfl, rfl⟩

theorem all_quarters_retained (agreement : Evidence (Option Requirement))
    (facts : Quarterly PeriodFacts) :
    (quarterRows (reviewQuarters agreement facts)).map Prod.fst = [1, 2, 3, 4] ∧
    (quarterRows (reviewQuarters agreement facts)).length = 4 := by
  exact ⟨rfl, rfl⟩

theorem access_independent_of_reporting (accessAgreement : Evidence (Option (List AccessKey)))
    (request : AccessKey) (purpose : Evidence Bool)
    (reports reports' : Evidence (Option Requirement)) (facts facts' : Quarterly PeriodFacts) :
    (assess accessAgreement request purpose reports facts).access =
    (assess accessAgreement request purpose reports' facts').access := rfl

theorem reporting_independent_of_access (agreement agreement' : Evidence (Option (List AccessKey)))
    (request request' : AccessKey) (purpose purpose' : Evidence Bool)
    (reports : Evidence (Option Requirement)) (facts : Quarterly PeriodFacts) :
    (assess agreement request purpose reports facts).periods =
    (assess agreement' request' purpose' reports facts).periods := rfl

/-! ## 非空见证及验收算例 -/

def statementRequirement : Requirement := .item (.financialStatements 7)

/-- 截止日系本算例约定，不是第 672 条统一规定的季度天数。 -/
def quarterlyExample : Quarterly PeriodFacts :=
  ⟨⟨.known 90, .known 370, .known [⟨89, [.financialStatements 7]⟩]⟩,
   ⟨.known 181, .known 370, .known [⟨181, [.financialStatements 7]⟩]⟩,
   ⟨.known 273, .known 370, .known [⟨276, [.financialStatements 7]⟩]⟩,
   ⟨.known 365, .known 370, .missing⟩⟩

theorem four_quarter_acceptance :
    quarterRows (reviewQuarters (.known (some statementRequirement)) quarterlyExample) =
      [(1, .onTime), (2, .onTime), (3, .late), (4, .missingEvidence)] := by
  decide

theorem nonempty_on_time_and_late_witnesses :
    (∃ (requirement : Requirement) (deadline asOf : Nat) (provisions : List Provision),
      provisions ≠ [] ∧ classifyPeriod requirement deadline asOf provisions = .onTime) ∧
    (∃ (requirement : Requirement) (deadline asOf : Nat) (provisions : List Provision),
      provisions ≠ [] ∧ classifyPeriod requirement deadline asOf provisions = .late) := by
  constructor
  · exact ⟨statementRequirement, 90, 370, [⟨89, [.financialStatements 7]⟩], by decide⟩
  · exact ⟨statementRequirement, 273, 370, [⟨276, [.financialStatements 7]⟩], by decide⟩

theorem access_and_material_boundaries :
    reviewAccess (.known (some [⟨.inspect, 1⟩])) ⟨.inspect, 1⟩ (.known true) = .withinAgreement ∧
    reviewAccess (.known (some [⟨.inspect, 1⟩])) ⟨.inspect, 2⟩ (.known true) = .outsideAgreement ∧
    reviewAccess (.known (some [])) ⟨.inspect, 1⟩ (.known true) = .outsideAgreement ∧
    reviewMaterial (.known (some statementRequirement)) (.financialStatements 8) = .outsideAgreement ∧
    reviewMaterial (.known (some (.item (.otherMaterial 9)))) (.otherMaterial 9) = .withinAgreement := by
  decide

theorem alternative_and_joint_examples :
    let statements := Requirement.item (.financialStatements 7)
    let other := Requirement.item (.otherMaterial 9)
    (Requirement.either statements other).metBy [.financialStatements 7] = true ∧
    (Requirement.either statements other).metBy [.otherMaterial 9] = true ∧
    (Requirement.both statements other).metBy [.financialStatements 7] = false ∧
    (Requirement.both statements other).metBy [.financialStatements 7, .otherMaterial 9] = true := by
  decide

theorem deadline_and_zero_boundaries :
    classifyPeriod statementRequirement 10 12 [⟨9, [.financialStatements 7]⟩] = .onTime ∧
    classifyPeriod statementRequirement 10 12 [⟨10, [.financialStatements 7]⟩] = .onTime ∧
    classifyPeriod statementRequirement 10 12 [⟨11, [.financialStatements 7]⟩] = .late ∧
    classifyPeriod statementRequirement 0 0 [⟨0, [.financialStatements 7]⟩] = .onTime ∧
    classifyPeriod statementRequirement 0 0 [] = .pending ∧
    classifyPeriod statementRequirement 0 1 [] = .overdueUnprovided := by
  decide

theorem missing_is_not_proven_nonprovision :
    reviewPeriod (.known (some statementRequirement)) quarterlyExample.q4 = .missingEvidence ∧
    reviewPeriod (.known (some statementRequirement))
      { quarterlyExample.q4 with provisions := .known [] } = .overdueUnprovided ∧
    reviewPeriod (.known (some statementRequirement))
      { quarterlyExample.q4 with provisions := .conflict } = .conflictingEvidence ∧
    reviewPeriod (.known (some statementRequirement))
      { quarterlyExample.q4 with provisions := .needsAssessment } = .requiresAssessment := by
  decide

theorem wrong_content_and_future_provision :
    classifyPeriod statementRequirement 10 12 [⟨9, [.otherMaterial 9]⟩] = .overdueIncomplete ∧
    classifyPeriod statementRequirement 10 12 [⟨9, [.financialStatements 8]⟩] = .overdueIncomplete ∧
    classifyPeriod statementRequirement 10 12 [⟨13, [.financialStatements 7]⟩] = .conflictingEvidence := by
  decide

theorem accumulated_delivery_and_later_extras :
    let joint := Requirement.both statementRequirement (.item (.otherMaterial 9))
    classifyPeriod joint 10 12
      [⟨9, [.financialStatements 7]⟩, ⟨10, [.otherMaterial 9]⟩] = .onTime ∧
    classifyPeriod joint 10 12
      [⟨9, [.financialStatements 7]⟩, ⟨11, [.otherMaterial 9]⟩] = .late ∧
    classifyPeriod statementRequirement 10 12
      [⟨9, [.financialStatements 7]⟩, ⟨11, [.otherMaterial 99]⟩] = .onTime := by
  decide

/-- 同一实际发送/收讫经过，按已核定的不同完成标准分别输入；标准未定保持待核。 -/
theorem agreed_completion_basis_examples :
    classifyPeriod statementRequirement 365 370 [⟨365, [.financialStatements 7]⟩] = .onTime ∧
    classifyPeriod statementRequirement 365 370 [⟨366, [.financialStatements 7]⟩] = .late ∧
    reviewPeriod (.known (some statementRequirement))
      ⟨.known 365, .known 370, .needsAssessment⟩ = .requiresAssessment := by
  decide

/-- `cnlaw-audit` 会核对完整四期结果；不吻合即退出失败。 -/
def demoOutput : IO Unit := do
  let actual := quarterRows (reviewQuarters (.known (some statementRequirement)) quarterlyExample)
  let expected : List (Nat × PeriodResult) :=
    [(1, .onTime), (2, .onTime), (3, .late), (4, .missingEvidence)]
  if actual != expected then
    throw <| IO.userError "第672条逐期报送验收失败"
  IO.println "《民法典》第672条：按约定监督与逐期报送 / Agreed supervision and periodic reporting"
  IO.println s!"    - 各期结果 / Quarter results: {repr actual}"

end CnLaw.Semantics.LoanUseSupervision
