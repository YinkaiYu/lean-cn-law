import Init

/-!
# 《民法典》第780条：承揽成果、随附资料与验收

官方文本与 `corpus/civil_code_contracts.md` 第1113行逐字核对：
“承揽人完成工作的，应当向定作人交付工作成果，并提交必要的技术资料和有关质量证明。
定作人应当验收该工作成果。”适用自2021年1月1日起施行的文本。

`scope` 是外部已核定的时际及承揽合同适用范围。限无其他规则阻却本次履行的
第780条单项核验；第783条留置/拒绝交付等抗辩另行审查。
`Need` 区分已确定需要、不需要、缺证、冲突及必要性/相关性待人工核定。
`notPerformed` 仅表示已查明尚未实施，不认定逾期、违约或责任。
验收表示实施检查/验收行为，不表示质量合格；验收机会单独保留。
不计算质量责任、报酬到期或金额，排除第781、782条及认领 #1388。
原始输入完整保留；各项结果只反映当前已核定的前提，不消除其他缺项。
-/

namespace CnLaw.Semantics.WorkDeliveryAcceptance

/-- 事实认定；`no` 是已查明的否定事实，不是没有证据。 -/
inductive Fact where
  | yes | no | missing | conflict
  deriving Repr, DecidableEq

/-- 必要技术资料/有关质量证明的范围，由外部认定，不由提交行为倒推。 -/
inductive Need where
  | required | notRequired | missing | conflict | awaitingAssessment
  deriving Repr, DecidableEq

inductive Field where
  | scope | completion | resultDelivery
  | technicalScope | technicalSubmission
  | qualityScope | qualitySubmission | acceptance
  deriving Repr, DecidableEq

/-- `required` 用于义务前提；`notPerformed` 不含过错、期限或违约结论。 -/
inductive Status where
  | required | outOfScope | beforeCompletion | notRequired
  | performed | notPerformed
  | missing (field : Field)
  | conflict (field : Field)
  | awaitingAssessment (field : Field)
  deriving Repr, DecidableEq

structure Input where
  scope : Fact
  workCompleted : Fact
  resultDelivered : Fact
  technicalNeed : Need
  technicalSubmitted : Fact
  qualityNeed : Need
  qualitySubmitted : Fact
  acceptancePerformed : Fact
  acceptanceOpportunity : Fact
  deriving Repr, DecidableEq

/-- 工作完成是本条后续义务的前提，交付或验收记录不能替代完成事实。 -/
def activation (f : Input) : Status :=
  match f.scope with
  | .no => .outOfScope
  | .missing => .missing .scope
  | .conflict => .conflict .scope
  | .yes =>
    match f.workCompleted with
    | .yes => .required
    | .no => .beforeCompletion
    | .missing => .missing .completion
    | .conflict => .conflict .completion

def requirement (need : Need) (field : Field) : Status :=
  match need with
  | .required => .required
  | .notRequired => .notRequired
  | .missing => .missing field
  | .conflict => .conflict field
  | .awaitingAssessment => .awaitingAssessment field

def performance (fact : Fact) (field : Field) : Status :=
  match fact with
  | .yes => .performed
  | .no => .notPerformed
  | .missing => .missing field
  | .conflict => .conflict field

/-- 按范围、完成、资料范围、履行事实顺序判断；原始事实在 `Report.facts` 留存。 -/
def check (f : Input) (need : Need) (needField : Field)
    (fact : Fact) (factField : Field) : Status :=
  match activation f with
  | .required =>
    match requirement need needField with
    | .required => performance fact factField
    | other => other
  | other => other

structure Report where
  facts : Input
  resultDelivery : Status
  technicalDocuments : Status
  qualityCertificates : Status
  acceptanceDuty : Status
  acceptance : Status
  acceptanceOpportunity : Fact
  deriving Repr, DecidableEq

/-- 分项结果；验收不以资料全齐或质量合格作为机器增设的法定前提。 -/
def evaluate (f : Input) : Report :=
  { facts := f
    resultDelivery := check f .required .resultDelivery f.resultDelivered .resultDelivery
    technicalDocuments := check f f.technicalNeed .technicalScope
      f.technicalSubmitted .technicalSubmission
    qualityCertificates := check f f.qualityNeed .qualityScope
      f.qualitySubmitted .qualitySubmission
    acceptanceDuty := activation f
    acceptance := check f .required .acceptance f.acceptancePerformed .acceptance
    acceptanceOpportunity := f.acceptanceOpportunity }

def contractorView (f : Input) : Status × Status × Status :=
  let r := evaluate f
  (r.resultDelivery, r.technicalDocuments, r.qualityCertificates)

/-- 非空全称规格：只在适用范围和完成事实均肯定时激活本条义务。 -/
theorem activation_iff (f : Input) :
    activation f = .required ↔ f.scope = .yes ∧ f.workCompleted = .yes := by
  cases hs : f.scope <;> cases hc : f.workCompleted <;> simp [activation, hs, hc]

/-- 所有输入原样保留，包括被前置范围阻断时的后续缺证或冲突。 -/
theorem evidence_preserved (f : Input) : (evaluate f).facts = f := by
  rfl

theorem before_completion (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .no) :
    contractorView f = (.beforeCompletion, .beforeCompletion, .beforeCompletion) ∧
    (evaluate f).acceptanceDuty = .beforeCompletion ∧
    (evaluate f).acceptance = .beforeCompletion := by
  simp [contractorView, evaluate, check, activation, hs, hc]

theorem unknown_completion (f : Input) (hs : f.scope = .yes) :
    contractorView { f with workCompleted := .missing } =
      (.missing .completion, .missing .completion, .missing .completion) ∧
    contractorView { f with workCompleted := .conflict } =
      (.conflict .completion, .conflict .completion, .conflict .completion) := by
  simp [contractorView, evaluate, check, activation, hs]

theorem scope_boundaries (f : Input) :
    (evaluate { f with scope := .no }).acceptanceDuty = .outOfScope ∧
    (evaluate { f with scope := .missing }).resultDelivery = .missing .scope ∧
    (evaluate { f with scope := .conflict }).resultDelivery = .conflict .scope := by
  simp [evaluate, check, activation]

theorem required_check (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .yes) (nf ff : Field) (fact : Fact) :
    check f .required nf fact ff = performance fact ff := by
  simp [check, activation, requirement, hs, hc]

/-- 未实施、缺证和冲突互不替代；字段定位不丢失。 -/
theorem performance_boundaries (field : Field) :
    performance .no field = .notPerformed ∧
    performance .missing field = .missing field ∧
    performance .conflict field = .conflict field := by
  exact ⟨rfl, rfl, rfl⟩

theorem unresolved_need (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .yes) (nf ff : Field) (fact : Fact) :
    check f .missing nf fact ff = .missing nf ∧
    check f .conflict nf fact ff = .conflict nf ∧
    check f .awaitingAssessment nf fact ff = .awaitingAssessment nf := by
  simp [check, activation, requirement, hs, hc]

/-- 明确认定无此类必要/有关资料时，该项不要求提交；不是从缺证推导豁免。 -/
theorem unnecessary_document (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .yes) (nf ff : Field) (fact : Fact) :
    check f .notRequired nf fact ff = .notRequired := by
  simp [check, activation, requirement, hs, hc]

theorem delivery_performed_iff (f : Input) :
    (evaluate f).resultDelivery = .performed ↔
      f.scope = .yes ∧ f.workCompleted = .yes ∧ f.resultDelivered = .yes := by
  cases hs : f.scope <;> cases hc : f.workCompleted <;>
    cases hd : f.resultDelivered <;>
    simp [evaluate, check, activation, requirement, performance, hs, hc, hd]

theorem technical_performed_iff (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .yes) :
    (evaluate f).technicalDocuments = .performed ↔
      f.technicalNeed = .required ∧ f.technicalSubmitted = .yes := by
  cases hn : f.technicalNeed <;> cases hp : f.technicalSubmitted <;>
    simp [evaluate, check, activation, requirement, performance, hs, hc, hn, hp]

theorem quality_performed_iff (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .yes) :
    (evaluate f).qualityCertificates = .performed ↔
      f.qualityNeed = .required ∧ f.qualitySubmitted = .yes := by
  cases hn : f.qualityNeed <;> cases hp : f.qualitySubmitted <;>
    simp [evaluate, check, activation, requirement, performance, hs, hc, hn, hp]

/-- 成果已交付，仍保留已查明未提交的有关质量证明。 -/
theorem delivered_without_quality (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .yes) (hd : f.resultDelivered = .yes)
    (hn : f.qualityNeed = .required) (hp : f.qualitySubmitted = .no) :
    (evaluate f).resultDelivery = .performed ∧
    (evaluate f).qualityCertificates = .notPerformed := by
  simp [evaluate, check, activation, requirement, performance, hs, hc, hd, hn, hp]

theorem quality_evidence_distinguished (f : Input) (hs : f.scope = .yes)
    (hc : f.workCompleted = .yes) (hn : f.qualityNeed = .required) :
    (evaluate { f with qualitySubmitted := .missing }).qualityCertificates =
      .missing .qualitySubmission ∧
    (evaluate { f with qualitySubmitted := .conflict }).qualityCertificates =
      .conflict .qualitySubmission := by
  simp [evaluate, check, activation, requirement, performance, hs, hc, hn]

/-- 任意质量证明范围和提交状态的变化，不覆盖另两项结果。 -/
theorem quality_isolated (f : Input) (need : Need) (fact : Fact) :
    let g := { f with qualityNeed := need, qualitySubmitted := fact }
    ((evaluate g).resultDelivery, (evaluate g).technicalDocuments) =
      ((evaluate f).resultDelivery, (evaluate f).technicalDocuments) := by
  rfl

/-- 任意技术资料范围和提交状态的变化，不覆盖另两项结果。 -/
theorem technical_isolated (f : Input) (need : Need) (fact : Fact) :
    let g := { f with technicalNeed := need, technicalSubmitted := fact }
    ((evaluate g).resultDelivery, (evaluate g).qualityCertificates) =
      ((evaluate f).resultDelivery, (evaluate f).qualityCertificates) := by
  rfl

theorem acceptance_duty_iff (f : Input) :
    (evaluate f).acceptanceDuty = .required ↔
      f.scope = .yes ∧ f.workCompleted = .yes := by
  exact activation_iff f

theorem acceptance_performed_iff (f : Input) :
    (evaluate f).acceptance = .performed ↔
      f.scope = .yes ∧ f.workCompleted = .yes ∧ f.acceptancePerformed = .yes := by
  cases hs : f.scope <;> cases hc : f.workCompleted <;>
    cases hp : f.acceptancePerformed <;>
    simp [evaluate, check, activation, requirement, performance, hs, hc, hp]

/-- 验收及其机会不免除承揽人任何交付/随附义务。 -/
theorem acceptance_does_not_discharge_documents (f : Input) (done opportunity : Fact) :
    contractorView { f with
      acceptancePerformed := done
      acceptanceOpportunity := opportunity } = contractorView f := by
  rfl

/-- 不由交付、技术资料或质量证明的提交推定定作人已经验收。 -/
theorem acceptance_independent_of_submissions (f : Input)
    (delivered tech quality : Fact) (tn qn : Need) :
    let g := { f with
      resultDelivered := delivered
      technicalNeed := tn
      technicalSubmitted := tech
      qualityNeed := qn
      qualitySubmitted := quality }
    ((evaluate g).acceptanceDuty, (evaluate g).acceptance) =
      ((evaluate f).acceptanceDuty, (evaluate f).acceptance) := by
  rfl

/-- 是否具备实际验收机会另列；无机会不会消灭规范义务，也不推出违约。 -/
theorem opportunity_preserved (f : Input) (opportunity : Fact) :
    (evaluate { f with acceptanceOpportunity := opportunity }).acceptanceOpportunity =
      opportunity ∧
    (evaluate { f with acceptanceOpportunity := opportunity }).acceptanceDuty =
      (evaluate f).acceptanceDuty ∧
    (evaluate { f with acceptanceOpportunity := opportunity }).acceptance =
      (evaluate f).acceptance := by
  exact ⟨rfl, rfl, rfl⟩

/-- 普通已完成承揽：需要两类资料、三项均交付并实施验收。 -/
def ordinary : Input :=
  { scope := .yes, workCompleted := .yes, resultDelivered := .yes
    technicalNeed := .required, technicalSubmitted := .yes
    qualityNeed := .required, qualitySubmitted := .yes
    acceptancePerformed := .yes, acceptanceOpportunity := .yes }

/-- 非空见证：全部前提可同时满足，包含正常与存在缺项两类实例。 -/
theorem nonempty_witnesses :
    (∃ f, activation f = .required ∧
      contractorView f = (.performed, .performed, .performed) ∧
      (evaluate f).acceptance = .performed) ∧
    (∃ f, (evaluate f).resultDelivery = .performed ∧
      (evaluate f).qualityCertificates = .notPerformed ∧
      (evaluate f).acceptance = .performed) := by
  constructor
  · exact ⟨ordinary, by decide⟩
  · exact ⟨{ ordinary with qualitySubmitted := .no }, by decide⟩

/-- 主验收例：交成果但缺质量证明；验收已做也不能抹去缺项。 -/
theorem delivery_and_documents_examples :
    contractorView ordinary = (.performed, .performed, .performed) ∧
    contractorView { ordinary with qualitySubmitted := .no } =
      (.performed, .performed, .notPerformed) ∧
    (evaluate { ordinary with qualitySubmitted := .no }).acceptance = .performed ∧
    contractorView { ordinary with technicalSubmitted := .no } =
      (.performed, .notPerformed, .performed) ∧
    contractorView { ordinary with resultDelivered := .no } =
      (.notPerformed, .performed, .performed) := by
  decide

theorem missing_conflict_assessment_examples :
    (evaluate { ordinary with qualitySubmitted := .missing }).qualityCertificates =
      .missing .qualitySubmission ∧
    (evaluate { ordinary with qualitySubmitted := .conflict }).qualityCertificates =
      .conflict .qualitySubmission ∧
    (evaluate { ordinary with qualityNeed := .missing }).qualityCertificates =
      .missing .qualityScope ∧
    (evaluate { ordinary with qualityNeed := .conflict }).qualityCertificates =
      .conflict .qualityScope ∧
    (evaluate { ordinary with qualityNeed := .awaitingAssessment }).qualityCertificates =
      .awaitingAssessment .qualityScope ∧
    (evaluate { ordinary with technicalNeed := .awaitingAssessment }).technicalDocuments =
      .awaitingAssessment .technicalScope ∧
    (evaluate { ordinary with
      technicalNeed := .notRequired
      technicalSubmitted := .missing }).technicalDocuments = .notRequired := by
  decide

theorem completion_and_acceptance_examples :
    (evaluate { ordinary with workCompleted := .no }).resultDelivery = .beforeCompletion ∧
    (evaluate { ordinary with workCompleted := .missing }).acceptanceDuty =
      .missing .completion ∧
    (evaluate { ordinary with workCompleted := .conflict }).acceptanceDuty =
      .conflict .completion ∧
    (evaluate { ordinary with acceptancePerformed := .missing }).acceptance =
      .missing .acceptance ∧
    (evaluate { ordinary with acceptancePerformed := .conflict }).acceptance =
      .conflict .acceptance ∧
    (evaluate { ordinary with
      acceptancePerformed := .no
      acceptanceOpportunity := .no }).acceptance = .notPerformed ∧
    (evaluate { ordinary with
      resultDelivered := .no
      acceptancePerformed := .no
      acceptanceOpportunity := .no }).acceptanceDuty =
      .required := by
  decide

end CnLaw.Semantics.WorkDeliveryAcceptance
