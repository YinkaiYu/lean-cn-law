import Init

/-!
# 民法典第925条：受托人以自己名义订约的直接约束与例外

法源：2020年5月28日通过、2021年1月1日起施行的《中华人民共和国民法典》，
`corpus/civil_code_contracts.md` 第1545行；官方全文：
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

第九百二十五条 受托人以自己的名义，在委托人的授权范围内与第三人订立的合同，第三人在订立合同时知道受托人与委托人之间的代理关系的，该合同直接约束委托人和第三人；但是，有确切证据证明该合同只约束受托人和第三人的除外。

适用域：已经查明委托关系及所涉合同的订立，只核验本条的约束对象分流。
`exclusiveException.established` 指有确切证据证明合同只约束受托人与第三人；
`.refuted` 指经核验该例外不成立，不是未提交材料，也不创设反向举证责任。
材料缺失、相反事实认定冲突及证明力/授权范围等尚待人工评价分别保留。

先核验主规则三个要件：齐备时再分流例外；否则依次报告主规则事实冲突、
已否定要件、缺证、待评价。`reviewIssues` 始终保留全部四项的未决状态，
包括已排除本条时不再决定结论的例外问题。诊断顺序是工作流，不是法定证明规则。
`laterKnowledgeRecorded` 仅表示存在事后知情记录，false 不表示事后不知情。
明确“事后才知道”须另将 `knowledgeAtConclusion` 核定为 `.refuted`；
仅有事后记录不能据此将订约时状态从 `.missing` 改为任何确定值。

不判断合同成立、效力、表见代理、追认或责任金额；不实现第926条披露、介入或选择。
本条不含金额计算，故不添加虚构价款或损失字段。仅作规则核验，不作立法缺陷认定。
-/

namespace CnLaw.Semantics.MandateDirectBinding

/-- 外部核验状态；不是由材料数量自动推算的证明标准。 -/
inductive Evidence where
  | established
  | refuted
  | missing
  | conflict
  | requiresAssessment
  deriving Repr, DecidableEq

/-- 四个需要分别核验的命题。 -/
inductive FactField where
  | ownName
  | authority
  | knowledgeAtConclusion
  | exclusiveException
  deriving Repr, DecidableEq

structure Case where
  ownName : Evidence
  withinAuthority : Evidence
  knowledgeAtConclusion : Evidence
  exclusiveException : Evidence
  laterKnowledgeRecorded : Bool
  deriving Repr, DecidableEq

/-- `outsideArticle925` 仅排除依本条直接确定约束对象，不宣告合同无效。 -/
inductive Outcome where
  | principalAndThirdParty
  | agentAndThirdPartyOnly
  | outsideArticle925
  | missingEvidence
  | conflictingFacts
  | assessmentPending
  deriving Repr, DecidableEq

def coreReady (c : Case) : Bool :=
  c.ownName == .established && c.withinAuthority == .established &&
    c.knowledgeAtConclusion == .established

def coreHas (c : Case) (e : Evidence) : Bool :=
  c.ownName == e || c.withinAuthority == e || c.knowledgeAtConclusion == e

def exceptionOutcome : Evidence → Outcome
  | .established => .agentAndThirdPartyOnly
  | .refuted => .principalAndThirdParty
  | .missing => .missingEvidence
  | .conflict => .conflictingFacts
  | .requiresAssessment => .assessmentPending

/-- 仅用订约时的知情状态；主规则不齐备时不扩张适用本条例外。 -/
def evaluate (c : Case) : Outcome :=
  if coreReady c then exceptionOutcome c.exclusiveException
  else if coreHas c .conflict then .conflictingFacts
  else if coreHas c .refuted then .outsideArticle925
  else if coreHas c .missing then .missingEvidence
  else .assessmentPending

def allFields (c : Case) : List (FactField × Evidence) :=
  [(.ownName, c.ownName), (.authority, c.withinAuthority),
   (.knowledgeAtConclusion, c.knowledgeAtConclusion),
   (.exclusiveException, c.exclusiveException)]

def unresolved : Evidence → Bool
  | .established | .refuted => false
  | .missing | .conflict | .requiresAssessment => true

/-- 无论主结论如何，完整保留缺证、冲突和待人工评价项目。 -/
def reviewIssues (c : Case) : List (FactField × Evidence) :=
  (allFields c).filter fun item => unresolved item.2

structure ReviewResult where
  outcome : Outcome
  issues : List (FactField × Evidence)
  deriving Repr, DecidableEq

def review (c : Case) : ReviewResult := ⟨evaluate c, reviewIssues c⟩

/-- 三个主规则要件必须分别已经确认，不能由知情单独替代授权。 -/
theorem coreReady_iff (c : Case) :
    coreReady c = true ↔ c.ownName = .established ∧
      c.withinAuthority = .established ∧ c.knowledgeAtConclusion = .established := by
  simp [coreReady, Bool.and_eq_true, and_assoc]

/-- 主规则的精确充要条件；例外缺证不被当作经核验不成立。 -/
theorem direct_binding_iff (c : Case) :
    evaluate c = .principalAndThirdParty ↔
      coreReady c = true ∧ c.exclusiveException = .refuted := by
  unfold evaluate
  split
  · cases c.exclusiveException <;> simp_all [exceptionOutcome]
  · simp_all only [Bool.not_eq_true]
    split
    · simp
    · split
      · simp
      · split <;> simp

/-- 有确切证据的例外也在本条主规则的适用域内核验。 -/
theorem exclusive_exception_iff (c : Case) :
    evaluate c = .agentAndThirdPartyOnly ↔
      coreReady c = true ∧ c.exclusiveException = .established := by
  unfold evaluate
  split
  · cases c.exclusiveException <;> simp_all [exceptionOutcome]
  · simp_all only [Bool.not_eq_true]
    split
    · simp
    · split
      · simp
      · split <;> simp

/-- 直接约束须同时具备自己名义、授权范围内及订约时知情。 -/
theorem direct_binding_requires_all_three (c : Case)
    (h : evaluate c = .principalAndThirdParty) :
    c.ownName = .established ∧ c.withinAuthority = .established ∧
      c.knowledgeAtConclusion = .established :=
  (coreReady_iff c).mp ((direct_binding_iff c).mp h).1

/-- 主规则未齐备时，两个确定的约束对象结论均不能推出。 -/
theorem core_unready_no_binding (c : Case) (h : coreReady c = false) :
    evaluate c ≠ .principalAndThirdParty ∧ evaluate c ≠ .agentAndThirdPartyOnly := by
  simp [direct_binding_iff, exclusive_exception_iff, h]

/-- 不是以自己名义订约时，不由本条判定约束对象。 -/
theorem not_own_name_no_binding (c : Case) (h : c.ownName = .refuted) :
    evaluate c ≠ .principalAndThirdParty ∧ evaluate c ≠ .agentAndThirdPartyOnly := by
  apply core_unready_no_binding
  simp [coreReady, h]

/-- 超越授权不能仅凭第三人知道代理关系而适用本条。 -/
theorem outside_authority_no_binding (c : Case) (h : c.withinAuthority = .refuted) :
    evaluate c ≠ .principalAndThirdParty ∧ evaluate c ≠ .agentAndThirdPartyOnly := by
  apply core_unready_no_binding
  simp [coreReady, h]

/-- 订约时不知道代理关系时不适用本条的直接约束及其例外。 -/
theorem not_known_at_conclusion_no_binding (c : Case)
    (h : c.knowledgeAtConclusion = .refuted) :
    evaluate c ≠ .principalAndThirdParty ∧ evaluate c ≠ .agentAndThirdPartyOnly := by
  apply core_unready_no_binding
  simp [coreReady, h]

/-- 任一主规则要件未确认，均不得输出确定的约束对象。 -/
theorem unestablished_core_no_binding (c : Case)
    (h : c.ownName ≠ .established ∨ c.withinAuthority ≠ .established ∨
      c.knowledgeAtConclusion ≠ .established) :
    evaluate c ≠ .principalAndThirdParty ∧ evaluate c ≠ .agentAndThirdPartyOnly := by
  apply core_unready_no_binding
  cases h with
  | inl h => simp [coreReady, h]
  | inr h =>
    cases h with
    | inl h => simp [coreReady, h]
    | inr h => simp [coreReady, h]

/-- 例外处于三类未决状态中的任一种时，不能默认为例外成立或不存在。 -/
theorem unresolved_exception_no_binding (c : Case)
    (h : unresolved c.exclusiveException = true) :
    evaluate c ≠ .principalAndThirdParty ∧ evaluate c ≠ .agentAndThirdPartyOnly := by
  cases he : c.exclusiveException <;>
    simp_all [unresolved, direct_binding_iff, exclusive_exception_iff]

/-- 主规则齐备时，例外缺证精确返回缺证。 -/
theorem missing_exception_pending (c : Case) (hc : coreReady c = true)
    (he : c.exclusiveException = .missing) : evaluate c = .missingEvidence := by
  simp [evaluate, hc, he, exceptionOutcome]

/-- 主规则齐备时，例外事实冲突精确返回冲突。 -/
theorem conflicting_exception_pending (c : Case) (hc : coreReady c = true)
    (he : c.exclusiveException = .conflict) : evaluate c = .conflictingFacts := by
  simp [evaluate, hc, he, exceptionOutcome]

/-- 主规则齐备而证明力待人工评价时，不自动裁定“确切证据”。 -/
theorem unassessed_exception_pending (c : Case) (hc : coreReady c = true)
    (he : c.exclusiveException = .requiresAssessment) :
    evaluate c = .assessmentPending := by
  simp [evaluate, hc, he, exceptionOutcome]

/-- 不齐备的主规则出现冲突时优先报告冲突，不把冲突当作否定。 -/
theorem core_conflict_reported (c : Case) (hc : coreReady c = false)
    (h : coreHas c .conflict = true) : evaluate c = .conflictingFacts := by
  simp [evaluate, hc, h]

/-- 主规则要件已被否定且无主规则冲突时，仅输出不属本条确认路径。 -/
theorem refuted_core_outside (c : Case) (hc : coreReady c = false)
    (hn : coreHas c .conflict = false) (hr : coreHas c .refuted = true) :
    evaluate c = .outsideArticle925 := by
  simp [evaluate, hc, hn, hr]

/-- 没有冲突或已否定要件时，主规则缺证不被归入已否定。 -/
theorem missing_core_pending (c : Case) (hc : coreReady c = false)
    (hn : coreHas c .conflict = false) (hr : coreHas c .refuted = false)
    (hm : coreHas c .missing = true) : evaluate c = .missingEvidence := by
  simp [evaluate, hc, hn, hr, hm]

/-- 无冲突、否定和缺证但主规则仍不齐备时，保留人工评价。 -/
theorem unassessed_core_pending (c : Case) (hc : coreReady c = false)
    (hn : coreHas c .conflict = false) (hr : coreHas c .refuted = false)
    (hm : coreHas c .missing = false) : evaluate c = .assessmentPending := by
  simp [evaluate, hc, hn, hr, hm]

/-- 同一核定输入下，主规则与仅约束受托人和第三人的例外互斥。 -/
theorem direct_and_exception_exclusive (c : Case) :
    ¬ (evaluate c = .principalAndThirdParty ∧ evaluate c = .agentAndThirdPartyOnly) := by
  intro ⟨h, hx⟩
  rw [h] at hx
  cases hx

/-- 改变事后知情记录既不补足订约时要件，也不改变待核诊断。 -/
theorem later_knowledge_irrelevant (c : Case) (later : Bool) :
    review { c with laterKnowledgeRecorded := later } = review c := by
  rfl

/-- 完整诊断列表当且仅当该输入项目属于缺证、冲突或待人工评价。 -/
theorem review_issues_exact (c : Case) (field : FactField) (e : Evidence) :
    (field, e) ∈ (review c).issues ↔
      (field, e) ∈ allFields c ∧ unresolved e = true := by
  simp [review, reviewIssues, List.mem_filter]

/-- 已排除本条也不删除例外的未决记录。 -/
theorem unresolved_exception_retained (c : Case)
    (h : unresolved c.exclusiveException = true) :
    (.exclusiveException, c.exclusiveException) ∈ (review c).issues := by
  simp [review_issues_exact, allFields, h]

/-- 用于验收及非空性见证的主规则齐备输入。 -/
def readyCase (e : Evidence) (later : Bool) : Case :=
  ⟨.established, .established, .established, e, later⟩

/-- 对任意事后记录，例外的五种核验状态逐一产生不同的正确分流。 -/
theorem ready_cases_all_exception_states (later : Bool) :
    evaluate (readyCase .refuted later) = .principalAndThirdParty ∧
    evaluate (readyCase .established later) = .agentAndThirdPartyOnly ∧
    evaluate (readyCase .missing later) = .missingEvidence ∧
    evaluate (readyCase .conflict later) = .conflictingFacts ∧
    evaluate (readyCase .requiresAssessment later) = .assessmentPending := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 任意例外状态下，“明确事后才知道”均不由第925条确认约束对象。 -/
theorem only_later_known_outside (e : Evidence) :
    evaluate { readyCase e true with knowledgeAtConclusion := .refuted } =
      .outsideArticle925 := by
  rfl

/-- 仅有事后知情记录、订约时缺证时，仍须补核订约时状态。 -/
theorem later_record_alone_pending (e : Evidence) :
    evaluate { readyCase e true with knowledgeAtConclusion := .missing } =
      .missingEvidence := by
  rfl

/-- 任意例外状态及事后记录下，明确授权外不进入本条主规则或例外。 -/
theorem authority_outside_case (e : Evidence) (later : Bool) :
    evaluate { readyCase e later with withinAuthority := .refuted } =
      .outsideArticle925 := by
  rfl

/-- 任意例外状态及事后记录下，非自己名义签约不进入本条。 -/
theorem other_name_case (e : Evidence) (later : Bool) :
    evaluate { readyCase e later with ownName := .refuted } = .outsideArticle925 := by
  rfl

/-- 所有输出均有实际可构造输入，包含主规则、例外及四类边界结果。 -/
theorem all_outcomes_inhabited (outcome : Outcome) :
    ∃ c : Case, evaluate c = outcome := by
  cases outcome with
  | principalAndThirdParty => exact ⟨readyCase .refuted false, rfl⟩
  | agentAndThirdPartyOnly => exact ⟨readyCase .established false, rfl⟩
  | outsideArticle925 =>
    exact ⟨{ readyCase .refuted false with withinAuthority := .refuted }, rfl⟩
  | missingEvidence => exact ⟨readyCase .missing false, rfl⟩
  | conflictingFacts => exact ⟨readyCase .conflict false, rfl⟩
  | assessmentPending => exact ⟨readyCase .requiresAssessment false, rfl⟩

/-- 主规则三个位置的缺证、冲突、待评价分支均非空。 -/
theorem core_review_boundaries (later : Bool) :
    evaluate { readyCase .refuted later with ownName := .missing } = .missingEvidence ∧
    evaluate { readyCase .refuted later with withinAuthority := .conflict } = .conflictingFacts ∧
    evaluate { readyCase .refuted later with knowledgeAtConclusion := .requiresAssessment } =
      .assessmentPending := by
  exact ⟨rfl, rfl, rfl⟩

/-- 混合异常保留两个未决项目；确定的否定要件不等于例外已经核清。 -/
theorem mixed_review_preserves_diagnostics :
    review { readyCase .missing true with
      ownName := .refuted, withinAuthority := .requiresAssessment } =
      ⟨.outsideArticle925,
        [(.authority, .requiresAssessment), (.exclusiveException, .missing)]⟩ := by
  rfl

def outcomeZh : Outcome → String
  | .principalAndThirdParty => "直接约束委托人与第三人"
  | .agentAndThirdPartyOnly => "确切证据例外：只约束受托人与第三人"
  | .outsideArticle925 => "不由第925条确认约束对象"
  | .missingEvidence => "缺证待核"
  | .conflictingFacts => "事实冲突待核"
  | .assessmentPending => "待人工评价"

def demoOutput : IO Unit := do
  IO.println "民法典第925条：自己名义订约的约束对象（#1531）"
  for (label, c) in [
      ("授权内、订约时知情、例外经核验不成立", readyCase .refuted false),
      ("确切证据证明只约束受托人与第三人", readyCase .established false),
      ("例外材料缺失", readyCase .missing false),
      ("例外事实冲突", readyCase .conflict false),
      ("证明力待评价", readyCase .requiresAssessment false),
      ("授权外", { readyCase .refuted false with withinAuthority := .refuted }),
      ("明确事后才知道", { readyCase .refuted true with knowledgeAtConclusion := .refuted }),
      ("只有事后知情记录", { readyCase .refuted true with knowledgeAtConclusion := .missing })] do
    IO.println s!"  {label}：{outcomeZh (evaluate c)}；待核项目={repr (reviewIssues c)}"

end CnLaw.Semantics.MandateDirectBinding
