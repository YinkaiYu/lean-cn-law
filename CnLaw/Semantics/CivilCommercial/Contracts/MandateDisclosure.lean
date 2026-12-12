import Init

/-!
# 民法典第926条：委托合同中的披露、介入、选择与抗辩

法源：《中华人民共和国民法典》，2020年5月28日通过，
2021年1月1日起施行。
https://ipc.court.gov.cn/zh-cn/news/view-371.html
库内语料：corpus/civil_code_contracts.md 第1547—1551行。

适用域：已经查明委托关系及所涉合同的订立。
第二款沿用第一款自己名义订约、第三人订约时不知道代理关系的
上下文前提；这是本模型的体系解释边界，不是第二款独立明文。

第一款分别核验因第三人原因对委托人不履行义务、披露义务、
实际披露以及委托人的介入资格。拒绝缔约例外限制介入资格，
不据此免除披露义务，也不扩张到第二款。

第二款分别核验因委托人原因对第三人不履行义务、披露义务、
实际披露及第三人的选择资格。首次有效选定后不得改选。

第三款区分实际介入与实际选定委托人，不以资格代替行使行为。
抗辩结果仅表示允许援用的抗辩来源，不证明具体抗辩存在或成立。

缺证、冲突及待评价均不等于已否定。实际披露作为“因此”路径
的保守核验条件，不裁判通过其他途径获知身份能否产生同等效果。
不判断合同效力、权利实际存在、赔偿、追认或第925条直接约束。
-/

namespace CnLaw.Semantics.MandateDisclosure

/-- 外部核验状态；不由材料数量自动推定。 -/
inductive Evidence where
  | established
  | refuted
  | missing
  | conflict
  | requiresAssessment
  deriving Repr, DecidableEq

/-- 合取核验：确定阻却优先，其余依次保留冲突、缺证、待评价。
    此顺序仅为计算约定，不是法定证据优先规则。 -/
def both : Evidence → Evidence → Evidence
  | .refuted, _ => .refuted
  | _, .refuted => .refuted
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .missing, _ => .missing
  | _, .missing => .missing
  | .requiresAssessment, _ => .requiresAssessment
  | _, .requiresAssessment => .requiresAssessment
  | .established, .established => .established

/-- 仅反转已经确定的命题，不反转未决证据状态。 -/
def flipEvidence : Evidence → Evidence
  | .established => .refuted
  | .refuted => .established
  | .missing => .missing
  | .conflict => .conflict
  | .requiresAssessment => .requiresAssessment

structure Case where
  ownName : Evidence
  unawareAtConclusion : Evidence
  nonperformanceToPrincipal : Evidence
  thirdPartyCause : Evidence
  disclosedThirdToPrincipal : Evidence
  wouldRefuseIfKnown : Evidence
  nonperformanceToThird : Evidence
  principalCause : Evidence
  disclosedPrincipalToThird : Evidence
  deriving Repr, DecidableEq

/-- 两款共用的适用域；不从事后知情反推订约时状态。 -/
def commonScope (c : Case) : Evidence :=
  both c.ownName c.unawareAtConclusion

/-- 第926条第1款：受托人向委托人披露第三人的义务。 -/
def dutyToPrincipal (c : Case) : Evidence :=
  both (commonScope c)
    (both c.nonperformanceToPrincipal c.thirdPartyCause)

/-- 第926条第1款：委托人行使受托人对第三人权利的资格。
    wouldRefuseIfKnown 指订约时若知道该委托人即不会订约。 -/
def interventionRight (c : Case) : Evidence :=
  both
    (both (dutyToPrincipal c) c.disclosedThirdToPrincipal)
    (flipEvidence c.wouldRefuseIfKnown)

/-- 第926条第2款：受托人向第三人披露委托人的义务。 -/
def dutyToThird (c : Case) : Evidence :=
  both (commonScope c)
    (both c.nonperformanceToThird c.principalCause)

/-- 第926条第2款：第三人在本条路径下的选择资格。 -/
def choiceRight (c : Case) : Evidence :=
  both (dutyToThird c) c.disclosedPrincipalToThird

inductive Counterparty where
  | agent
  | principal
  deriving Repr, DecidableEq

/-- chosen 表示已核定的首次有效选定，而非仅有选择意愿。
    noneYet 表示已核定尚未选定，不等于缺少选定记录。 -/
inductive Selection where
  | noneYet
  | chosen (party : Counterparty)
  | missing
  | conflict
  | requiresAssessment
  deriving Repr, DecidableEq

inductive SelectionDecision where
  | selected
  | unchanged
  | changeForbidden
  | unavailable
  | pending (reason : Evidence)
  deriving Repr, DecidableEq

structure SelectionResult where
  state : Selection
  decision : SelectionDecision
  deriving Repr, DecidableEq

/-- 第926条第2款：首次选定及不可改选。
    right 用于核验首次选择资格；既有有效选定不会因再次核验
    资格时证据变化而被此函数自动撤销。 -/
def select (right : Evidence) (old : Selection)
    (target : Counterparty) : SelectionResult :=
  match old with
  | .chosen party =>
    ⟨.chosen party,
      if party = target then .unchanged else .changeForbidden⟩
  | .noneYet =>
    match right with
    | .established => ⟨.chosen target, .selected⟩
    | .refuted => ⟨.noneYet, .unavailable⟩
    | .missing => ⟨.noneYet, .pending .missing⟩
    | .conflict => ⟨.noneYet, .pending .conflict⟩
    | .requiresAssessment =>
      ⟨.noneYet, .pending .requiresAssessment⟩
  | .missing => ⟨.missing, .pending .missing⟩
  | .conflict => ⟨.conflict, .pending .conflict⟩
  | .requiresAssessment =>
    ⟨.requiresAssessment, .pending .requiresAssessment⟩

/-- 实际有效选定委托人的核验结果。 -/
def chosenPrincipal : Selection → Evidence
  | .chosen .principal => .established
  | .chosen .agent => .refuted
  | .noneYet => .refuted
  | .missing => .missing
  | .conflict => .conflict
  | .requiresAssessment => .requiresAssessment

/-- 第926条第3款的三种抗辩来源。
    established 仅确认该来源依法可以援用。 -/
structure DefenseRoutes where
  -- 第三人向委托人援用第三人对受托人的抗辩
  thirdAgainstAgent : Evidence
  -- 委托人向第三人援用委托人对受托人的抗辩
  principalAgainstAgent : Evidence
  -- 委托人向第三人援用受托人对第三人的抗辩
  agentAgainstThird : Evidence
  deriving Repr, DecidableEq

/-- actualExercise 是委托人实际行使受托人对第三人权利的事实。
    selection 是经核验的有效选定历史，可由 select 的 state 更新。
    既有有效选定与其他外部事实的跨时一致性由外部核验。 -/
def defenseRoutes (c : Case) (actualExercise : Evidence)
    (selection : Selection) : DefenseRoutes :=
  ⟨both (interventionRight c) actualExercise,
    chosenPrincipal selection,
    chosenPrincipal selection⟩

-- 基础核验性质

theorem both_established_iff (a b : Evidence) :
    both a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem both_refuted_right (a : Evidence) :
    both a .refuted = .refuted := by
  cases a <;> rfl

theorem both_established_left (a : Evidence) :
    both .established a = a := by
  cases a <;> rfl

theorem flip_established_iff (a : Evidence) :
    flipEvidence a = .established ↔ a = .refuted := by
  cases a <;> decide

theorem flip_preserves_unresolved :
    flipEvidence .missing = .missing ∧
    flipEvidence .conflict = .conflict ∧
    flipEvidence .requiresAssessment = .requiresAssessment := by
  exact ⟨rfl, rfl, rfl⟩

-- 两方向披露义务及介入、选择资格

theorem common_scope_iff (c : Case) :
    commonScope c = .established ↔
      c.ownName = .established ∧
      c.unawareAtConclusion = .established := by
  simp [commonScope, both_established_iff]

theorem duty_to_principal_iff (c : Case) :
    dutyToPrincipal c = .established ↔
      c.ownName = .established ∧
      c.unawareAtConclusion = .established ∧
      c.nonperformanceToPrincipal = .established ∧
      c.thirdPartyCause = .established := by
  simp [dutyToPrincipal, commonScope,
    both_established_iff, and_assoc]

theorem duty_to_third_iff (c : Case) :
    dutyToThird c = .established ↔
      c.ownName = .established ∧
      c.unawareAtConclusion = .established ∧
      c.nonperformanceToThird = .established ∧
      c.principalCause = .established := by
  simp [dutyToThird, commonScope,
    both_established_iff, and_assoc]

theorem intervention_right_iff (c : Case) :
    interventionRight c = .established ↔
      dutyToPrincipal c = .established ∧
      c.disclosedThirdToPrincipal = .established ∧
      c.wouldRefuseIfKnown = .refuted := by
  simp [interventionRight, both_established_iff,
    flip_established_iff, and_assoc]

theorem choice_right_iff (c : Case) :
    choiceRight c = .established ↔
      dutyToThird c = .established ∧
      c.disclosedPrincipalToThird = .established := by
  simp [choiceRight, both_established_iff]

/-- 共用前提未确认，两个披露义务均不能确定成立。 -/
theorem scope_unconfirmed_no_duties (c : Case)
    (h : commonScope c ≠ .established) :
    dutyToPrincipal c ≠ .established ∧
    dutyToThird c ≠ .established := by
  simp [dutyToPrincipal, dutyToThird,
    both_established_iff, h]

/-- 披露行为及拒绝缔约例外不改变两个披露义务。 -/
theorem duties_independent_of_disclosures_and_exception
    (c : Case) (a b e : Evidence) :
    dutyToPrincipal
      { c with disclosedThirdToPrincipal := a, disclosedPrincipalToThird := b, wouldRefuseIfKnown := e } = dutyToPrincipal c ∧
    dutyToThird
      { c with disclosedThirdToPrincipal := a, disclosedPrincipalToThird := b, wouldRefuseIfKnown := e } = dutyToThird c := by
  exact ⟨rfl, rfl⟩

/-- 第一款介入资格不由第二款的因果事实及披露事实替代。 -/
theorem intervention_independent_of_second_route
    (c : Case) (n k d : Evidence) :
    interventionRight
      { c with nonperformanceToThird := n, principalCause := k, disclosedPrincipalToThird := d } =
      interventionRight c := by
  rfl

/-- 第二款选择资格不受第一款因果事实、披露及例外影响。 -/
theorem choice_independent_of_first_route
    (c : Case) (n k d e : Evidence) :
    choiceRight
      { c with nonperformanceToPrincipal := n, thirdPartyCause := k, disclosedThirdToPrincipal := d, wouldRefuseIfKnown := e } = choiceRight c := by
  rfl

theorem refusal_blocks_intervention (c : Case)
    (h : c.wouldRefuseIfKnown = .established) :
    interventionRight c = .refuted := by
  simp [interventionRight, h, flipEvidence, both_refuted_right]

theorem missing_third_disclosure_pending (c : Case)
    (hd : dutyToPrincipal c = .established)
    (hx : c.disclosedThirdToPrincipal = .missing)
    (he : c.wouldRefuseIfKnown = .refuted) :
    interventionRight c = .missing := by
  simp [interventionRight, hd, hx, he, flipEvidence, both]

theorem missing_refusal_evidence_pending (c : Case)
    (hd : dutyToPrincipal c = .established)
    (hx : c.disclosedThirdToPrincipal = .established)
    (he : c.wouldRefuseIfKnown = .missing) :
    interventionRight c = .missing := by
  simp [interventionRight, hd, hx, he, flipEvidence, both]

theorem missing_principal_disclosure_pending (c : Case)
    (hd : dutyToThird c = .established)
    (hx : c.disclosedPrincipalToThird = .missing) :
    choiceRight c = .missing := by
  simp [choiceRight, hd, hx, both]

-- 首次选择、保持选择及禁止改选

/-- 对两个候选相对人均成立：无既有选定时，
    首次有效选定当且仅当选择资格已确认。 -/
theorem first_selection_iff (right : Evidence)
    (target : Counterparty) :
    select right .noneYet target =
      ⟨.chosen target, .selected⟩ ↔
      right = .established := by
  cases right <;> cases target <;> decide

theorem same_selection_unchanged (right : Evidence)
    (party : Counterparty) :
    select right (.chosen party) party =
      ⟨.chosen party, .unchanged⟩ := by
  simp [select]

theorem change_selection_forbidden (right : Evidence)
    (party target : Counterparty) (h : party ≠ target) :
    select right (.chosen party) target =
      ⟨.chosen party, .changeForbidden⟩ := by
  simp [select, h]

/-- 首次选择成功后，尝试选择另一方不会改变保存的相对人。 -/
theorem first_selection_then_locked
    (party target : Counterparty) (h : party ≠ target) :
    select .established
      (select .established .noneYet party).state target =
      ⟨.chosen party, .changeForbidden⟩ := by
  simp [select, h]

theorem refuted_choice_unavailable (target : Counterparty) :
    select .refuted .noneYet target =
      ⟨.noneYet, .unavailable⟩ := by
  rfl

theorem unresolved_choice_right_pending (target : Counterparty) :
    select .missing .noneYet target =
      ⟨.noneYet, .pending .missing⟩ ∧
    select .conflict .noneYet target =
      ⟨.noneYet, .pending .conflict⟩ ∧
    select .requiresAssessment .noneYet target =
      ⟨.noneYet, .pending .requiresAssessment⟩ := by
  exact ⟨rfl, rfl, rfl⟩

/-- 既有选定历史未核清时，不能假定尚未选定。 -/
theorem unresolved_selection_history_preserved
    (right : Evidence) (target : Counterparty) :
    select right .missing target =
      ⟨.missing, .pending .missing⟩ ∧
    select right .conflict target =
      ⟨.conflict, .pending .conflict⟩ ∧
    select right .requiresAssessment target =
      ⟨.requiresAssessment, .pending .requiresAssessment⟩ := by
  exact ⟨rfl, rfl, rfl⟩

-- 抗辩来源及实际行为边界

theorem chosen_principal_iff (s : Selection) :
    chosenPrincipal s = .established ↔
      s = .chosen .principal := by
  cases s with
  | noneYet => decide
  | chosen party => cases party <;> decide
  | missing => decide
  | conflict => decide
  | requiresAssessment => decide

/-- 第926条第3款第一句：资格与实际介入必须分别确认。 -/
theorem third_defense_iff (c : Case)
    (actualExercise : Evidence) (s : Selection) :
    (defenseRoutes c actualExercise s).thirdAgainstAgent =
      .established ↔
      interventionRight c = .established ∧
      actualExercise = .established := by
  simp [defenseRoutes, both_established_iff]

/-- 明确尚未实际介入，不产生本条该抗辩来源的确认结果。 -/
theorem no_actual_exercise_no_third_defense
    (c : Case) (s : Selection) :
    (defenseRoutes c .refuted s).thirdAgainstAgent =
      .refuted := by
  simp [defenseRoutes, both_refuted_right]

theorem missing_actual_exercise_pending (c : Case)
    (s : Selection) (h : interventionRight c = .established) :
    (defenseRoutes c .missing s).thirdAgainstAgent =
      .missing := by
  simp [defenseRoutes, h, both_established_left]

/-- 第926条第3款第二句：委托人的两种抗辩来源
    均以第三人实际有效选定委托人为条件。 -/
theorem principal_defenses_iff (c : Case)
    (actualExercise : Evidence) (s : Selection) :
    ((defenseRoutes c actualExercise s).principalAgainstAgent =
      .established ↔ s = .chosen .principal) ∧
    ((defenseRoutes c actualExercise s).agentAgainstThird =
      .established ↔ s = .chosen .principal) := by
  simp [defenseRoutes, chosen_principal_iff]

/-- 仅有选择资格，或者已经选定受托人，均不触发该两种来源。 -/
theorem no_principal_selection_no_principal_defenses
    (c : Case) (actualExercise : Evidence) :
    (defenseRoutes c actualExercise .noneYet).principalAgainstAgent =
      .refuted ∧
    (defenseRoutes c actualExercise .noneYet).agentAgainstThird =
      .refuted ∧
    (defenseRoutes c actualExercise (.chosen .agent)).principalAgainstAgent =
      .refuted ∧
    (defenseRoutes c actualExercise (.chosen .agent)).agentAgainstThird =
      .refuted := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem missing_selection_defenses_pending
    (c : Case) (actualExercise : Evidence) :
    (defenseRoutes c actualExercise .missing).principalAgainstAgent =
      .missing ∧
    (defenseRoutes c actualExercise .missing).agentAgainstThird =
      .missing := by
  exact ⟨rfl, rfl⟩

/-- 第三人的抗辩来源不取决于第二款的选择历史。 -/
theorem third_defense_independent_of_selection
    (c : Case) (a : Evidence) (s t : Selection) :
    (defenseRoutes c a s).thirdAgainstAgent =
      (defenseRoutes c a t).thirdAgainstAgent := by
  rfl

/-- 委托人的两种抗辩来源不取决于第一款是否实际介入。 -/
theorem principal_defenses_independent_of_intervention
    (c d : Case) (a b : Evidence) (s : Selection) :
    (defenseRoutes c a s).principalAgainstAgent =
      (defenseRoutes d b s).principalAgainstAgent ∧
    (defenseRoutes c a s).agentAgainstThird =
      (defenseRoutes d b s).agentAgainstThird := by
  exact ⟨rfl, rfl⟩

-- 可执行验收算例

def firstRouteCase : Case where
  ownName := .established
  unawareAtConclusion := .established
  nonperformanceToPrincipal := .established
  thirdPartyCause := .established
  disclosedThirdToPrincipal := .established
  wouldRefuseIfKnown := .refuted
  nonperformanceToThird := .refuted
  principalCause := .refuted
  disclosedPrincipalToThird := .refuted

def secondRouteCase : Case :=
  { firstRouteCase with
    nonperformanceToPrincipal := .refuted
    thirdPartyCause := .refuted
    disclosedThirdToPrincipal := .refuted
    wouldRefuseIfKnown := .missing
    nonperformanceToThird := .established
    principalCause := .established
    disclosedPrincipalToThird := .established }

-- 正常介入路径，不自动产生第二款选择资格。
example :
    dutyToPrincipal firstRouteCase = .established ∧
    interventionRight firstRouteCase = .established ∧
    choiceRight firstRouteCase = .refuted := by
  decide

-- 拒绝缔约例外阻却介入，但披露义务仍成立。
example :
    let c := { firstRouteCase with wouldRefuseIfKnown := .established }
    dutyToPrincipal c = .established ∧
    interventionRight c = .refuted := by
  decide

-- 明确未披露与实际披露缺证不是同一结果。
example :
    interventionRight
      { firstRouteCase with disclosedThirdToPrincipal := .refuted } =
      .refuted ∧
    interventionRight
      { firstRouteCase with disclosedThirdToPrincipal := .missing } =
      .missing := by
  decide

-- 有不履行但第三人原因被否定，不成立第一款披露义务。
example :
    dutyToPrincipal
      { firstRouteCase with thirdPartyCause := .refuted } =
      .refuted := by
  decide

-- 原因缺证、冲突、待评价分别保留。
example :
    dutyToPrincipal { firstRouteCase with thirdPartyCause := .missing } =
      .missing ∧
    dutyToPrincipal { firstRouteCase with thirdPartyCause := .conflict } =
      .conflict ∧
    dutyToPrincipal
      { firstRouteCase with thirdPartyCause := .requiresAssessment } =
      .requiresAssessment := by
  decide

-- 正常选择路径；第一款例外缺证不阻断第二款。
example :
    dutyToThird secondRouteCase = .established ∧
    choiceRight secondRouteCase = .established ∧
    interventionRight secondRouteCase = .refuted := by
  decide

-- 委托人原因被否定或实际披露缺证。
example :
    dutyToThird { secondRouteCase with principalCause := .refuted } =
      .refuted ∧
    choiceRight
      { secondRouteCase with disclosedPrincipalToThird := .missing } =
      .missing := by
  decide

-- 非自己名义、订约时知情及订约时不知情缺证。
example :
    interventionRight { firstRouteCase with ownName := .refuted } =
      .refuted ∧
    choiceRight { secondRouteCase with unawareAtConclusion := .refuted } =
      .refuted ∧
    interventionRight
      { firstRouteCase with unawareAtConclusion := .missing } =
      .missing ∧
    choiceRight
      { secondRouteCase with unawareAtConclusion := .missing } =
      .missing := by
  decide

-- 两个方向的改选均禁止。
example :
    select (choiceRight secondRouteCase)
      (select (choiceRight secondRouteCase) .noneYet .agent).state
      .principal = ⟨.chosen .agent, .changeForbidden⟩ ∧
    select (choiceRight secondRouteCase)
      (select (choiceRight secondRouteCase) .noneYet .principal).state
      .agent = ⟨.chosen .principal, .changeForbidden⟩ := by
  decide

-- 有介入资格而尚未行使，与实际行使相区别。
example :
    defenseRoutes firstRouteCase .refuted .noneYet =
      ⟨.refuted, .refuted, .refuted⟩ ∧
    defenseRoutes firstRouteCase .established .noneYet =
      ⟨.established, .refuted, .refuted⟩ := by
  decide

-- 实际选定委托人，产生两种而非三种抗辩来源。
example :
    defenseRoutes secondRouteCase .refuted
      (select (choiceRight secondRouteCase) .noneYet .principal).state =
      ⟨.refuted, .established, .established⟩ := by
  decide

-- 选择历史缺证，不等同尚未选定。
example :
    select (choiceRight secondRouteCase) .missing .principal =
      ⟨.missing, .pending .missing⟩ ∧
    defenseRoutes secondRouteCase .refuted .missing =
      ⟨.refuted, .missing, .missing⟩ := by
  decide

end CnLaw.Semantics.MandateDisclosure
