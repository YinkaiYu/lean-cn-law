import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part003

/-! 《民法典》第730、733、734条。
限有效租赁合同及已核定的外部事实。
区分不定期认定、解除通知、届满返还、续用与优先承租。 -/
namespace CnLaw.Semantics.LeaseExpiry

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_730.live "" = true ∧
    sec_733.live "" = true ∧
    sec_734.live "" = true := by decide

/-- 已确认成立、不成立或尚待核定。缺证不等于否定。 -/
inductive Fact where
  | yes | no | unknown
  deriving DecidableEq, Repr

private def both : Fact → Fact → Fact
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

private def negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

/-- 第730条前段。unclear 指未约定或约定不明确；
unresolved 指依第510条仍不能确定租赁期限。
否定结果仅表示本条认定路径不成立。 -/
def term730 (unclear unresolved : Fact) : Fact :=
  both unclear unresolved

theorem indefinite_iff (a b : Fact) :
    term730 a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

theorem indefinite_excluded_iff (a b : Fact) :
    term730 a b = .no ↔ a = .no ∨ b = .no := by
  cases a <;> cases b <;> decide

theorem indefinite_pending_iff (a b : Fact) :
    term730 a b = .unknown ↔
      a ≠ .no ∧ b ≠ .no ∧
      (a = .unknown ∨ b = .unknown) := by
  cases a <;> cases b <;> decide

inductive Termination where
  | mayTerminateNoticeSatisfied
  | mayTerminateNoticeUnsatisfied
  | mayTerminateNoticePending
  | outsideIndefinite
  | pending
  deriving DecidableEq, Repr

/-- 第730条后段。不定期租赁已核定时，
任一方可随时解除，但须提前合理期限通知对方。
notice 评价该项通知义务，不直接判断合同已解除。
不定期状态亦可来自第734条第1款等其他依据。 -/
def termination (indefinite notice : Fact) : Termination :=
  match indefinite, notice with
  | .yes, .yes => .mayTerminateNoticeSatisfied
  | .yes, .no => .mayTerminateNoticeUnsatisfied
  | .yes, .unknown => .mayTerminateNoticePending
  | .no, _ => .outsideIndefinite
  | .unknown, _ => .pending

theorem termination_notice_cases :
    termination .yes .yes = .mayTerminateNoticeSatisfied ∧
    termination .yes .no = .mayTerminateNoticeUnsatisfied ∧
    termination .yes .unknown = .mayTerminateNoticePending := by
  decide

theorem termination_scope (i n : Fact) :
    (termination i n = .outsideIndefinite ↔ i = .no) ∧
    (termination i n = .pending ↔ i = .unknown) := by
  cases i <;> cases n <;> decide

theorem termination_satisfied_iff (i n : Fact) :
    termination i n = .mayTerminateNoticeSatisfied ↔
      i = .yes ∧ n = .yes := by
  cases i <;> cases n <;> decide

inductive Continuation where
  | originalIndefinite
  | notTriggered
  | pending
  deriving DecidableEq, Repr

/-- 第734条第1款。objection 指出租人对届满续用
提出的相关异议，须按观察时点依法核定。
原合同继续有效，但租赁期限为不定期。 -/
def continuation (expired used objection : Fact) : Continuation :=
  match both (both expired used) (negate objection) with
  | .yes => .originalIndefinite
  | .no => .notTriggered
  | .unknown => .pending

theorem continuation_iff (e u o : Fact) :
    continuation e u o = .originalIndefinite ↔
      e = .yes ∧ u = .yes ∧ o = .no := by
  cases e <;> cases u <;> cases o <;> decide

theorem continuation_excluded_iff (e u o : Fact) :
    continuation e u o = .notTriggered ↔
      e = .no ∨ u = .no ∨ o = .yes := by
  cases e <;> cases u <;> cases o <;> decide

theorem continuation_pending_iff (e u o : Fact) :
    continuation e u o = .pending ↔
      e ≠ .no ∧ u ≠ .no ∧ o ≠ .yes ∧
      (e = .unknown ∨ u = .unknown ∨ o = .unknown) := by
  cases e <;> cases u <;> cases o <;> decide

inductive ReturnDuty where
  | notExpired
  | continuing
  | due
  | pending
  deriving DecidableEq, Repr

/-- 第733条第1句，结合第734条第1款。
仅判断原租期届满时的返还义务；
法定续用成立时不因原租期届满认定返还到期。
不涵盖其他独立的返还事由或新的租赁约定。 -/
def returnDuty (expired used objection : Fact) : ReturnDuty :=
  match expired with
  | .no => .notExpired
  | .unknown => .pending
  | .yes =>
    match continuation expired used objection with
    | .originalIndefinite => .continuing
    | .notTriggered => .due
    | .pending => .pending

theorem return_due_iff (e u o : Fact) :
    returnDuty e u o = .due ↔
      e = .yes ∧ (u = .no ∨ o = .yes) := by
  cases e <;> cases u <;> cases o <;> decide

theorem continued_no_return_due (e u o : Fact) :
    returnDuty e u o = .continuing ↔
      continuation e u o = .originalIndefinite := by
  cases e <;> cases u <;> cases o <;> decide

theorem return_not_expired_iff (e u o : Fact) :
    returnDuty e u o = .notExpired ↔ e = .no := by
  cases e <;> cases u <;> cases o <;> decide

theorem return_pending_iff (e u o : Fact) :
    returnDuty e u o = .pending ↔
      e = .unknown ∨
      (e = .yes ∧ continuation e u o = .pending) := by
  cases e <;> cases u <;> cases o <;> decide

/-- 第733条第2句。适用的状态标准及符合性由外部核定。
不是要求租赁物恢复至未经使用的全新状态。 -/
inductive ReturnCondition where
  | agreed (conforms : Fact)
  | nature (conforms : Fact)
  | unknownBasis
  deriving DecidableEq, Repr

def conditionFact : ReturnCondition → Fact
  | .agreed c | .nature c => c
  | .unknownBasis => .unknown

inductive ReturnResult where
  | notAssessed
  | pending
  | outstanding
  | conforming
  | nonconforming
  deriving DecidableEq, Repr

/-- outstanding 仅表示已到期但尚未返还。
不直接判定迟延责任、过错或赔偿金额。 -/
def returnCheck (duty : ReturnDuty) (returned : Fact)
    (condition : ReturnCondition) : ReturnResult :=
  match duty, returned with
  | .due, .yes =>
    match conditionFact condition with
    | .yes => .conforming
    | .no => .nonconforming
    | .unknown => .pending
  | .due, .no => .outstanding
  | .due, .unknown => .pending
  | .pending, _ => .pending
  | _, _ => .notAssessed

def assessReturn (e u o returned : Fact)
    (condition : ReturnCondition) : ReturnResult :=
  returnCheck (returnDuty e u o) returned condition

theorem outstanding_iff (d : ReturnDuty) (r : Fact)
    (c : ReturnCondition) :
    returnCheck d r c = .outstanding ↔
      d = .due ∧ r = .no := by
  cases d <;> cases r <;>
    cases h : conditionFact c <;> simp [returnCheck, h]

theorem return_condition_iff (d : ReturnDuty) (r : Fact)
    (c : ReturnCondition) :
    (returnCheck d r c = .conforming ↔
      d = .due ∧ r = .yes ∧ conditionFact c = .yes) ∧
    (returnCheck d r c = .nonconforming ↔
      d = .due ∧ r = .yes ∧ conditionFact c = .no) := by
  cases d <;> cases r <;>
    cases h : conditionFact c <;> simp [returnCheck, h]

theorem condition_bases (f : Fact) :
    conditionFact (.agreed f) = f ∧
    conditionFact (.nature f) = f := by
  exact ⟨rfl, rfl⟩

theorem continued_return_not_assessed (r : Fact)
    (c : ReturnCondition) :
    assessReturn .yes .yes .no r c = .notAssessed := by
  rfl

theorem returned_unknown_basis :
    returnCheck .due .yes .unknownBasis = .pending := by
  decide

/-- 第734条第2款。房屋承租人在租期届满时
具有以同等条件优先承租的权利。 -/
def priorityRight (expired house : Fact) : Fact :=
  both expired house

/-- 对已经存在的可比较再出租机会，
same 评价承租条件是否同等。
肯定结果仅表示本条同等条件优先主张的要件具备，
不表示已经缔约，也不强制出租人重新出租。 -/
def priorityAtEqual (expired house same : Fact) : Fact :=
  both (priorityRight expired house) same

theorem priority_right_iff (e h : Fact) :
    priorityRight e h = .yes ↔
      e = .yes ∧ h = .yes := by
  cases e <;> cases h <;> decide

theorem priority_equal_iff (e h s : Fact) :
    priorityAtEqual e h s = .yes ↔
      e = .yes ∧ h = .yes ∧ s = .yes := by
  cases e <;> cases h <;> cases s <;> decide

theorem priority_excluded_iff (e h s : Fact) :
    priorityAtEqual e h s = .no ↔
      e = .no ∨ h = .no ∨ s = .no := by
  cases e <;> cases h <;> cases s <;> decide

theorem priority_pending_iff (e h s : Fact) :
    priorityAtEqual e h s = .unknown ↔
      e ≠ .no ∧ h ≠ .no ∧ s ≠ .no ∧
      (e = .unknown ∨ h = .unknown ∨ s = .unknown) := by
  cases e <;> cases h <;> cases s <;> decide

/-- 两款效果分列，任何一项不作为另一项的前提。 -/
def expiryEffects (e u o h s : Fact) : Continuation × Fact :=
  (continuation e u o, priorityAtEqual e h s)

theorem objection_switch (s : Fact) :
    expiryEffects .yes .yes .no .yes s =
      (.originalIndefinite, priorityAtEqual .yes .yes s) ∧
    expiryEffects .yes .yes .yes .yes s =
      (.notTriggered, priorityAtEqual .yes .yes s) := by
  exact ⟨rfl, rfl⟩

theorem equal_terms_switch (o : Fact) :
    expiryEffects .yes .yes o .yes .yes =
      (continuation .yes .yes o, .yes) ∧
    expiryEffects .yes .yes o .yes .no =
      (continuation .yes .yes o, .no) ∧
    priorityRight .yes .yes = .yes := by
  exact ⟨rfl, rfl, rfl⟩

-- 第730条：第510条补充成功与失败分别核验。
example :
    term730 .yes .yes = .yes ∧
    term730 .yes .no = .no ∧
    term730 .yes .unknown = .unknown ∧
    termination (term730 .yes .yes) .no =
      .mayTerminateNoticeUnsatisfied := by decide

-- 异议单变量切换，同等条件保持不变。
example :
    expiryEffects .yes .yes .no .yes .yes =
      (.originalIndefinite, .yes) ∧
    expiryEffects .yes .yes .yes .yes .yes =
      (.notTriggered, .yes) ∧
    expiryEffects .yes .yes .unknown .yes .yes =
      (.pending, .yes) := by decide

-- 同等条件单变量切换，无异议续用保持不变。
example :
    expiryEffects .yes .yes .no .yes .no =
      (.originalIndefinite, .no) ∧
    expiryEffects .yes .yes .no .yes .unknown =
      (.originalIndefinite, .unknown) := by decide

-- 不续用或非房屋，不产生另一条路径的当然排除。
example :
    expiryEffects .yes .no .no .yes .yes =
      (.notTriggered, .yes) ∧
    expiryEffects .yes .yes .no .no .yes =
      (.originalIndefinite, .no) := by decide

-- 返还状态、未返还、续用与缺证。
example :
    assessReturn .yes .no .no .yes (.agreed .yes) =
      .conforming ∧
    assessReturn .yes .no .no .yes (.nature .no) =
      .nonconforming ∧
    assessReturn .yes .no .no .no .unknownBasis =
      .outstanding ∧
    assessReturn .yes .yes .no .no .unknownBasis =
      .notAssessed ∧
    assessReturn .yes .yes .unknown .no .unknownBasis =
      .pending ∧
    assessReturn .no .no .no .no .unknownBasis =
      .notAssessed := by decide

def demoOutput : IO Unit := do
  IO.println s!"无异议续用：{repr (expiryEffects .yes .yes .no .yes .yes)}"
  IO.println s!"提出异议：{repr (expiryEffects .yes .yes .yes .yes .yes)}"
  IO.println s!"条件不同：{repr (expiryEffects .yes .yes .no .yes .no)}"

end CnLaw.Semantics.LeaseExpiry
