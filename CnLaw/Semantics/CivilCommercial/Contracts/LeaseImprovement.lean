import Init

/-!
# 民法典第 715 条：改善、增设与出租人的救济

本模块针对同一租赁物的改善和增设分别判断。行为、同意及可归责损失
由外部查明；租赁关系和行为定性为输入前提。房屋装修特别结算另核。
-/

namespace CnLaw.Semantics.LeaseImprovement

/-- 金额以整数分表示。损失输入应已核实归因；零表示已查明无该项损失。 -/
structure ChangeFacts where
  occurred : Option Bool
  consented : Option Bool
  tenantExpenseFen : Option Nat
  attributableLessorLossFen : Option Nat
  deriving DecidableEq, Repr

/-- 无同意时，恢复原状的请求基础成立；赔偿分支仍须核实损失。
两个救济是条文规定的备选路径，具体适用和数额由外部判断。 -/
inductive ChangeAssessment where
  | occurrencePending
  | noChange
  | consentPending
  | permitted
  | restorationGround (lossFen : Option Nat)
  deriving DecidableEq, Repr

/-- 依第 715 条分流，同意必须覆盖本项行为。 -/
def assessChange (facts : ChangeFacts) : ChangeAssessment :=
  match facts.occurred with
  | none => .occurrencePending
  | some false => .noChange
  | some true =>
    match facts.consented with
    | none => .consentPending
    | some true => .permitted
    | some false => .restorationGround facts.attributableLessorLossFen

/-- 同一租赁物中，两个行为的事实与同意范围应分别查明。 -/
def assessLease (improvement addition : ChangeFacts) : ChangeAssessment × ChangeAssessment :=
  (assessChange improvement, assessChange addition)

theorem no_change (facts : ChangeFacts) (h : facts.occurred = some false) :
    assessChange facts = .noChange := by
  simp [assessChange, h]

theorem missing_occurrence (facts : ChangeFacts) (h : facts.occurred = none) :
    assessChange facts = .occurrencePending := by
  simp [assessChange, h]

theorem missing_consent (facts : ChangeFacts)
    (hAct : facts.occurred = some true) (hConsent : facts.consented = none) :
    assessChange facts = .consentPending := by
  simp [assessChange, hAct, hConsent]

theorem permitted_iff (facts : ChangeFacts) :
    assessChange facts = .permitted ↔
      facts.occurred = some true ∧ facts.consented = some true := by
  cases facts with
  | mk occurred consented expense loss =>
    cases occurred with
    | none => simp [assessChange]
    | some occurred =>
      cases occurred <;> cases consented with
      | none => simp [assessChange]
      | some consented => cases consented <;> simp [assessChange]

theorem restoration_ground_iff (facts : ChangeFacts) (loss : Option Nat) :
    assessChange facts = .restorationGround loss ↔
      facts.occurred = some true ∧ facts.consented = some false ∧
        facts.attributableLessorLossFen = loss := by
  cases facts with
  | mk occurred consented expense actualLoss =>
    cases occurred with
    | none => simp [assessChange]
    | some occurred =>
      cases occurred <;> cases consented with
      | none => simp [assessChange]
      | some consented => cases consented <;> simp [assessChange]

theorem expense_irrelevant (facts : ChangeFacts) (expense : Option Nat) :
    assessChange { facts with tenantExpenseFen := expense } = assessChange facts := rfl

theorem addition_independent (improvement otherImprovement addition : ChangeFacts) :
    (assessLease improvement addition).2 = (assessLease otherImprovement addition).2 := rfl

theorem improvement_independent (improvement addition otherAddition : ChangeFacts) :
    (assessLease improvement addition).1 = (assessLease improvement otherAddition).1 := rfl

private def unauthorized : ChangeFacts := ⟨some true, some false, some 50000, none⟩

example :
    assessLease { unauthorized with consented := some true } unauthorized =
      (.permitted, .restorationGround none) := by decide

example :
    assessLease { unauthorized with consented := none }
      { unauthorized with attributableLessorLossFen := some 12000 } =
      (.consentPending, .restorationGround (some 12000)) := by decide

example :
    assessLease { unauthorized with occurred := none }
      { unauthorized with attributableLessorLossFen := some 0 } =
      (.occurrencePending, .restorationGround (some 0)) := by decide

example : assessChange { unauthorized with occurred := some false } = .noChange := by decide

end CnLaw.Semantics.LeaseImprovement
