import CnLaw.Kernel.Interpretation

/-!
# 《海事诉讼特别程序法》第 86 条（2000-07-01 起施行）

全国骨架 CnLawNational.S.Procedural.S005.s_86。限已确认适用本条的船舶检验或估价，
包括法释〔2003〕3号第 60 条所指的其他海事海商案件。固定同一机构或个人、事项和时点。
a 为国家授权，p 为专业资格。两项均由外部核定，none 表示未查明。
以下仅检验主体条件和该主体所作结论的排除事由，不判定最终采纳。
-/

namespace CnLaw.Semantics.MaritimeEligibility

open CnLaw.Interpretation

private def either : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- 首句，按两条途径理解“其他具有专业资格”，只判断是否满足承担主体条件。 -/
def meetsRequirement (a p : Option Bool) : Option Bool := either a p

/-- 次句，按两个否定分别作用的文义假设，任一项确定欠缺即排除。 -/
def literalExclusion (a p : Option Bool) : Option Bool :=
  either (a.map Bool.not) (p.map Bool.not)

/-- 对照假设，若次句只排除两条途径均不满足者。 -/
def jointAbsenceExclusion (a p : Option Bool) : Option Bool :=
  (meetsRequirement a p).map Bool.not

theorem requirement_spec (a p : Option Bool) :
    (meetsRequirement a p = some true ↔ a = some true ∨ p = some true) ∧
    (meetsRequirement a p = some false ↔ a = some false ∧ p = some false) ∧
    (meetsRequirement a p = none ↔
      (a = none ∨ p = none) ∧ a ≠ some true ∧ p ≠ some true) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

theorem literal_spec (a p : Option Bool) :
    (literalExclusion a p = some true ↔ a = some false ∨ p = some false) ∧
    (literalExclusion a p = some false ↔ a = some true ∧ p = some true) ∧
    (literalExclusion a p = none ↔
      (a = none ∨ p = none) ∧ a ≠ some false ∧ p ≠ some false) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

theorem joint_absence_spec (a p : Option Bool) :
    (jointAbsenceExclusion a p = some true ↔ a = some false ∧ p = some false) ∧
    (jointAbsenceExclusion a p = some false ↔ meetsRequirement a p = some true) ∧
    (jointAbsenceExclusion a p = none ↔ meetsRequirement a p = none) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

/-- 两道门槛同时触发恰在已查明仅具其一时。未查明的事实不能充当此类反例。 -/
theorem overlap_iff (a p : Option Bool) :
    (meetsRequirement a p = some true ∧ literalExclusion a p = some true) ↔
      (a = some true ∧ p = some false) ∨ (a = some false ∧ p = some true) := by
  rcases a with _ | (_ | _) <;> rcases p with _ | (_ | _) <;> decide

/-- 两个分支只比较已查明的同一对事实，结论均指是否触发本项排除事由。 -/
def literal : Candidate (Bool × Bool) where
  id := "maritime-86-literal"
  provisionId := "cn_09_005#art86"
  methods := [.literal]
  basis := { kind := .doctrinalOpinion
             sourceTitle := "第86条次句的文义假设（#449 第1项）"
             scopeNote := "待复核，法释〔2003〕3号第60条仅扩展适用范围" }
  status := .unverified
  applies := fun _ => True
  holds := fun (a, p) => literalExclusion (some a) (some p) = some true

def jointAbsence : Candidate (Bool × Bool) where
  id := "maritime-86-joint-absence"
  provisionId := literal.provisionId
  methods := [.systematic]
  basis := { kind := .counterfactualOrDraft
             sourceTitle := "以第86条首句两条途径均不满足为排除条件的假设对照" }
  status := .counterfactual
  applies := fun _ => True
  holds := fun (a, p) => jointAbsenceExclusion (some a) (some p) = some true

theorem both_outside_current_rules : literal.isCurrent = false ∧ jointAbsence.isCurrent = false := by
  decide

/-- 由外部限定可行域。若授权与资格总是同真同假，则没有分歧见证。 -/
theorem disagreement_iff (feasible : Bool × Bool → Prop) :
    DisagreeOn feasible literal.holds jointAbsence.holds ↔
      feasible (true, false) ∨ feasible (false, true) := by
  simp [DisagreeOn, Prod.exists, Bool.exists_bool, literal, jointAbsence,
    literalExclusion, jointAbsenceExclusion, meetsRequirement, either, or_comm]

/-- 四格依次列出承担主体条件、文义排除和对照排除。中间两格反驳“满足首句就免于文义排除”。 -/
theorem four_cases :
    let row := fun a p : Bool =>
      (meetsRequirement (some a) (some p), literalExclusion (some a) (some p),
       jointAbsenceExclusion (some a) (some p))
    row false false = (some false, some true, some true) ∧
    row true false = (some true, some true, some false) ∧
    row false true = (some true, some true, some false) ∧
    row true true = (some true, some false, some false) := by
  decide

end CnLaw.Semantics.MaritimeEligibility
