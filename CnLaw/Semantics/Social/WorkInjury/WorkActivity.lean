import CnLaw.Kernel.Basic

/-!
# 工作活动受伤、因工外出期间与个人活动受伤

《最高人民法院关于审理工伤保险行政案件若干问题的规定》
（法释〔2014〕9 号，2014 年 9 月 1 日施行）第 4、5 条，
见 corpus/work_injury_admin_interp.md。逐项核验社会保险行政部门已作的特定认定
是否具有这两条规定的司法支持依据。未命中不能推出法院应支持相反认定。
-/

namespace CnLaw.Semantics.WorkActivity

inductive Support where
  | supported
  | notShown       -- 未命中本条列举的支持依据
  | review         -- 仍有影响结果的待查事实
  deriving DecidableEq, Repr

/-- 第 4 条以已发生伤害为前提。nonWorkProved 是对用人单位或者社会保险行政部门
有无证据证明非工作原因的外部核验，none 不能当作没有证据。其他事实已查明。 -/
structure Injury where
  duringWork : Bool
  atWorkplace : Bool
  nonWorkProved : Option Bool
  employerEvent : Bool
  otherEntityEvent : Bool
  assignedToEvent : Bool
  reasonableArea : Bool
  betweenDutySites : Bool
  dueToWork : Bool
  otherDutyRelated : Bool

/-- 第 4 条第 2 至 4 项。参加活动一项不借用其他项的时间或区域条件。 -/
def independent (i : Injury) : Bool :=
  i.employerEvent || (i.otherEntityEvent && i.assignedToEvent) ||
    (i.duringWork && i.reasonableArea &&
      ((i.betweenDutySites && i.dueToWork) || i.otherDutyRelated))

/-- 行政部门认定工伤。即使第 1 项的证据待查，其他项仍可单独成立。 -/
def recognition (i : Injury) : Support :=
  if independent i then .supported
  else if i.duringWork && i.atWorkplace then
    match i.nonWorkProved with
    | some false => .supported
    | some true => .notShown
    | none => .review
  else .notShown

theorem independent_iff (i : Injury) :
    independent i = true ↔ i.employerEvent = true ∨
      (i.otherEntityEvent = true ∧ i.assignedToEvent = true) ∨
      (i.duringWork = true ∧ i.reasonableArea = true ∧
        ((i.betweenDutySites = true ∧ i.dueToWork = true) ∨ i.otherDutyRelated = true)) := by
  simp [independent, or_assoc, and_assoc]

theorem recognition_iff (i : Injury) :
    recognition i = .supported ↔ independent i = true ∨
      (i.duringWork = true ∧ i.atWorkplace = true ∧ i.nonWorkProved = some false) := by
  unfold recognition
  simp only [Bool.and_eq_true]
  grind

theorem evidence_review_iff (i : Injury) :
    recognition i = .review ↔ independent i = false ∧ i.duringWork = true ∧
      i.atWorkplace = true ∧ i.nonWorkProved = none := by
  unfold recognition
  simp only [Bool.and_eq_true]
  grind

/-- 控制第 2 至 4 项均不成立，仅改变非工作原因的证明状态。 -/
theorem evidence_distinction (i : Injury) (h₁ : independent i = false)
    (h₂ : i.duringWork = true) (h₃ : i.atWorkplace = true) :
    recognition {i with nonWorkProved := none} = .review ∧
    recognition {i with nonWorkProved := some false} = .supported ∧
    recognition {i with nonWorkProved := some true} = .notShown := by
  simp [recognition, independent, h₂, h₃] at *
  grind

theorem event_suffices (i : Injury)
    (h : i.employerEvent = true ∨ (i.otherEntityEvent = true ∧ i.assignedToEvent = true)) :
    recognition i = .supported := by
  rw [recognition_iff, independent_iff]
  grind

/-- 其他单位举办活动时，单纯参加不替代单位指派。 -/
theorem outside_event_iff (i : Injury) (h₁ : i.employerEvent = false)
    (h₂ : i.otherEntityEvent = true) (h₃ : i.duringWork = false) :
    recognition i = .supported ↔ i.assignedToEvent = true := by
  simp [recognition_iff, independent_iff, h₁, h₂, h₃]

/-- 第 3 项的独立检验，排除工作场所内、参加活动和其他履职情形。 -/
theorem between_sites_iff (i : Injury) (h₁ : i.atWorkplace = false)
    (h₂ : i.employerEvent = false) (h₃ : i.otherEntityEvent = false)
    (h₄ : i.otherDutyRelated = false) :
    recognition i = .supported ↔ i.duringWork = true ∧ i.reasonableArea = true ∧
      i.betweenDutySites = true ∧ i.dueToWork = true := by
  simp [recognition_iff, independent_iff, h₁, h₂, h₃, h₄]

/-- 第 5 条第 1 款。后两项分别指受指派外出学习或开会、因工作需要的其他外出活动。 -/
structure Period where
  outsideWorkplace : Bool
  dutyRelated : Bool
  assigned : Bool
  requiredByWork : Bool
  assignedAwayToStudyOrMeet : Bool
  otherWorkRequiredTrip : Bool

/-- 行政部门认定因工外出期间。全部事实已核实。 -/
def away (p : Period) : Bool :=
  (p.outsideWorkplace && p.dutyRelated && (p.assigned || p.requiredByWork)) ||
    p.assignedAwayToStudyOrMeet || p.otherWorkRequiredTrip

theorem away_iff (p : Period) :
    away p = true ↔
      (p.outsideWorkplace = true ∧ p.dutyRelated = true ∧
        (p.assigned = true ∨ p.requiredByWork = true)) ∨
      p.assignedAwayToStudyOrMeet = true ∨ p.otherWorkRequiredTrip = true := by
  simp [away, and_assoc, or_assoc]

theorem work_need_without_assignment (p : Period)
    (h₁ : p.outsideWorkplace = true) (h₂ : p.dutyRelated = true)
    (h₃ : p.requiredByWork = true) : away {p with assigned := false} = true := by
  simp [away, h₁, h₂, h₃]

/-- 第 5 条第 2 款，行政部门不认定工伤。期间已由外部认定，可以独立于上款输入。
unrelated 指个人活动与工作或相应的受指派外出学习、开会无关。
第二个输入只表示伤害是否发生在个人活动中。 -/
def denial (duringAway : Option Bool) (injuredInPersonalActivity : Bool)
    (unrelated : Option Bool) : Support :=
  if !injuredInPersonalActivity || duringAway == some false || unrelated == some false then
    .notShown
  else if duringAway == some true && unrelated == some true then .supported
  else .review

theorem denial_iff (d u : Option Bool) (p : Bool) :
    denial d p u = .supported ↔ d = some true ∧ p = true ∧ u = some true := by
  simp [denial]
  grind

theorem denial_review_iff (d u : Option Bool) (p : Bool) :
    denial d p u = .review ↔ p = true ∧ d ≠ some false ∧ u ≠ some false ∧
      (d = none ∨ u = none) := by
  simp [denial]
  grind [cases Option, cases Bool]

/-- 两个支持结论可以并存，分别针对期间与该期间内另一次个人活动所受的伤害。 -/
theorem meeting_and_personal_activity (p : Period) (h : p.assignedAwayToStudyOrMeet = true) :
    away p = true ∧ denial (some true) true (some true) = .supported ∧
    denial (some true) true none = .review ∧
    denial (some true) true (some false) = .notShown := by
  simp [away, h, denial]

private def workplace : Injury :=
  ⟨true, true, none, false, false, false, false, false, false, false⟩

example : recognition workplace = .review := rfl
example : recognition {workplace with nonWorkProved := some false} = .supported := rfl
example : recognition {workplace with nonWorkProved := some true} = .notShown := rfl
example : recognition {workplace with employerEvent := true} = .supported := rfl

def demoOutput : IO Unit := do
  let meeting : Period := ⟨true, true, true, true, true, false⟩
  let personal := denial (some true) true (some true)
  let uncertain := denial (some true) true none
  IO.println s!"工伤行政案件规定第5条，指派外出开会支持认定因工外出期间 {away meeting}，期间无关个人活动受伤支持不认定工伤 {personal == .supported}，关联性不明须复核 {uncertain == .review}"

end CnLaw.Semantics.WorkActivity
