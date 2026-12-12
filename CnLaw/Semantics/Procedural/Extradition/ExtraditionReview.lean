import Init.Omega

/-!
# 《引渡法》第 25、26 条：报请复核与提出意见的日期

仅比较相对日。假设作出后宣读、报请后完成本轮复核，允许同日；
不要求宣读与报请之间有固定先后。首日是否计入只改变末日，
假设触发事件后当日即可行动。不推定意见到达、等待义务或复核结果。
-/

namespace CnLaw.Semantics.ExtraditionReview

/-- 第 25 条第 1 款的两类裁定均须报请。仅第一类且本人不服时适用第 2 款。 -/
inductive Ruling where
  | eligible
  | noExtradition
  deriving DecidableEq

def reportEnd (made : Nat) (countFirst : Bool) : Nat :=
  made + (if countFirst then 6 else 7)

def opinionEnd (readDay : Nat) (countFirst : Bool) : Nat :=
  readDay + (if countFirst then 9 else 10)

def timelyReport (made reported : Nat) (countFirst : Bool) : Prop :=
  made ≤ reported ∧ reported ≤ reportEnd made countFirst

/-- 提出人限被请求引渡人及其委托的中国律师，向最高人民法院提出。 -/
def timelyOpinion (r : Ruling) (objects : Bool) (readDay submitted : Nat)
    (countFirst : Bool) : Prop :=
  r = .eligible ∧ objects = true ∧ readDay ≤ submitted ∧ submitted ≤ opinionEnd readDay countFirst

/-- 即使延后宣读，两种独立计日选择下，按时报请也严格早于意见末日。 -/
theorem report_before_opinion_end (made readDay reported : Nat) (rc oc : Bool)
    (h : made ≤ readDay) (ht : timelyReport made reported rc) :
    reported < opinionEnd readDay oc := by
  unfold timelyReport reportEnd at ht
  unfold opinionEnd
  cases rc <;> cases oc <;> simp at * <;> omega

/-- 期内尚有严格晚于本轮复核完成的意见日，当且仅当适用第 2 款且完成日早于末日。
完成日等于末日时，同日仍可在期内，但日序无法判别日内先后。 -/
theorem later_opinion_iff (r : Ruling) (objects : Bool) (readDay finished : Nat) (oc : Bool) :
    (∃ day, timelyOpinion r objects readDay day oc ∧ finished < day) ↔
      r = .eligible ∧ objects = true ∧ finished < opinionEnd readDay oc := by
  constructor
  · rintro ⟨day, ⟨hr, ho, _, he⟩, hf⟩
    exact ⟨hr, ho, Nat.lt_of_lt_of_le hf he⟩
  · rintro ⟨hr, ho, hf⟩
    exact ⟨opinionEnd readDay oc, ⟨hr, ho, Nat.le_add_right _ _, Nat.le_refl _⟩, hf⟩

/-- 固定作出、宣读、报请及意见日，仅改变完成日即可得到两种严格次序。
取作出日为 0、宣读日为 0 或 2，分别得到 1/3/2 或 13、3/5/4 或 15。 -/
theorem contrasting_schedules (made readDay : Nat) (rc oc : Bool)
    (h : made ≤ readDay) (hd : readDay ≤ made + 5) :
    timelyReport made (readDay + 1) rc ∧
    timelyOpinion .eligible true readDay (readDay + 3) oc ∧
    readDay + 1 < readDay + 2 ∧ readDay + 2 < readDay + 3 ∧
    readDay + 3 < readDay + 13 ∧ opinionEnd readDay oc < readDay + 13 := by
  cases rc <;> cases oc <;>
    simp [timelyReport, timelyOpinion, reportEnd, opinionEnd] <;> omega

theorem deadline_boundaries (made readDay : Nat) (rc oc : Bool) :
    timelyReport made (reportEnd made rc) rc ∧
    ¬ timelyReport made (reportEnd made rc + 1) rc ∧
    timelyOpinion .eligible true readDay (opinionEnd readDay oc) oc ∧
    ¬ timelyOpinion .eligible true readDay (opinionEnd readDay oc + 1) oc := by
  simp [timelyReport, timelyOpinion, reportEnd, opinionEnd]

/-- 同日提出与完成均落在末日，既不能说提出日较早，也不能说较晚。 -/
theorem same_day (readDay finished submitted : Nat) (oc : Bool)
    (hf : finished = opinionEnd readDay oc) (hs : submitted = finished) :
    timelyOpinion .eligible true readDay submitted oc ∧
    ¬ submitted < finished ∧ ¬ finished < submitted := by
  subst submitted finished
  simp [timelyOpinion, opinionEnd]

instance (made reported : Nat) (rc : Bool) : Decidable (timelyReport made reported rc) := by
  unfold timelyReport
  infer_instance

instance (r : Ruling) (objects : Bool) (readDay submitted : Nat) (oc : Bool) :
    Decidable (timelyOpinion r objects readDay submitted oc) := by
  unfold timelyOpinion
  infer_instance

def demoOutput : IO Unit := do
  let made := 0
  let readDay := 0
  let reported := 1
  let submitted := 3
  IO.println "《引渡法》第25条：假设被请求引渡人不服符合引渡条件的裁定，两个首日均不计入。"
  IO.println s!"  第{made}日作出，第{readDay}日宣读，第{reported}日报请，第{submitted}日提出意见。"
  if timelyReport made reported false ∧ timelyOpinion .eligible true readDay submitted false then
    IO.println "  报请和提出意见均在期内。"
    for finished in [2, 3, 13] do
      let order := if finished < submitted then "意见在复核完成后提出"
        else if finished = submitted then "同日提出意见，先后未定" else "意见在复核完成前提出"
      IO.println s!"  第{finished}日完成复核，{order}。"
  else
    IO.println "  报请或提出意见不满足示例的适用条件或期限。"

end CnLaw.Semantics.ExtraditionReview
