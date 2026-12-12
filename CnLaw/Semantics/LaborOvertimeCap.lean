import CnLaw.Kernel.Basic

/-!
# CnLaw.Semantics.LaborOvertimeCap — 劳动法第四十一条的工时上限

来源：`corpus/labor_law.md` 第四十一条（对照 `lexifina/china-law`: `法律/劳动法`）。

第四十一条给出两个各自独立的许可上限：

1. 一般情形：每日延长工作时间不得超过一小时；
2. 特殊原因：在保障劳动者身体健康的条件下每日不得超过三小时，**但是每月不得超过三十六小时**。

本条只建模「延长工作时间的时长上限」这一可计算部分。它不判定某个具体安排是否属于
"生产经营需要"、是否"经与工会和劳动者协商"、是否属于第四十二条的例外情形，也不
处理综合计算工时制与不定时工作制的适用。第四十二条仅作为"免于第四十一条限制"的
开关建模，免于限制不等于自动合法。

与 `CnLaw.Semantics.LaborOvertime`（第四十四条加班费）互补：那边算钱，这边算时长。
-/

namespace CnLaw.Semantics.LaborOvertimeCap

/-- 一般情形每日延长上限（小时）。 -/
def dailyGeneralCap : Nat := 1

/-- 特殊原因每日延长上限（小时）。 -/
def dailySpecialCap : Nat := 3

/-- 每月延长上限（小时）。 -/
def monthlyCap : Nat := 36

/-- 公历月最长 31 天，用于判断"每日一小时"能否在整月持续而不触碰月上限。 -/
def maxMonthDays : Nat := 31

/-- 一个月的加班安排：加班天数与每个加班日的延长小时数。 -/
structure MonthBudget where
  overtimeDays : Nat
  hoursPerDay : Nat
  deriving DecidableEq, Repr

/-- 当月延长工作时间的总小时数。 -/
def totalHours (b : MonthBudget) : Nat := b.overtimeDays * b.hoursPerDay

/-- 符合第四十一条：每日不超过三小时，且整月不超过三十六小时。 -/
def lawful (b : MonthBudget) : Bool :=
  (b.hoursPerDay ≤ dailySpecialCap) && (totalHours b ≤ monthlyCap)

/-- 第四十二条的例外开关：为真时不受第四十一条时长限制。 -/
structure OvertimeOrder where
  budget : MonthBudget
  exemptUnderArt42 : Bool
  deriving DecidableEq, Repr

/-- 是否落在第四十一条的时长约束内。免于限制不等于自动合法。 -/
def withinArt41 (o : OvertimeOrder) : Bool :=
  if o.exemptUnderArt42 then true else lawful o.budget

/-! ## 一、两个上限的算术关系 -/

/-- 月上限恰好等于十二个"每日三小时"的满额日。 -/
theorem monthly_cap_is_twelve_special_days :
    monthlyCap = dailySpecialCap * 12 := by decide

/-- 若按特殊原因每日三小时安排，一个月的加班天数最多十二天；第十三天即触碰月上限。 -/
theorem special_cap_day_bound (b : MonthBudget)
    (h : lawful b = true) (hd : b.hoursPerDay = dailySpecialCap) :
    b.overtimeDays ≤ 12 := by
  simp only [lawful, totalHours, hd, dailySpecialCap, monthlyCap, Bool.and_eq_true,
    decide_eq_true_eq] at h
  omega

/-- 反过来，只要加班天数不超过十二天且每日三小时，就落在第四十一条之内。 -/
theorem special_cap_day_bound_converse (b : MonthBudget)
    (hd : b.hoursPerDay = dailySpecialCap) (h : b.overtimeDays ≤ 12) :
    lawful b = true := by
  simp only [lawful, totalHours, hd, dailySpecialCap, monthlyCap, Bool.and_eq_true,
    decide_eq_true_eq]
  omega

/-- 一般情形每日一小时：任何公历月的满月加班都不会触碰三十六小时上限。 -/
theorem general_cap_never_exceeds (b : MonthBudget)
    (hd : b.hoursPerDay = dailyGeneralCap) (hdays : b.overtimeDays ≤ maxMonthDays) :
    totalHours b ≤ monthlyCap := by
  simp only [totalHours, hd, dailyGeneralCap, maxMonthDays, monthlyCap] at hdays ⊢
  omega

/-- 于是"每日一小时"在第四十一条下恒合法，无论当月加班多少天。 -/
theorem general_cap_always_lawful (b : MonthBudget)
    (hd : b.hoursPerDay = dailyGeneralCap) (hdays : b.overtimeDays ≤ maxMonthDays) :
    lawful b = true := by
  have htotal := general_cap_never_exceeds b hd hdays
  simp only [lawful, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨?_, ?_⟩
  · simp [hd, dailyGeneralCap, dailySpecialCap]
  · simpa [monthlyCap] using htotal

/-! ## 二、断崖：二十二个工作日按每日三小时安排即超限 -/

/-- 二十二个工作日、每日三小时合计六十六小时，超过月上限三十小时。 -/
theorem full_month_special_total : totalHours ⟨22, 3⟩ = 66 := by decide

/-- 该安排不合法：每日上限与月上限在满月情形下不能同时满足。 -/
theorem full_month_special_unlawful : lawful ⟨22, 3⟩ = false := by decide

/-- 同一事实的命题形式：二十二天每日三小时必然突破月上限。 -/
theorem full_month_special_exceeds : ¬ (totalHours ⟨22, 3⟩ ≤ monthlyCap) := by decide

/-- 允许的最大满额天数为十二天；十三天即越界。 -/
theorem thirteen_days_exceeds : ¬ (totalHours ⟨13, 3⟩ ≤ monthlyCap) := by decide

/-- 十二天每日三小时恰好用满上限，未越界。 -/
theorem twelve_days_at_cap : totalHours ⟨12, 3⟩ = monthlyCap := by decide

/-! ## 三、与第四十二条的关系 -/

/-- 第四十二条情形下不受第四十一条时长限制。 -/
theorem art42_exempt (b : MonthBudget) : withinArt41 ⟨b, true⟩ = true := by
  simp [withinArt41]

/-- 非第四十二条情形仍回到第四十一条的时长判断。 -/
theorem art42_not_exempt (b : MonthBudget) : withinArt41 ⟨b, false⟩ = lawful b := by
  simp [withinArt41]

/-- 免于限制不等于自动合法：第四十二条确实改变评价，存在通过第四十二条、
却在第四十一条下不成立的安排（二十二个工作日、每日三小时）。 -/
theorem exemption_differs_from_art41 :
    ¬ (∀ b : MonthBudget, withinArt41 ⟨b, true⟩ = lawful b) := by
  intro h
  have hsame := h ⟨22, 3⟩
  simp [art42_exempt, full_month_special_unlawful] at hsame

end CnLaw.Semantics.LaborOvertimeCap
