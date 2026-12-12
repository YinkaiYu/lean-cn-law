import CnLaw.Semantics.Social.LaborContract.AnnualLeave

/-!
# 企业职工年休假排除事由 / Annual leave exclusions
《职工带薪年休假条例》（国务院令第514号，2008-01-01施行）第2至4条；
《企业职工带薪年休假实施办法》（人社部令第1号，2008-09-18施行）第2至4、7、8条。
限适用办法且连续工作资格已核定者。累计工龄按已满年数，病假按核定累计整月，
不作日月换算；同一年度内按同一工龄档、同一事假工资认定比较，不裁断跨档争议。
寒暑假仅比较全年法定档位，不裁断新进单位等折算情形。noDeduction 指单位按照规定不扣工资。
later.sickMonths 是年末累计核定整月减享受时累计核定整月，不能分段独立取整。
Use differences of cumulative month counts, not separately rounded intervals.
仅判明排除事由，不推定最终资格、部分休假是否属已享受或已休天数应追回。
-/

namespace CnLaw.Semantics.AnnualLeaveExclusion

open CnLaw.Semantics.AnnualLeave

/-- 累计不足一年不选档。 -/
def bandFor (years : Nat) : Option AnnualLeaveBand :=
  if years = 0 then none else if years < 10 then some .five
  else if years < 20 then some .ten else some .fifteen

def sickLimit : AnnualLeaveBand → Nat
  | .five => 2
  | .ten => 3
  | .fifteen => 4

theorem bands_exact (y : Nat) :
    (bandFor y = none ↔ y = 0) ∧
    (bandFor y = some .five ↔ 1 ≤ y ∧ y < 10) ∧
    (bandFor y = some .ten ↔ 10 ≤ y ∧ y < 20) ∧
    (bandFor y = some .fifteen ↔ 20 ≤ y) := by
  unfold bandFor
  by_cases hz : y = 0
  · simp [hz]
  by_cases ht : y < 10 <;> by_cases hw : y < 20 <;> simp [hz, ht, hw] <;> omega

/-- 未休时以全年累计为前段、后段为零；已休时以享受时点切分同一年度。 -/
structure Leave where
  personalDays : Nat
  sickMonths : Nat

/-- 条例第4条各项的当年事由。holiday 为依法享受的寒暑假天数。 -/
def currentGround (b : AnnualLeaveBand) (holiday : Nat) (noDeduction : Bool)
    (total : Leave) : Bool :=
  decide (b.days < holiday ∨ (20 ≤ total.personalDays ∧ noDeduction = true) ∨
    sickLimit b ≤ total.sickMonths)

/-- 办法第8条：分项判断年度内又出现，不能只比较两时点的总布尔值。 -/
def nextGround (b : AnnualLeaveBand) (enjoyed noDeduction : Bool)
    (prior later : Leave) : Bool :=
  enjoyed && decide ((noDeduction = true ∧ prior.personalDays < 20 ∧
    20 ≤ prior.personalDays + later.personalDays) ∨
    (prior.sickMonths < sickLimit b ∧ sickLimit b ≤ prior.sickMonths + later.sickMonths))

theorem holiday_only (b : AnnualLeaveBand) (h : Nat) (paid : Bool) :
    (currentGround b h paid ⟨0, 0⟩ = true ↔ b.days < h) ∧
    nextGround b true paid ⟨0, 0⟩ ⟨0, 0⟩ = false := by
  cases b <;> simp [currentGround, nextGround, sickLimit]

theorem personal_exact (b : AnnualLeaveBand) (paid : Bool) (p d : Nat) :
    nextGround b true paid ⟨p, 0⟩ ⟨d, 0⟩ = true ↔
      paid = true ∧ p < 20 ∧ 20 ≤ p + d := by
  cases b <;> simp [nextGround, sickLimit]

theorem sickness_exact (b : AnnualLeaveBand) (paid : Bool) (p d : Nat) :
    nextGround b true paid ⟨0, p⟩ ⟨0, d⟩ = true ↔
      p < sickLimit b ∧ sickLimit b ≤ p + d := by
  simp [nextGround]

theorem not_enjoyed (b : AnnualLeaveBand) (paid : Bool) (p d : Leave) :
    nextGround b false paid p d = false := by simp [nextGround]

theorem next_implies_current_ground (b : AnnualLeaveBand) (h : Nat) (used paid : Bool)
    (p d : Leave) (hn : nextGround b used paid p d = true) :
    currentGround b h paid ⟨p.personalDays + d.personalDays, p.sickMonths + d.sickMonths⟩ = true := by
  simp [nextGround] at hn
  simp [currentGround]
  rcases hn.2 with ⟨hp, _, hd⟩ | ⟨_, hs⟩
  · exact Or.inr (Or.inl ⟨hd, hp⟩)
  · exact Or.inr (Or.inr hs)

example : nextGround .five true true ⟨19, 0⟩ ⟨0, 0⟩ = false := by decide
example : nextGround .five true true ⟨19, 0⟩ ⟨1, 0⟩ = true := by decide
example : nextGround .ten true true ⟨20, 2⟩ ⟨0, 1⟩ = true := by decide
example : nextGround .fifteen true true ⟨19, 3⟩ ⟨1, 1⟩ = true := by decide

end CnLaw.Semantics.AnnualLeaveExclusion
