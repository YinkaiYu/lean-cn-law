import CnLaw.Kernel.Basic

/-!
# 深圳工资支付凭证和支付方式违规的处理

《深圳市员工工资支付条例》（2025 年 10 月 30 日第四次修正，2025 年 12 月 5 日施行）
第 52、53 条，见 corpus/shenzhen_wage_payment.md。限条例适用范围内已核实的
单项用人单位违法行为，不处理竞合、追责时效或实际裁量。金额为整数分。
-/

namespace CnLaw.Semantics.ShenzhenWageSanctions

inductive Violation where
  | payrollTable      -- 未按规定制作或者保存工资支付表
  | paySlip           -- 未按规定向员工提供工资清单
  | cashSignature     -- 现金发薪未将工资支付表提供给员工签收
  | belowMinimum
  | deductionOrDelay  -- 克扣或者无故拖欠员工工资
  | nonMonetary
  deriving DecidableEq, Repr

/-- 第 52 条和第 53 条均须责令限期改正，第 52 条另有警告。 -/
inductive Initial where
  | warningAndDeadline
  | deadline
  deriving DecidableEq, Repr

def initial : Violation → Initial
  | .payrollTable | .paySlip | .cashSignature => .warningAndDeadline
  | .belowMinimum | .deductionOrDelay | .nonMonetary => .deadline

theorem warning_iff (v : Violation) : initial v = .warningAndDeadline ↔
    v = .payrollTable ∨ v = .paySlip ∨ v = .cashSignature := by
  cases v <;> decide

/-- 第 53 条第 2 款中依法责令加付赔偿金的列举范围。其他法律条件另核。 -/
def additionalOrder : Violation → Bool
  | .belowMinimum | .deductionOrDelay => true
  | _ => false

theorem additional_iff (v : Violation) : additionalOrder v = true ↔
    v = .belowMinimum ∨ v = .deductionOrDelay := by
  cases v <;> decide

theorem deadline_without_additional_iff (v : Violation) :
    initial v = .deadline ∧ additionalOrder v = false ↔ v = .nonMonetary := by
  cases v <;> decide

/-- 截止时的改正情况。逾期事实由外部核实，不从当前是否已改正倒推。 -/
inductive Correction where
  | notYetDue | timely | overdueUncorrected | unknown
  deriving DecidableEq, Repr

inductive Power where
  | inactive
  | review
  | mayFine
  | mayFineBySeverity
  deriving DecidableEq, Repr

/-- 人力资源主管部门罚款权限。两档均保留裁量，第 53 条明示视情节轻重。 -/
def power (v : Violation) : Correction → Power
  | .unknown => .review
  | .notYetDue | .timely => .inactive
  | .overdueUncorrected =>
    match initial v with
    | .warningAndDeadline => .mayFine
    | .deadline => .mayFineBySeverity

theorem power_iff (v : Violation) (c : Correction) :
    (power v c = .mayFine ↔ c = .overdueUncorrected ∧ initial v = .warningAndDeadline) ∧
    (power v c = .mayFineBySeverity ↔ c = .overdueUncorrected ∧ initial v = .deadline) ∧
    (power v c = .review ↔ c = .unknown) ∧
    (power v c = .inactive ↔ c = .notYetDue ∨ c = .timely) := by
  cases c <;> cases h : initial v <;> simp [power, h]

def lowerFen (v : Violation) : Nat :=
  match initial v with
  | .warningAndDeadline => 2000000
  | .deadline => 3000000

def upperFen : Nat := 5000000

/-- 只查拟罚金额及逾期要件。金额越界即可排除，金额在区间内但逾期事实未明才返回 none。
some true 仍不要求实际罚款。 -/
def checkFine (v : Violation) (c : Correction) (fen : Nat) : Option Bool :=
  if fen < lowerFen v ∨ upperFen < fen then some false
  else match power v c with
    | .review => none
    | .inactive => some false
    | .mayFine | .mayFineBySeverity => some true

theorem checkFine_iff (v : Violation) (c : Correction) (x : Nat) :
    checkFine v c x = some true ↔ c = .overdueUncorrected ∧ lowerFen v ≤ x ∧ x ≤ upperFen := by
  cases c <;> cases h : initial v <;> simp [checkFine, power, h] <;> omega

theorem review_iff (v : Violation) (c : Correction) (x : Nat) :
    checkFine v c x = none ↔ c = .unknown ∧ lowerFen v ≤ x ∧ x ≤ upperFen := by
  cases c <;> cases h : initial v <;> simp [checkFine, power, h] <;> grind

theorem rejected_iff (v : Violation) (c : Correction) (x : Nat) :
    checkFine v c x = some false ↔
      x < lowerFen v ∨ upperFen < x ∨ c = .notYetDue ∨ c = .timely := by
  cases c <;> cases h : initial v <;> simp [checkFine, power, h] <;> omega

theorem endpoints (v : Violation) :
    checkFine v .overdueUncorrected (lowerFen v) = some true ∧
    checkFine v .overdueUncorrected upperFen = some true := by
  cases v <;> decide

theorem invalid_amounts (v : Violation) (c : Correction) :
    checkFine v c 0 = some false ∧
    checkFine v c (lowerFen v - 1) = some false ∧
    checkFine v c (upperFen + 1) = some false := by
  cases v <;> cases c <;> decide

/-- 逾期未改时，精确刻画两类行为的罚款金额差集。 -/
theorem fine_gap_iff (records pay : Violation)
    (h₁ : initial records = .warningAndDeadline) (h₂ : initial pay = .deadline) (x : Nat) :
    (checkFine records .overdueUncorrected x = some true ∧
      checkFine pay .overdueUncorrected x = some false) ↔ 2000000 ≤ x ∧ x < 3000000 := by
  simp [checkFine_iff, rejected_iff, lowerFen, upperFen, h₁, h₂]
  omega

theorem additional_does_not_imply_fine (v : Violation) (h : additionalOrder v = true) (x : Nat) :
    initial v = .deadline ∧ checkFine v .timely x = some false := by
  rw [additional_iff] at h
  rcases h with rfl | rfl <;> simp [initial, rejected_iff]

example : checkFine .cashSignature .unknown 2000000 = none := rfl
example : checkFine .belowMinimum .unknown 2999999 = some false := rfl
example : checkFine .deductionOrDelay .notYetDue 4000000 = some false := rfl

def demoOutput : IO Unit := do
  let records := checkFine .paySlip .overdueUncorrected 2000000
  let nonCash := checkFine .nonMonetary .overdueUncorrected 2000000
  IO.println s!"深圳工资支付条例第52、53条，逾期未改拟罚2万元，未提供工资清单在区间内 {records == some true}，实物发薪在区间内 {nonCash == some true}。加付赔偿金列举项，实物发薪 {additionalOrder .nonMonetary}，低于最低工资 {additionalOrder .belowMinimum}"

end CnLaw.Semantics.ShenzhenWageSanctions
