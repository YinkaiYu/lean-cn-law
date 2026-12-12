import CnLawNational.S.Economic.S054

/-!
# 新能源汽车购置税的两期优惠和乘用车限额

《车辆购置税法》第 3–7 条、第 9 条第 2 款及财政部、税务总局、工业和信息化部
公告 2023 年第 10 号第一至三项。限境内首次购买自用、设驾驶座、按人民币计价的
应税新能源汽车，不涉及其他优惠或明显偏低需核定的价格。
输入金额为分，税额用固定分母 20 的有理数表示，保留舍入前的精确值。
-/

namespace CnLaw.Semantics.NevPurchaseRelief
open CnLawNational.S.Economic.S054

theorem source_locations :
    [Loc.mk s_3 "1" (some 0), ⟨s_4, "1", some 0⟩, ⟨s_5, "1", some 0⟩,
     ⟨s_6, "1", some 0⟩, ⟨s_7, "1", some 0⟩, ⟨s_9, "2", some 1⟩].all
      Loc.inForce = true ∧ [1, 1] ∈ s_6.childPaths := by
  decide

inductive Period where
  | exemption
  | reduction
  deriving DecidableEq, Repr

/-- 两期均按完整公历年划分。输入为有效购置凭证的开具年份。 -/
def period (year : Nat) : Option Period :=
  if 2024 ≤ year ∧ year ≤ 2025 then some .exemption
  else if 2026 ≤ year ∧ year ≤ 2027 then some .reduction
  else none

theorem period_spec (y : Nat) :
    (period y = some .exemption ↔ 2024 ≤ y ∧ y ≤ 2025) ∧
    (period y = some .reduction ↔ 2026 ≤ y ∧ y ≤ 2027) ∧
    (period y = none ↔ y < 2024 ∨ 2027 < y) := by
  unfold period
  split
  · simp; omega
  · split <;> simp <;> omega

/-- 普通购买输入实际支付的全部价款及其中增值税。换电分票输入不含动力电池的
机动车销售统一发票所载不含税价。swapVerified 包含换电技术、服务和标识核验。 -/
inductive Invoice where
  | ordinary (paid vat : Nat)
  | swap (vehicleNet : Nat) (separateAccounts separateInvoices swapVerified : Bool)
  deriving DecidableEq, Repr

def baseFen : Invoice → Option Nat
  | .ordinary paid vat => if vat < paid then some (paid - vat) else none
  | .swap net a i v => if 0 < net ∧ a ∧ i ∧ v then some net else none

theorem ordinary_spec (paid vat p : Nat) :
    (baseFen (.ordinary paid vat) = some p ↔ 0 < p ∧ p + vat = paid) ∧
    (baseFen (.ordinary paid vat) = none ↔ paid ≤ vat) := by
  simp only [baseFen]
  split <;> simp <;> omega

theorem swap_spec (p : Nat) (a i v : Bool) :
    (baseFen (.swap p a i v) = some p ↔
      0 < p ∧ a = true ∧ i = true ∧ v = true) ∧
    (baseFen (.swap p a i v) = none ↔
      p = 0 ∨ a = false ∨ i = false ∨ v = false) := by
  simp [baseFen]
  grind

/-- 用途按设计、制造和技术特性核定。座位总数包括驾驶员。 -/
def passenger (primaryPassengerUse : Bool) (seats : Nat) : Bool :=
  primaryPassengerUse && decide (0 < seats ∧ seats ≤ 9)

theorem passenger_spec (use : Bool) (s : Nat) :
    passenger use s = true ↔ use = true ∧ 1 ≤ s ∧ s ≤ 9 := by
  simp [passenger] <;> omega

/-- 所有字段的单位均为 1/20 分。税率 10%，减半时优惠额为计税价格的 5%。 -/
structure Amounts where
  gross20 : Nat
  relief20 : Nat
  due20 : Nat
  deriving DecidableEq, Repr

/-- 对已核定的计税价格执行纯算术。限额仅约束单辆新能源乘用车的优惠额。 -/
def amounts (phase : Period) (car : Bool) (p : Nat) : Amounts :=
  let gross := 2 * p
  let relief := match phase with
    | .exemption => if car then min gross (3000000 * 20) else gross
    | .reduction => if car then min p (1500000 * 20) else p
  ⟨gross, relief, gross - relief⟩

theorem conservation (phase : Period) (car : Bool) (p : Nat) :
    let q := amounts phase car p
    q.gross20 = 2 * p ∧ q.due20 + q.relief20 = q.gross20 := by
  cases phase <;> cases car <;> simp [amounts] <;> omega

theorem nonpassenger (p : Nat) :
    amounts .exemption false p = ⟨2 * p, 2 * p, 0⟩ ∧
    amounts .reduction false p = ⟨2 * p, p, p⟩ := by
  simp [amounts] <;> omega

/-- 30 万元为两期限额共同的计税价格分界。 -/
theorem cap_reached_iff (p : Nat) :
    ((amounts .exemption true p).relief20 = 3000000 * 20 ↔ 30000000 ≤ p) ∧
    ((amounts .reduction true p).relief20 = 1500000 * 20 ↔ 30000000 ≤ p) := by
  simp [amounts] <;> omega

theorem passenger_below (p : Nat) (h : p ≤ 30000000) :
    (amounts .exemption true p).due20 = 0 ∧
    (amounts .reduction true p).due20 = p := by
  simp [amounts] <;> omega

theorem passenger_above (p : Nat) (h : 30000000 < p) :
    (amounts .exemption true p).due20 = 2 * (p - 30000000) ∧
    (amounts .reduction true p).due20 = 2 * p - 1500000 * 20 := by
  simp [amounts] <;> omega

/-- 同一价格与分类，后期比前期多出的税额恰等于后期优惠额。 -/
theorem period_difference (car : Bool) (p : Nat) :
    let early := amounts .exemption car p
    let late := amounts .reduction car p
    late.due20 = early.due20 + late.relief20 ∧ early.relief20 = 2 * late.relief20 := by
  cases car <;> simp [amounts] <;> omega

/-- 多一分计税价格，税额增量不超过 1/10 分，包括跨过限额的情形。 -/
theorem one_fen_step (phase : Period) (car : Bool) (p : Nat) :
    let d := (amounts phase car p).due20
    let next := (amounts phase car (p + 1)).due20
    d ≤ next ∧ next ≤ d + 2 := by
  cases phase <;> cases car <;> simp [amounts] <;> omega

theorem due_monotone (phase : Period) (car : Bool) (p q : Nat) (h : p ≤ q) :
    (amounts phase car p).due20 ≤ (amounts phase car q).due20 := by
  cases phase <;> cases car <;> simp [amounts] <;> omega

/-- verified 要求已核实适用范围、凭证与购置时有效的车型资格、目录和减免税标识。
none 表示条件尚不齐备或超出本模型，不据此计算全额征税。 -/
def assess (verified : Bool) (year : Nat) (use : Bool) (seats : Nat)
    (inv : Invoice) : Option Amounts :=
  if verified ∧ 0 < seats then
    match period year, baseFen inv with
    | some phase, some p => some (amounts phase (passenger use seats) p)
    | _, _ => none
  else none

theorem review_iff (v : Bool) (y : Nat) (u : Bool) (s : Nat) (inv : Invoice) :
    assess v y u s inv = none ↔
      v = false ∨ s = 0 ∨ (y < 2024 ∨ 2027 < y) ∨ baseFen inv = none := by
  rw [← (period_spec y).2.2]
  unfold assess
  cases period y <;> cases baseFen inv <;> simp <;> grind

theorem computed (y s p : Nat) (u : Bool) (inv : Invoice) (phase : Period)
    (hs : 0 < s) (hy : period y = some phase) (hp : baseFen inv = some p) :
    assess true y u s inv = some (amounts phase (passenger u s) p) := by
  simp [assess, hs, hy, hp]

/-- 相同的不含税车价下，普通购买扣除实际增值税与合规换电分票路径汇合。 -/
theorem equal_bases (y s p vat : Nat) (u : Bool) (hp : 0 < p) :
    assess true y u s (.ordinary (p + vat) vat) =
      assess true y u s (.swap p true true true) := by
  have ho := (ordinary_spec (p + vat) vat p).1.mpr ⟨hp, rfl⟩
  have hw := (swap_spec p true true true).1.mpr ⟨hp, rfl, rfl, rfl⟩
  unfold assess
  rw [ho, hw]

/- 价税合计 45.2 万元，增值税 5.2 万元，计税价格 40 万元。 -/
example : assess true 2025 true 9 (.ordinary 45200000 5200000) =
    some ⟨80000000, 60000000, 20000000⟩ := by decide
example : assess true 2026 true 9 (.ordinary 45200000 5200000) =
    some ⟨80000000, 30000000, 50000000⟩ := by decide
example : assess true 2026 true 10 (.ordinary 45200000 5200000) =
    some ⟨80000000, 40000000, 40000000⟩ := by decide
example : assess true 2026 false 9 (.ordinary 45200000 5200000) =
    some ⟨80000000, 40000000, 40000000⟩ := by decide
example : assess true 2024 true 5 (.swap 30000000 true true true) =
    some ⟨60000000, 60000000, 0⟩ := by decide
example : assess true 2027 true 5 (.swap 30000001 true true true) =
    some ⟨60000002, 30000000, 30000002⟩ := by decide
example : assess true 2027 true 5 (.swap 29999999 true true true) =
    some ⟨59999998, 29999999, 29999999⟩ := by decide
example : assess true 2026 true 5 (.swap 30000000 true false true) = none := by decide
example : assess true 2026 true 5 (.swap 30000000 false true true) = none := by decide
example : assess true 2026 true 5 (.swap 30000000 true true false) = none := by decide
example : assess true 2026 true 5 (.ordinary 100 100) = none := by decide
example : assess true 2026 true 5 (.ordinary 100 101) = none := by decide
example : assess false 2025 true 5 (.ordinary 100 0) = none := by decide
example : assess true 2025 true 0 (.ordinary 100 0) = none := by decide
example : assess true 2023 true 5 (.ordinary 100 0) = none := by decide
example : assess true 2028 true 5 (.ordinary 100 0) = none := by decide

end CnLaw.Semantics.NevPurchaseRelief
