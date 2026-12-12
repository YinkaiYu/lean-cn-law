import Init.Omega

/-!
# 经营所得的五级超额累进税额

《个人所得税法》（2018 年修正，2019 年 1 月 1 日施行）第 3 条第（二）项、
第 6 条第一款第（三）项和税率表二，见 `corpus/income_tax_law.md`。
输入为已核定的非负全年应纳税所得额（分），不从营业收入推断计税基础。
输出为百分之一分，即税额（分）的 100 倍。只算适用税率表的精确结果，
不假定征管取整、减免、预缴、亏损结转或汇算差额。
-/

namespace CnLaw.Semantics.BusinessIncome

/-- 分别计算落在各级的所得。核验脚本从表二重建这个分段和。 -/
def byBracket (x : Nat) : Nat :=
  min x 3_000_000 * 5 +
  (min x 9_000_000 - 3_000_000) * 10 +
  (min x 30_000_000 - 9_000_000) * 20 +
  (min x 50_000_000 - 30_000_000) * 30 +
  (x - 50_000_000) * 35

/-- 速算扣除数由前面各级的税率差推得，和结果同为百分之一分。 -/
def tax (x : Nat) : Nat :=
  if x ≤ 3_000_000 then x * 5
  else if x ≤ 9_000_000 then x * 10 - 15_000_000
  else if x ≤ 30_000_000 then x * 20 - 105_000_000
  else if x ≤ 50_000_000 then x * 30 - 405_000_000
  else x * 35 - 655_000_000

/-- 在 x 分基础上再增加一分，这一分适用的税率（百分数）。 -/
def nextRate (x : Nat) : Nat :=
  if x < 3_000_000 then 5
  else if x < 9_000_000 then 10
  else if x < 30_000_000 then 20
  else if x < 50_000_000 then 30
  else 35

theorem tax_eq_byBracket (x : Nat) : tax x = byBracket x := by
  unfold tax byBracket
  repeat' first | omega | split

/-- 各级端点处，仅新增加的一分进入下一档。 -/
theorem one_fen (x : Nat) : tax (x + 1) = tax x + nextRate x := by
  unfold tax nextRate
  repeat' first | omega | split

/-- 任意区间的新增税额介于该区间新增所得的 5% 和 35% 之间。 -/
theorem increase_bounds (x y : Nat) (h : x ≤ y) :
    tax x + (y - x) * 5 ≤ tax y ∧ tax y ≤ tax x + (y - x) * 35 := by
  induction h with
  | refl => simp
  | @step y h ih =>
    rw [one_fen]
    have bounds : 5 ≤ nextRate y ∧ nextRate y ≤ 35 := by
      unfold nextRate
      repeat' first | omega | split
    change x ≤ y at h
    omega

theorem tax_bounds (x : Nat) : x * 5 ≤ tax x ∧ tax x ≤ x * 35 := by
  simpa [show tax 0 = 0 by rfl] using increase_bounds 0 x (Nat.zero_le _)

/-- 扣除此项税额后，新增所得至少保留 65%，统一按百分之一分比较。 -/
def net (x : Nat) : Nat := x * 100 - tax x

theorem net_strict (x y : Nat) (h : x < y) :
    net x < net y ∧ net x + (y - x) * 65 ≤ net y := by
  have hbd := increase_bounds x y (Nat.le_of_lt h)
  have htax := tax_bounds x
  unfold net
  omega

theorem thresholds :
    tax 0 = 0 ∧
    tax 3_000_000 = 15_000_000 ∧ tax 3_000_001 = 15_000_010 ∧
    tax 9_000_000 = 75_000_000 ∧ tax 9_000_001 = 75_000_020 ∧
    tax 30_000_000 = 495_000_000 ∧ tax 30_000_001 = 495_000_030 ∧
    tax 50_000_000 = 1_095_000_000 ∧ tax 50_000_001 = 1_095_000_035 := by
  decide

/-- 以百分之一分显示结果，避免在税率切换点取整。 -/
def demoOutput : IO Unit := do
  let base := tax 9_000_000
  IO.println s!"    - 经营所得应纳税所得额 9 万元，表二税额 {base} 个百分之一分，再增 1 分时增税 {tax 9_000_001 - base} 个百分之一分"

end CnLaw.Semantics.BusinessIncome
