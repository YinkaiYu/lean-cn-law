/-!
# 《公路法》（2017 年修正）第七十四条的罚款上限

仅在已确定适用本条且违法所得已查明时比较。零表示没有违法所得，
不表示金额不明。没收、退赔与是否实际处以罚款均不进入上限计算。
-/

namespace CnLaw.Semantics.HighwayFine

/-- 违法所得和可处罚款的上限均以分计。 -/
def ceilingFen (gainFen : Nat) : Nat :=
  if gainFen = 0 then 2_000_000 else 3 * gainFen

/-- 与无违法所得相比，上限严格降低的全部情形。 -/
theorem inversion_iff (g : Nat) :
    ceilingFen g < ceilingFen 0 ↔ 1 ≤ g ∧ g ≤ 666_666 := by
  simp [ceilingFen]
  split <;> omega

/-- 分为最小单位时，正所得分支不会恰好等于二万元。 -/
theorem above_zero_ceiling_iff (g : Nat) :
    ceilingFen 0 < ceilingFen g ↔ 666_667 ≤ g := by
  simp [ceilingFen]
  split <;> omega

/-- 两笔违法所得均为正时，上限严格递增。 -/
theorem strict_mono_of_pos (a b : Nat) (ha : 0 < a) (hab : a < b) :
    ceilingFen a < ceilingFen b := by
  simp only [ceilingFen, ite_eq_right (Nat.ne_of_gt ha), ite_eq_right (Nat.ne_of_gt (Nat.lt_trans ha hab))]
  omega

/-- 零点、一分、清单的一元算例和交界两侧。 -/
theorem boundary_witnesses :
    ceilingFen 0 = 2_000_000 ∧ ceilingFen 1 = 3 ∧ ceilingFen 100 = 300 ∧
    ceilingFen 666_666 = 1_999_998 ∧ ceilingFen 666_667 = 2_000_001 := by
  decide

end CnLaw.Semantics.HighwayFine
