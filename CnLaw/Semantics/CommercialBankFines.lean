/-!
# 《商业银行法》（2015 年修正）第 73 条第 2 款、第 79 条的罚款幅度

两条各自的适用要件由外部核定，见 docs/legal-mapping.md。只计算通常法定幅度，
假设分档与倍数使用同一已核定的违法所得（分），上下端点均含本数。
没收、退赔、民事责任及个案裁量均不计入罚款。零表示没有违法所得，并非未知。
-/

namespace CnLaw.Semantics.CommercialBankFines

/-- 罚款下限与上限，单位均为分。 -/
def fineRange (gain : Nat) : Nat × Nat :=
  if gain < 5_000_000 then (5_000_000, 50_000_000) else (gain, 5 * gain)

theorem fixed_range (gain : Nat) (h : gain < 5_000_000) :
    fineRange gain = (5_000_000, 50_000_000) := by
  simp [fineRange, h]

theorem multiple_range (gain : Nat) (h : 5_000_000 ≤ gain) :
    fineRange gain = (gain, 5 * gain) := by
  simp [fineRange, Nat.not_lt.mpr h]

theorem range_nonempty (gain : Nat) :
    (fineRange gain).1 ≤ (fineRange gain).2 := by
  unfold fineRange
  split <;> simp only <;> omega

theorem floor_monotone (a b : Nat) (h : a ≤ b) :
    (fineRange a).1 ≤ (fineRange b).1 := by
  unfold fineRange
  split <;> split <;> simp only <;> omega

/-- 对所有有序输入，精确刻画上限下降的全部数对。 -/
theorem ceiling_drop_iff (a b : Nat) (h : a ≤ b) :
    (fineRange b).2 < (fineRange a).2 ↔
      a < 5_000_000 ∧ 5_000_000 ≤ b ∧ b < 10_000_000 := by
  unfold fineRange
  split <;> split <;> simp only <;> omega

theorem ceiling_recovery_iff (gain : Nat) (h : 5_000_000 ≤ gain) :
    (fineRange 0).2 ≤ (fineRange gain).2 ↔ 10_000_000 ≤ gain := by
  rw [multiple_range gain h, fixed_range 0 (by decide)]
  simp only
  omega

theorem boundary_witnesses :
    fineRange 0 = (5_000_000, 50_000_000) ∧
    fineRange 4_999_999 = (5_000_000, 50_000_000) ∧
    fineRange 5_000_000 = (5_000_000, 25_000_000) ∧
    fineRange 5_000_001 = (5_000_001, 25_000_005) ∧
    fineRange 9_999_999 = (9_999_999, 49_999_995) ∧
    fineRange 10_000_000 = (10_000_000, 50_000_000) ∧
    fineRange 10_000_001 = (10_000_001, 50_000_005) := by
  decide

end CnLaw.Semantics.CommercialBankFines
