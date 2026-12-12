import Init

/-!
《保险法》（2015 年修正）第 55、57 条及保险法解释（四）（2020 年修正）第 6 条。
单一财产保险承保事故，无免赔、特别赔付约定或其他抗辩。金额用分，损失赔款
和合计保留分子、分母。施救费用以被保险人事故后为防损减损支出的必要合理部分为限。
-/
namespace CnLaw.Semantics.MitigationExpense

/-- 约定保险价值须已载明于合同。没有约定时取事故发生时的实际价值。 -/
inductive Valuation where
  | writtenAgreement (fen : Nat)
  | noAgreement (atEventFen : Nat)
  | unverified

def value : Valuation → Option Nat
  | .writtenAgreement v | .noAgreement v => some v
  | .unverified => none

structure Award where
  denominator : Nat
  lossNumerator : Nat
  expenseFen : Option Nat
  /-- 已核有正额合格费用，保险人单以未见实际效果抗辩且该抗辩不获支持。 -/
  rejectNoEffectDefence : Bool
  deriving DecidableEq

def Award.totalNumerator (p : Award) : Option Nat :=
  p.expenseFen.map (fun x => p.lossNumerator + x * p.denominator)

/-- v 为保险价值，s 为保险金额，loss 为已核定的承保损失。
eligible 只含符合第 57 条第 2 款的费用，待核为 none。objected 表示单以未见实效抗辩。 -/
def calculate (v s loss : Nat) (eligible : Option Nat) (objected : Bool) : Award :=
  ⟨v, loss * s, eligible.map (min s),
    objected && eligible.any (fun x => decide (0 < x))⟩

/-- 第 55 条第 3 款超额部分无效及退费另行处理，不输出本模型的赔付结果。 -/
def assess (basis : Valuation) (s loss : Nat) (eligible : Option Nat)
    (objected : Bool) : Option Award :=
  match value basis with
  | none => none
  | some v =>
    if s = 0 ∨ v < s ∨ v < loss then none
    else some (calculate v s loss eligible objected)

theorem missing_value (s l : Nat) (e : Option Nat) (b : Bool) :
    assess .unverified s l e b = none := rfl

theorem invalid_iff (basis : Valuation) (v s l : Nat) (e : Option Nat)
    (b : Bool) (h : value basis = some v) :
    assess basis s l e b = none ↔ s = 0 ∨ v < s ∨ v < l := by
  simp [assess, h]
  omega

theorem accepted_iff (basis : Valuation) (s l : Nat) (e : Option Nat)
    (b : Bool) (p : Award) :
    assess basis s l e b = some p ↔
      ∃ v, value basis = some v ∧ 0 < s ∧ s ≤ v ∧ l ≤ v ∧ calculate v s l e b = p := by
  cases hv : value basis with
  | none => simp [assess, hv]
  | some v =>
    by_cases hp : calculate v s l e b = p <;> simp [assess, hv, hp] <;> omega

theorem positive_denominator (basis : Valuation) (s l : Nat) (e : Option Nat)
    (b : Bool) (p : Award) (h : assess basis s l e b = some p) :
    0 < p.denominator := by
  obtain ⟨v, _, hs, hv, _, rfl⟩ := (accepted_iff ..).mp h
  simp only [calculate]
  omega

/-- 不足额保险发生正额损失时，比例赔款严格小于承保损失。 -/
theorem underinsured (v s l : Nat) (e : Option Nat) (b : Bool)
    (hu : s < v) (hl : 0 < l) :
    (calculate v s l e b).lossNumerator < l * v := by
  exact Nat.mul_lt_mul_of_pos_left hu hl

theorem full_cover (v l : Nat) (e : Option Nat) (b : Bool) :
    (calculate v v l e b).lossNumerator = l * v := rfl

/-- 即使费用还须核实，损失赔款也可独立计算。 -/
theorem expenses_pending (v s l : Nat) (b : Bool) :
    (calculate v s l none b).lossNumerator = l * s ∧
    (calculate v s l none b).totalNumerator = none ∧
    (calculate v s l none b).rejectNoEffectDefence = false := by
  simp [calculate, Award.totalNumerator]

theorem defence_iff (v s l : Nat) (e : Option Nat) (b : Bool) :
    (calculate v s l e b).rejectNoEffectDefence = true ↔
      b = true ∧ ∃ x, e = some x ∧ 0 < x := by
  cases e <;> simp [calculate]

theorem defence_does_not_reduce (v s l : Nat) (e : Option Nat) :
    (calculate v s l e true).totalNumerator =
      (calculate v s l e false).totalNumerator := rfl

theorem expenses_capped (v s l x : Nat) (b : Bool) :
    (calculate v s l (some x) b).expenseFen = some s ↔ s ≤ x := by
  simp [calculate]
  omega

theorem expense_boundary (v s l : Nat) (b : Bool) (h : 0 < s) :
    (calculate v s l (some (s - 1)) b).expenseFen ≠ some s ∧
    (calculate v s l (some (s - 1)) b).expenseFen = some (s - 1) ∧
    (calculate v s l (some s) b).expenseFen = some s ∧
    (calculate v s l (some (s + 1)) b).expenseFen = some s := by
  simp [calculate] <;> omega

theorem exact_total (v s l x : Nat) (b : Bool) :
    (calculate v s l (some x) b).totalNumerator = some (l * s + min s x * v) := rfl

/-- 两项各自不超过保险金额，合计最多为保险金额两倍。 -/
theorem separate_limits (v s l x : Nat) (b : Bool) (hl : l ≤ v) :
    let p := calculate v s l (some x) b
    p.lossNumerator ≤ s * v ∧
    ∃ n, p.totalNumerator = some n ∧ n ≤ (s + s) * v := by
  have h : l * s ≤ s * v := by
    rw [Nat.mul_comm s v]
    exact Nat.mul_le_mul_right s hl
  refine ⟨h, _, rfl, ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add h (Nat.mul_le_mul_right v (Nat.min_le_left _ _))

theorem assessed_total_bound (basis : Valuation) (s l x n : Nat) (b : Bool)
    (p : Award) (h : assess basis s l (some x) b = some p)
    (hn : p.totalNumerator = some n) :
    n ≤ (s + s) * p.denominator := by
  obtain ⟨v, _, _, _, hl, rfl⟩ := (accepted_iff ..).mp h
  obtain ⟨m, hm, hmle⟩ := (separate_limits v s l x b hl).2
  rw [hn] at hm
  rw [Option.some.inj hm]
  exact hmle

theorem expense_monotone (v s l x y : Nat) (b : Bool) (h : x ≤ y) :
    ∃ n m, (calculate v s l (some x) b).totalNumerator = some n ∧
      (calculate v s l (some y) b).totalNumerator = some m ∧ n ≤ m := by
  rw [exact_total, exact_total]
  refine ⟨_, _, rfl, rfl, ?_⟩
  have hmin : min s x ≤ min s y := by omega
  have := Nat.mul_le_mul_right v hmin
  omega

theorem above_one_limit (v s l x : Nat) (b : Bool)
    (hs : 0 < s) (hl : 0 < l) (hx : s ≤ x) :
    ∃ n, (calculate v s l (some x) b).totalNumerator = some n ∧ s * v < n := by
  rw [exact_total, Nat.min_eq_left hx]
  have h := Nat.mul_pos hl hs
  exact ⟨_, rfl, by omega⟩

theorem both_limits_reached (v s x : Nat) (b : Bool) (hx : s ≤ x) :
    (calculate v s v (some x) b).totalNumerator = some ((s + s) * v) := by
  rw [exact_total, Nat.min_eq_left hx, Nat.mul_comm v s, Nat.add_mul]

theorem no_loss (v s x : Nat) (b : Bool) :
    (calculate v s 0 (some x) b).totalNumerator = some (min s x * v) := by
  simp [exact_total]

def demoOutput : IO Unit := do
  if let some p := assess (.writtenAgreement 3) 2 1 (some 3) true then
    if let some e := p.expenseFen then
      if let some n := p.totalNumerator then
        IO.println s!"损失赔款 {p.lossNumerator}/{p.denominator} 分，施救费 {e} 分，合计 {n}/{p.denominator} 分"

end CnLaw.Semantics.MitigationExpense
