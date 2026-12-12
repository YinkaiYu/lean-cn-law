import CnLaw.Semantics.CivilCommercial.Bankruptcy.Basic

/-!
《企业破产法》（2006 年通过，2007-06-01 施行）第 41–43 条。
只看同一时点的待清偿项目，受理后发生、归类、金额和可用财产均已核定。
以分为单位保留精确的比例份额，不指定支付尾差如何处理。
-/
namespace CnLaw.Semantics.Bankruptcy.EstateProRata

/-- 同一顺位共用一个分母。各分子与输入各笔一一对应。 -/
structure Shares where
  denominator : Nat
  numerators : List Nat
  deriving DecidableEq, Repr

def allocate (paid : Nat) (xs : List Nat) : Shares :=
  ⟨max 1 (sumFen xs), xs.map (fun x => paid * x)⟩

theorem denominator_positive (paid : Nat) (xs : List Nat) :
    0 < (allocate paid xs).denominator := by
  simp [allocate]
  omega

theorem empty_class (paid : Nat) :
    allocate paid [] = ⟨1, []⟩ := rfl

theorem share_at (paid : Nat) (xs : List Nat) (i : Nat) :
    (allocate paid xs).numerators[i]? = xs[i]?.map (fun x => paid * x) := by
  simp [allocate]

theorem no_excess (paid x : Nat) (xs : List Nat) (h : paid ≤ sumFen xs) :
    paid * x ≤ (allocate paid xs).denominator * x := by
  apply Nat.mul_le_mul_right
  simp only [allocate]
  omega

/-- 同顺位未收足时每笔正金额也都未收足。 -/
theorem strict_shortfall (paid x : Nat) (xs : List Nat)
    (h : paid < sumFen xs) (hx : 0 < x) :
    paid * x < (allocate paid xs).denominator * x := by
  apply Nat.mul_lt_mul_of_pos_right _ hx
  simp only [allocate]
  omega

private theorem sum_scaled (paid : Nat) (xs : List Nat) :
    sumFen (xs.map (fun x => paid * x)) = paid * sumFen xs := by
  induction xs with
  | nil => simp [sumFen]
  | cons x xs ih => simp [sumFen, ih, Nat.mul_add]

/-- 精确份额合计恰等于本组清偿额，包括空组。 -/
theorem shares_conserved (paid : Nat) (xs : List Nat) (h : paid ≤ sumFen xs) :
    sumFen (allocate paid xs).numerators = paid * (allocate paid xs).denominator := by
  simp only [allocate, sum_scaled]
  by_cases h0 : sumFen xs = 0
  · have : paid = 0 := by omega
    simp [this]
  · rw [Nat.max_eq_right (by omega : 1 ≤ sumFen xs)]

/-- 向下取整可还原 Basic 中的逐笔分配，取整不参与本模块的总额核算。 -/
def floorFen (s : Shares) : List Nat :=
  s.numerators.map (fun n => n / s.denominator)

theorem floor_agrees (paid : Nat) (xs : List Nat) (h : paid ≤ sumFen xs) :
    floorFen (allocate paid xs) = proRataAll paid xs := by
  simp only [floorFen, allocate, List.map_map, Function.comp_def, proRataAll]
  by_cases h0 : sumFen xs = 0
  · have : paid = 0 := by omega
    simp [this, proRataFen, h0]
  · rw [Nat.max_eq_right (by omega : 1 ≤ sumFen xs)]
    rfl

/-- 仅取既有清偿顺序的前两项。 -/
def classes (fs bs : List Nat) : ClaimClasses :=
  ⟨sumFen fs, sumFen bs, 0, 0, 0⟩

structure Plan where
  fees : Shares
  commonBenefit : Shares
  remainingFen : Nat
  mustPetition : Bool
  deriving DecidableEq, Repr

def plan (assets : Nat) (fs bs : List Nat) : Plan :=
  let d := liquidate assets (classes fs bs)
  ⟨allocate d.feesFen fs, allocate d.commonBenefitFen bs,
   assets - d.totalFen, decide (d.feesFen < sumFen fs)⟩

/-- 空组表示没有该类项目。零金额明细须核对，零财产可以计算。 -/
def assess (assets : Nat) (fs bs : List Nat) : Option Plan :=
  if 0 ∈ fs ∨ 0 ∈ bs then none else some (plan assets fs bs)

theorem invalid_iff (a : Nat) (fs bs : List Nat) :
    assess a fs bs = none ↔ 0 ∈ fs ∨ 0 ∈ bs := by
  simp [assess]
  grind

theorem accepted_iff (a : Nat) (fs bs : List Nat) (p : Plan) :
    assess a fs bs = some p ↔ 0 ∉ fs ∧ 0 ∉ bs ∧ plan a fs bs = p := by
  simp [assess, and_assoc]

/-- 两组按各自分母折算后的总额，连同未用于两组的余额，恰好覆盖财产。 -/
theorem plan_conserved (a : Nat) (fs bs : List Nat) :
    let p := plan a fs bs
    let d := liquidate a (classes fs bs)
    sumFen p.fees.numerators = d.feesFen * p.fees.denominator ∧
    sumFen p.commonBenefit.numerators = d.commonBenefitFen * p.commonBenefit.denominator ∧
    d.feesFen + d.commonBenefitFen + p.remainingFen = a := by
  have h := liquidate_no_overpayment a (classes fs bs)
  refine ⟨shares_conserved _ fs h.1, shares_conserved _ bs h.2.1, ?_⟩
  simp only [plan, liquidate, Distribution.totalFen, classes]
  omega

theorem petition_iff (a : Nat) (fs bs : List Nat) :
    (plan a fs bs).mustPetition = true ↔ a < sumFen fs := by
  simp [plan, liquidate, classes]
  omega

theorem fees_short (a : Nat) (fs bs : List Nat) (h : a < sumFen fs) :
    plan a fs bs = ⟨allocate a fs, allocate 0 bs, 0, true⟩ := by
  simp [plan, liquidate, classes, Distribution.totalFen, Nat.min_eq_left (Nat.le_of_lt h), h]

theorem common_short (a : Nat) (fs bs : List Nat)
    (hf : sumFen fs ≤ a) (hb : a < sumFen fs + sumFen bs) :
    plan a fs bs =
      ⟨allocate (sumFen fs) fs, allocate (a - sumFen fs) bs, 0, false⟩ := by
  have h : a - sumFen fs < sumFen bs := by omega
  simp [plan, liquidate, classes, Distribution.totalFen, Nat.min_eq_right hf,
    Nat.min_eq_left (Nat.le_of_lt h)] <;> omega

theorem both_full (a : Nat) (fs bs : List Nat) (h : sumFen fs + sumFen bs ≤ a) :
    plan a fs bs =
      ⟨allocate (sumFen fs) fs, allocate (sumFen bs) bs,
        a - (sumFen fs + sumFen bs), false⟩ := by
  have hf : sumFen fs ≤ a := by omega
  have hb : sumFen bs ≤ a - sumFen fs := by omega
  simp [plan, liquidate, classes, Distribution.totalFen, Nat.min_eq_right hf,
    Nat.min_eq_right hb]

theorem petition_cutoff (fs bs : List Nat) (h : 0 < sumFen fs) :
    (plan (sumFen fs - 1) fs bs).mustPetition = true ∧
    (plan (sumFen fs) fs bs).mustPetition = false := by
  rw [petition_iff, ← Bool.not_eq_true, petition_iff]
  omega

theorem zero_assets (fs bs : List Nat) :
    plan 0 fs bs = ⟨allocate 0 fs, allocate 0 bs, 0, decide (0 < sumFen fs)⟩ := by
  simp [plan, liquidate, classes, Distribution.totalFen]

def demoOutput : IO Unit := do
  for a in [2, 4] do
    if let some p := assess a [1, 2] [1, 3] then
      let fmt := fun (s : Shares) => s.numerators.map (fun n => s!"{n}/{s.denominator}")
      IO.println s!"财产 {a} 分，费用 {fmt p.fees}，共益 {fmt p.commonBenefit}，提请终结 {p.mustPetition}"

end CnLaw.Semantics.Bankruptcy.EstateProRata
