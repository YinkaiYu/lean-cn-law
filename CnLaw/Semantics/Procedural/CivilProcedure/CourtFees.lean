import Std
import CnLaw.Generated.Procedural.LitigationFeeMeasures

/-!
国务院令第 481 号《诉讼费用交纳办法》第 10、13、14、17、20、36 条。
范围与版本适用已核定。输入为人民币分，分档结果以十万分之一元为单位。
每分乘以千分率的分子即得此单位的增量。支付令再用有理数除以三。
-/

namespace CnLaw.Semantics.CourtFees

open Generated.LitigationFeeMeasures in
theorem sources_valid :
    [[1,1], [1,2], [1,3]].all (sec_10.childPaths.contains ·) = true ∧
    (List.range 10).all (fun i => sec_13.childPaths.contains [1,1,i+1]) = true ∧
    [1,2,1] ∈ sec_13.childPaths ∧ [1,2,2] ∈ sec_13.childPaths ∧
    [[1,1,1], [1,1,2], [1,2], [1,3]].all (sec_14.childPaths.contains ·) = true ∧
    ([⟨sec_13, "2", some 1⟩, ⟨sec_17, "1", some 0⟩, ⟨sec_20, "2", some 1⟩,
      ⟨sec_36, "1", some 0⟩] : List Loc).all Loc.valid = true := by decide +kernel

def yuan (units : Nat) : Rat := (units : Rat) / 100_000

/-- 只对落在 (lo, hi] 的部分计费。 -/
def band (x lo hi rate : Nat) : Nat := (min x hi - lo) * rate

private theorem band_mono {x y : Nat} (h : x ≤ y) (lo hi rate : Nat) :
    band x lo hi rate ≤ band y lo hi rate := by
  unfold band
  apply Nat.mul_le_mul_right
  omega

/-- 第 13 条第（一）项。 -/
def property (x : Nat) : Nat :=
  5_000_000 +
    band x 1_000_000 10_000_000 25 +
    band x 10_000_000 20_000_000 20 +
    band x 20_000_000 50_000_000 15 +
    band x 50_000_000 100_000_000 10 +
    band x 100_000_000 200_000_000 9 +
    band x 200_000_000 500_000_000 8 +
    band x 500_000_000 1_000_000_000 7 +
    band x 1_000_000_000 2_000_000_000 6 +
    (x - 2_000_000_000) * 5

theorem property_tiers (x : Nat) :
    property x =
      if x ≤ 1_000_000 then 5_000_000
      else if x ≤ 10_000_000 then 5_000_000 + (x - 1_000_000) * 25
      else if x ≤ 20_000_000 then 230_000_000 + (x - 10_000_000) * 20
      else if x ≤ 50_000_000 then 430_000_000 + (x - 20_000_000) * 15
      else if x ≤ 100_000_000 then 880_000_000 + (x - 50_000_000) * 10
      else if x ≤ 200_000_000 then 1_380_000_000 + (x - 100_000_000) * 9
      else if x ≤ 500_000_000 then 2_280_000_000 + (x - 200_000_000) * 8
      else if x ≤ 1_000_000_000 then 4_680_000_000 + (x - 500_000_000) * 7
      else if x ≤ 2_000_000_000 then 8_180_000_000 + (x - 1_000_000_000) * 6
      else 14_180_000_000 + (x - 2_000_000_000) * 5
    := by
  unfold property band
  repeat' split
  all_goals omega

theorem property_mono {x y : Nat} (h : x ≤ y) : property x ≤ property y := by
  unfold property
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _))
  repeat' refine Nat.add_le_add ?_ (band_mono h _ _ _)
  exact Nat.le_refl _

example : ([
  (1_000_000, 5_000_000, 5_000_000, 5_000_025),
  (10_000_000, 229_999_975, 230_000_000, 230_000_020),
  (20_000_000, 429_999_980, 430_000_000, 430_000_015),
  (50_000_000, 879_999_985, 880_000_000, 880_000_010),
  (100_000_000, 1_379_999_990, 1_380_000_000, 1_380_000_009),
  (200_000_000, 2_279_999_991, 2_280_000_000, 2_280_000_008),
  (500_000_000, 4_679_999_992, 4_680_000_000, 4_680_000_007),
  (1_000_000_000, 8_179_999_993, 8_180_000_000, 8_180_000_006),
  (2_000_000_000, 14_179_999_994, 14_180_000_000, 14_180_000_005)] : List (Nat × Nat × Nat × Nat)).all
    (fun (t, before, atLimit, after) =>
      property (t - 1) == before && property t == atLimit && property (t + 1) == after) = true := by
  decide +kernel

/-- 第 14 条第（一）项第 2 目。 -/
def execution (x : Nat) : Nat :=
  5_000_000 +
    band x 1_000_000 50_000_000 15 +
    band x 50_000_000 500_000_000 10 +
    band x 500_000_000 1_000_000_000 5 +
    (x - 1_000_000_000) * 1

theorem execution_tiers (x : Nat) :
    execution x =
      if x ≤ 1_000_000 then 5_000_000
      else if x ≤ 50_000_000 then 5_000_000 + (x - 1_000_000) * 15
      else if x ≤ 500_000_000 then 740_000_000 + (x - 50_000_000) * 10
      else if x ≤ 1_000_000_000 then 5_240_000_000 + (x - 500_000_000) * 5
      else 7_740_000_000 + (x - 1_000_000_000) * 1
    := by
  unfold execution band
  repeat' split
  all_goals omega

theorem execution_mono {x y : Nat} (h : x ≤ y) : execution x ≤ execution y := by
  unfold execution
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _))
  repeat' refine Nat.add_le_add ?_ (band_mono h _ _ _)
  exact Nat.le_refl _

example : ([
  (1_000_000, 5_000_000, 5_000_000, 5_000_015),
  (50_000_000, 739_999_985, 740_000_000, 740_000_010),
  (500_000_000, 5_239_999_990, 5_240_000_000, 5_240_000_005),
  (1_000_000_000, 7_739_999_995, 7_740_000_000, 7_740_000_001)] : List (Nat × Nat × Nat × Nat)).all
    (fun (t, before, atLimit, after) =>
      execution (t - 1) == before && execution t == atLimit && execution (t + 1) == after) = true := by
  decide +kernel

/-- 第 14 条第（二）项，封顶前。 -/
def preservationRaw (x : Nat) : Nat :=
  3_000_000 +
    band x 100_000 10_000_000 10 +
    (x - 10_000_000) * 5

theorem preservationRaw_tiers (x : Nat) :
    preservationRaw x =
      if x ≤ 100_000 then 3_000_000
      else if x ≤ 10_000_000 then 3_000_000 + (x - 100_000) * 10
      else 102_000_000 + (x - 10_000_000) * 5
    := by
  unfold preservationRaw band
  repeat' split
  all_goals omega

theorem preservationRaw_mono {x y : Nat} (h : x ≤ y) : preservationRaw x ≤ preservationRaw y := by
  unfold preservationRaw
  refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right h _))
  repeat' refine Nat.add_le_add ?_ (band_mono h _ _ _)
  exact Nat.le_refl _

example : ([
  (100_000, 3_000_000, 3_000_000, 3_000_010),
  (10_000_000, 101_999_990, 102_000_000, 102_000_005)] : List (Nat × Nat × Nat × Nat)).all
    (fun (t, before, atLimit, after) =>
      preservationRaw (t - 1) == before && preservationRaw t == atLimit && preservationRaw (t + 1) == after) = true := by
  decide +kernel

/-- 单一上诉人。不服部分按已核实的上诉请求输入，不从原诉请推算。 -/
inductive PropertyStage where
  | first
  | appeal (disputedFen : Option Nat)

def acceptance (claimFen : Option Nat) : PropertyStage → Option Rat
  | .first => claimFen.map (yuan ∘ property)
  | .appeal disputed => disputed.map (yuan ∘ property)

theorem appeal_basis (claim disputed : Option Nat) :
    acceptance claim (.appeal disputed) = disputed.map (yuan ∘ property) := rfl

theorem missing_basis (claim : Option Nat) :
    acceptance none .first = none ∧ acceptance claim (.appeal none) = none ∧
    (acceptance claim .first = none ↔ claim = none) := by
  cases claim <;> simp [acceptance]

example : acceptance (some 50_000_000) .first = some 8800 ∧
    acceptance (some 50_000_000) (.appeal (some 10_000_000)) = some 2300 ∧
    acceptance (some 50_000_000) (.appeal none) = none := by decide +kernel

inductive Amount where
  | noValue
  | pending
  | known (fen : Nat)
  deriving DecidableEq

inductive Quote where
  | interval (low high : Rat)
  | pending
  | exact (fee : Rat)
  deriving DecidableEq

inductive Due where
  | advance
  | afterExecution
  deriving DecidableEq

/-- 仅限第 10 条第（一）项的国内执行，时点独立于数额核定。 -/
def domesticExecution (a : Amount) : Quote × Due :=
  (match a with
    | .noValue => .interval 50 500
    | .pending => .pending
    | .known x => .exact (yuan (execution x)), .afterExecution)

theorem execution_due (a : Amount) :
    (domesticExecution a).2 = .afterExecution ∧ (domesticExecution a).2 ≠ .advance := by
  exact ⟨rfl, by intro h; cases h⟩

theorem execution_status (a : Amount) :
    ((domesticExecution a).1 = .pending ↔ a = .pending) ∧
    ((domesticExecution a).1 = .interval 50 500 ↔ a = .noValue) := by
  cases a <;> simp [domesticExecution]

example : domesticExecution (.known 1_000_000) = (.exact 50, .afterExecution) ∧
    domesticExecution (.known 50_000_000) = (.exact 7400, .afterExecution) ∧
    domesticExecution (.known 500_000_000) = (.exact 52400, .afterExecution) ∧
    domesticExecution .pending ≠ domesticExecution (.known 0) := by decide +kernel

def preservation (x : Nat) := min (preservationRaw x) 500_000_000

theorem preservation_cap (x : Nat) :
    preservation x ≤ 500_000_000 ∧
    (preservation x = 500_000_000 ↔ 89_600_000 ≤ x) ∧
    (x < 89_600_000 → preservation x = preservationRaw x) := by
  unfold preservation
  rw [preservationRaw_tiers]
  repeat' split
  all_goals omega

/-- 诉请金额仅作对照。单次保全以实际保全额为准。 -/
def securityFee (_claimFen : Option Nat) : Amount → Quote
  | .noValue => .exact 30
  | .pending => .pending
  | .known x => .exact (yuan (preservation x))

theorem actual_only (c d : Option Nat) (a : Amount) :
    securityFee c a = securityFee d a ∧ (securityFee c a = .pending ↔ a = .pending) := by
  cases a <;> simp [securityFee]

example : securityFee (some 100_000_000) (.known 10_000_000) = .exact 1020 ∧
    securityFee none .noValue = .exact 30 ∧ securityFee none .pending = .pending ∧
    preservation 89_599_999 = 499_999_995 ∧ preservation 89_600_000 = 500_000_000 ∧
    preservation 89_600_001 = 500_000_000 := by decide +kernel

def orderFee (x : Nat) : Rat := yuan (property x) / 3

theorem order_triple (x : Nat) : orderFee x * 3 = yuan (property x) :=
  Rat.div_mul_cancel (by decide)

inductive OrderFacts where
  /-- 已核实属于第36条的未异议情形。异议期间尚未届满时不能仅凭暂无记录选用。 -/
  | noObjection
  | endedByObjection
  | objectionOnly
  /-- 包括异议期间未满而暂无记录、程序终结原因待核等情形。 -/
  | unverified
  deriving DecidableEq

inductive Bearer where
  | debtor
  | applicant
  deriving DecidableEq

/-- 第二分量只标记第 36 条允许列入另诉请求，不能推断获偿。 -/
def allocation (facts : OrderFacts) (separateAction : Bool) : Option Bearer × Bool :=
  match facts with
  | .noObjection => (some .debtor, false)
  | .endedByObjection => (some .applicant, separateAction)
  | .objectionOnly | .unverified => (none, false)

theorem order_cases (f : OrderFacts) (s : Bool) :
    ((allocation f s).1 = some .debtor ↔ f = .noObjection) ∧
    ((allocation f s).1 = some .applicant ↔ f = .endedByObjection) ∧
    ((allocation f s).2 = true ↔ f = .endedByObjection ∧ s = true) ∧
    ((allocation f s).1 = none ↔ f = .objectionOnly ∨ f = .unverified) := by
  cases f <;> simp [allocation]

example : orderFee 10_000_000 = 2300 / 3 ∧
    allocation .unverified false = (none, false) ∧
    allocation .objectionOnly true = (none, false) ∧
    allocation .endedByObjection true = (some .applicant, true) ∧
    allocation .noObjection false = (some .debtor, false) := by decide +kernel


def demoOutput : IO Unit := do
  IO.println s!"    - 财产案件一审50万元受理费 {yuan (property 50_000_000)} 元，仅一方就10万元上诉 {yuan (property 10_000_000)} 元，10万元支付令申请费 {orderFee 10_000_000} 元。"

end CnLaw.Semantics.CourtFees
