import Init

/-!
# 民法典第 783 条：留置已完成的成果或者拒绝交付

以已核定的到期价款和归入各项价款的实付款为输入，金额为整数分。
留置一般要件、具体行使和付款到期日另核。
-/

namespace CnLaw.Semantics.WorkRetention

/-- 同一成果的已核定到期价款与已归入该项价款的付款。 -/
structure DuePayment where
  dueFen : Nat
  creditedFen : Nat
  deriving DecidableEq, Repr

def DuePayment.unpaid (price : DuePayment) : Nat :=
  price.dueFen - price.creditedFen

/-- 相关到期价款的已核定账目。分项归集后，各项超付不自动冲抵其他项。 -/
structure DuePrices where
  remuneration : DuePayment
  materials : DuePayment
  other : DuePayment
  deriving DecidableEq, Repr

def DuePrices.unpaid (prices : DuePrices) : Nat :=
  prices.remuneration.unpaid + prices.materials.unpaid + prices.other.unpaid

inductive Assessment where
  | completionPending
  | unfinished
  | agreementPending
  | otherAgreement
  | pricePending
  | noUnpaidPrice
  | statutoryGround (unpaidFen : Nat)
  deriving DecidableEq, Repr

/-- 只判断第 783 条默认规则。另约及其对本成果的适用情形由外部核定。
默认规则命中后，仍须分别核对留置或者拒绝交付的具体适用。 -/
def assess (completed hasOtherAgreement : Option Bool) (prices : Option DuePrices) : Assessment :=
  match completed, hasOtherAgreement, prices with
  | none, _, _ => .completionPending
  | some false, _, _ => .unfinished
  | some true, none, _ => .agreementPending
  | some true, some true, _ => .otherAgreement
  | some true, some false, none => .pricePending
  | some true, some false, some prices =>
    if prices.unpaid = 0 then .noUnpaidPrice else .statutoryGround prices.unpaid

theorem no_completion (agreement : Option Bool) (prices : Option DuePrices) :
    assess (some false) agreement prices = .unfinished := by
  cases agreement <;> cases prices <;> rfl

theorem missing_completion (agreement : Option Bool) (prices : Option DuePrices) :
    assess none agreement prices = .completionPending := by
  cases agreement <;> cases prices <;> rfl

theorem missing_agreement (prices : Option DuePrices) :
    assess (some true) none prices = .agreementPending := by
  cases prices <;> rfl

theorem other_agreement (prices : Option DuePrices) :
    assess (some true) (some true) prices = .otherAgreement := by
  cases prices <;> rfl

theorem missing_prices :
    assess (some true) (some false) none = .pricePending := rfl

theorem statutory_ground_iff (prices : DuePrices) (unpaidFen : Nat) :
    assess (some true) (some false) (some prices) = .statutoryGround unpaidFen ↔
      0 < prices.unpaid ∧ prices.unpaid = unpaidFen := by
  by_cases h : prices.unpaid = 0
  · simp [assess, h]
  · have hPositive : 0 < prices.unpaid := by omega
    simp [assess, h, hPositive]

theorem no_unpaid_price_iff (prices : DuePrices) :
    assess (some true) (some false) (some prices) = .noUnpaidPrice ↔
      prices.remuneration.dueFen ≤ prices.remuneration.creditedFen ∧
      prices.materials.dueFen ≤ prices.materials.creditedFen ∧
      prices.other.dueFen ≤ prices.other.creditedFen := by
  by_cases h : prices.unpaid = 0
  · simp only [assess, h, ite_true, true_iff]
    simp only [DuePrices.unpaid, DuePayment.unpaid] at h
    omega
  · simp only [assess, h, ite_false, reduceCtorEq, false_iff]
    simp only [DuePrices.unpaid, DuePayment.unpaid] at h
    omega

private def partialPayment : DuePrices := ⟨⟨200000, 200000⟩, ⟨50000, 0⟩, ⟨0, 0⟩⟩
private def fullPayment : DuePrices := { partialPayment with materials := ⟨50000, 50000⟩ }

example :
    assess (some true) (some false) (some partialPayment) = .statutoryGround 50000 ∧
    assess (some true) (some false) (some fullPayment) = .noUnpaidPrice := by decide

example :
    assess (some true) (some false)
      (some { fullPayment with materials := ⟨50000, 49999⟩ }) = .statutoryGround 1 := by decide

example :
    assess (some true) (some false)
      (some { partialPayment with remuneration := ⟨200000, 250000⟩ }) =
      .statutoryGround 50000 := by decide

example :
    assess (some false) (some false) (some partialPayment) = .unfinished ∧
    assess (some true) (some true) (some partialPayment) = .otherAgreement ∧
    assess none (some false) (some partialPayment) = .completionPending ∧
    assess (some true) none (some partialPayment) = .agreementPending ∧
    assess (some true) (some false) none = .pricePending := by decide

end CnLaw.Semantics.WorkRetention
