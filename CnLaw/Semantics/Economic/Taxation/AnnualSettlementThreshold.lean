import CnLaw.Semantics.Economic.Taxation.IncomeTax

namespace CnLaw.Semantics.AnnualSettlementThreshold

open CnLaw.Semantics.IncomeTax

inductive Settlement where
  | outsideScope
  | overpaid (refundFen : Nat)
  | balanced
  | maySkip (shortfallFen : Nat)
  | mustPay (shortfallFen : Nat)
  deriving Repr, DecidableEq

open Settlement

structure ReturnFacts where
  taxYear : Nat
  resident : Bool
  lawfullyWithheld : Bool
  separateFilingDuty : Bool
  incomeFen : Nat
  annualTaxFen : Nat
  prepaidFen : Nat

def inScope (facts : ReturnFacts) : Bool :=
  facts.resident && facts.lawfullyWithheld && !facts.separateFilingDuty &&
    decide (2024 ≤ facts.taxYear ∧ facts.taxYear ≤ 2027)

def assess (facts : ReturnFacts) : Settlement :=
  if !inScope facts then outsideScope
  else if facts.annualTaxFen < facts.prepaidFen then overpaid (facts.prepaidFen - facts.annualTaxFen)
  else if facts.annualTaxFen = facts.prepaidFen then balanced
  else
    let gap := facts.annualTaxFen - facts.prepaidFen
    if facts.incomeFen ≤ 12000000 ∨ gap ≤ 40000 then maySkip gap else mustPay gap

theorem outside_iff (facts : ReturnFacts) :
    assess facts = outsideScope ↔ facts.resident = false ∨ facts.lawfullyWithheld = false ∨
      facts.separateFilingDuty = true ∨ facts.taxYear < 2024 ∨ 2027 < facts.taxYear := by
  have excluded : assess facts = outsideScope ↔ inScope facts = false := by
    unfold assess
    split <;> simp_all <;> (repeat' split) <;> simp_all
  rw [excluded]
  unfold inScope
  cases facts.resident <;> cases facts.lawfullyWithheld <;> cases facts.separateFilingDuty <;>
    simp <;> omega

theorem skip_iff (facts : ReturnFacts) (gap : Nat) :
    assess facts = maySkip gap ↔ inScope facts = true ∧ facts.prepaidFen < facts.annualTaxFen ∧
      gap = facts.annualTaxFen - facts.prepaidFen ∧ (facts.incomeFen ≤ 12000000 ∨ gap ≤ 40000) := by
  unfold assess
  cases inScope facts <;> simp <;> (repeat' split) <;> simp_all <;> omega

theorem pay_iff (facts : ReturnFacts) (gap : Nat) :
    assess facts = mustPay gap ↔ inScope facts = true ∧ 12000000 < facts.incomeFen ∧
      40000 < gap ∧ facts.annualTaxFen = facts.prepaidFen + gap := by
  unfold assess
  cases inScope facts <;> simp <;> (repeat' split) <;> simp_all <;> omega

theorem nonpositive_gap (facts : ReturnFacts) (eligible : inScope facts = true)
    (enough : facts.annualTaxFen ≤ facts.prepaidFen) :
    assess facts = if facts.annualTaxFen = facts.prepaidFen then balanced
      else overpaid (facts.prepaidFen - facts.annualTaxFen) := by
  simp [assess, eligible]
  (repeat' split) <;> first | rfl | omega

def twoJobs (extraYuan : Nat) : ReturnFacts :=
  let income := 12000000 + 100 * extraYuan
  { taxYear := 2025, resident := true, lawfullyWithheld := true, separateFilingDuty := false,
    incomeFen := income, annualTaxFen := comprehensiveTaxQuickFen (income - 6000000 - 1200000),
    prepaidFen := comprehensiveTaxQuickFen (12 * 600000 - 12 * 500000 - 12 * 100000) +
      comprehensiveTaxQuickFen (12 * 400000 + 100 * extraYuan - 12 * 500000) }

theorem zero_cumulative_withholding (month extraYuan : Nat) (months : 1 ≤ month ∧ month ≤ 12)
    (range : extraYuan ≤ 12000) :
    comprehensiveTaxQuickFen (month * 600000 - month * 500000 - month * 100000) = 0 ∧
    comprehensiveTaxQuickFen (month * 400000 + (if month = 12 then 100 * extraYuan else 0)
      - month * 500000) = 0 := by
  have first : month * 600000 - month * 500000 - month * 100000 = 0 := by omega
  have second : month * 400000 + (if month = 12 then 100 * extraYuan else 0)
      - month * 500000 = 0 := by split <;> omega
  rw [first, second]
  decide

theorem two_jobs_tax (extraYuan : Nat) (range : extraYuan ≤ 12000) :
    (twoJobs extraYuan).prepaidFen = 0 ∧
    (twoJobs extraYuan).annualTaxFen = 228000 + 10 * extraYuan := by
  have zero : 12 * 400000 + 100 * extraYuan - 12 * 500000 = 0 := by omega
  have floor : 12 * 600000 - 12 * 500000 - 12 * 100000 = 0 := by decide
  have bracket (base : Nat) (low : 3600000 < base) (high : base ≤ 14400000) :
      comprehensiveTaxQuickFen base = base * 10 / 100 - 252000 := by
    simp [comprehensiveTaxQuickFen, Nat.not_le.mpr low, high]
  simp only [twoJobs, zero, floor]
  constructor
  · decide
  · rw [bracket _ (by omega) (by omega)]
    have amount : 12000000 + 100 * extraYuan - 6000000 - 1200000 = 4800000 + 100 * extraYuan := by
      rw [Nat.sub_add_comm (by decide : 6000000 ≤ 12000000),
        Nat.sub_add_comm (by decide : 1200000 ≤ 12000000 - 6000000)]
    rw [amount, Nat.add_mul, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by decide : 0 < 100), Nat.mul_comm extraYuan 10]
    exact Nat.sub_add_comm (by decide : 252000 ≤ 480000)

theorem baseline : assess (twoJobs 0) = maySkip 228000 := by decide

theorem extra_triggers_full_payment (extraYuan : Nat) (positive : 0 < extraYuan)
    (range : extraYuan ≤ 12000) :
    assess (twoJobs extraYuan) = mustPay (228000 + 10 * extraYuan) := by
  rw [pay_iff, (two_jobs_tax extraYuan range).1, (two_jobs_tax extraYuan range).2]
  refine ⟨rfl, ?_, by omega, by omega⟩
  change 12000000 < 12000000 + 100 * extraYuan
  omega

def cashAfterSettlement (facts : ReturnFacts) : Option Int :=
  let cash := (facts.incomeFen : Int) - facts.prepaidFen
  match assess facts with
  | maySkip _ | balanced => some cash
  | mustPay gap => some (cash - gap)
  | outsideScope | overpaid _ => none

theorem cash_none_iff (facts : ReturnFacts) :
    cashAfterSettlement facts = none ↔
      assess facts = outsideScope ∨ ∃ refundFen, assess facts = overpaid refundFen := by
  cases result : assess facts <;> simp [cashAfterSettlement, result]

private theorem paid_cash (facts : ReturnFacts) (gap : Nat) (due : assess facts = mustPay gap)
    (zero : facts.prepaidFen = 0) :
    cashAfterSettlement facts = some ((facts.incomeFen : Int) - gap) := by
  simp [cashAfterSettlement, due, zero]

private theorem cash_identity (gross tax extra : Nat) :
    ((gross + 100 * extra : Nat) : Int) - (↑(tax + 10 * extra : Nat) : Int) =
      (gross : Int) + 90 * (extra : Int) - tax := by omega

theorem net_change (extraYuan : Nat) (positive : 0 < extraYuan) (range : extraYuan ≤ 12000) :
    cashAfterSettlement (twoJobs extraYuan) = some (12000000 + 90 * (extraYuan : Int) - 228000) := by
  exact (paid_cash _ _ (extra_triggers_full_payment extraYuan positive range)
    (two_jobs_tax extraYuan range).1).trans (congrArg some (cash_identity 12000000 228000 extraYuan))

theorem reversal_iff (extraYuan : Nat) (range : extraYuan ≤ 12000) :
    (∃ cash, cashAfterSettlement (twoJobs extraYuan) = some cash ∧ cash < 12000000) ↔
      1 ≤ extraYuan ∧ extraYuan ≤ 2533 := by
  by_cases zero : extraYuan = 0
  · subst extraYuan
    have baseCash : cashAfterSettlement (twoJobs 0) = some 12000000 := by decide
    simp [baseCash]
  rw [net_change extraYuan (by omega) range]
  simp
  <;> omega

theorem cash_examples : cashAfterSettlement (twoJobs 0) = some 12000000 ∧
    cashAfterSettlement (twoJobs 1) = some 11772090 ∧
    cashAfterSettlement (twoJobs 2533) = some 11999970 ∧
    cashAfterSettlement (twoJobs 2534) = some 12000060 := by decide

theorem one_fen_boundaries :
    assess { twoJobs 1 with prepaidFen := 188010 } = maySkip 40000 ∧
    assess { twoJobs 1 with prepaidFen := 188009 } = mustPay 40001 ∧
    assess { twoJobs 0 with incomeFen := 12000001 } = mustPay 228000 ∧
    assess { twoJobs 0 with lawfullyWithheld := false } = outsideScope := by decide

theorem prepaid_control (extraYuan : Nat) :
    assess { twoJobs extraYuan with prepaidFen := (twoJobs extraYuan).annualTaxFen } = balanced := by
  have full (facts : ReturnFacts) (eligible : inScope facts = true) :
      assess { facts with prepaidFen := facts.annualTaxFen } = balanced := by
    simp [assess, inScope] at eligible ⊢
    simp_all
  exact full _ rfl

theorem prepaid_cash_examples :
    cashAfterSettlement { twoJobs 0 with prepaidFen := 228000 } = some 11772000 ∧
    cashAfterSettlement { twoJobs 1 with prepaidFen := 228010 } = some 11772090 := by decide

def demoOutput : IO Unit := do
  for extra in [0, 1, 2533, 2534] do
    let facts := twoJobs extra
    IO.println s!"两处工资：12 月增收 {extra} 元，汇算（分）{repr (assess facts)}，收入减实缴个税（分）{repr (cashAfterSettlement facts)}"

end CnLaw.Semantics.AnnualSettlementThreshold
