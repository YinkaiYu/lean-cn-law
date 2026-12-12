import CnLaw.Semantics.CivilCommercial.Contracts.CommissionDeposit

/-!
Synthetic statutory acceptance replay for Issue #1532, not a court judgment.
Source: Civil Code Art. 957 (effective 2021-01-01),
`corpus/civil_code_contracts.md`; official URL is recorded in the imported module.
Every row is a constructed finding at one assessment time about the same item.
The named chronology rows vary the external demand finding, not a fixed deadline.
-/
open CnLaw.Semantics.CommissionDeposit

private def p (facts : PurchaseFacts) : Qualification := (assess (.purchase facts)).qualification
private def s (facts : SaleFacts) : Qualification := (assess (.sale facts)).qualification

private def replayCases : List (String × Qualification × Qualification) := [
  ("P01 agreed purchase, demanded, unjustified current refusal", p purchaseWitness, .mayDepositLawfully),
  ("P02 purchase not as agreed", p { purchaseWitness with boughtAsAgreed := .refuted }, .conditionsNotMet),
  ("P03 no demand", p { purchaseWitness with qualifyingDemand := .refuted }, .conditionsNotMet),
  ("P04 now received, no current refusal", p { purchaseWitness with refusedReceipt := .refuted }, .conditionsNotMet),
  ("P05 justified refusal", p { purchaseWitness with justifiedRefusal := .confirmed }, .conditionsNotMet),
  ("P06 no evidence about justification", p { purchaseWitness with justifiedRefusal := .missing }, .evidenceMissing),
  ("P07 conflicting justification evidence", p { purchaseWitness with justifiedRefusal := .conflicting }, .factsConflicting),
  ("P08 justification evaluation reserved", p { purchaseWitness with justifiedRefusal := .reserved }, .assessmentReserved),
  ("P09 demand/response chronology unknown", p { purchaseWitness with qualifyingDemand := .missing }, .evidenceMissing),
  ("P10 contradictory demand evidence", p { purchaseWitness with qualifyingDemand := .conflicting }, .factsConflicting),
  ("P11 only pre-demand refusal, no mature post-demand refusal", p { purchaseWitness with qualifyingDemand := .refuted }, .conditionsNotMet),
  ("P12 demand adequacy not assessed", p { purchaseWitness with qualifyingDemand := .reserved }, .assessmentReserved),
  ("P13 agreed purchase not proved", p { purchaseWitness with boughtAsAgreed := .missing }, .evidenceMissing),
  ("P14 refusal not proved", p { purchaseWitness with refusedReceipt := .missing }, .evidenceMissing),
  ("P15 conflicting current receipt/refusal evidence", p { purchaseWitness with refusedReceipt := .conflicting }, .factsConflicting),
  ("S01 cannot sell", s cannotSellWitness, .mayDepositLawfully),
  ("S02 sale withdrawn", s withdrawnWitness, .mayDepositLawfully),
  ("S03 both grounds may coexist", s { cannotSellWitness with saleWithdrawn := .confirmed }, .mayDepositLawfully),
  ("S04 neither ground", s { cannotSellWitness with cannotSell := .refuted }, .conditionsNotMet),
  ("S05 no demand", s { cannotSellWitness with qualifyingDemand := .refuted }, .conditionsNotMet),
  ("S06 withdrawn but no demand", s { withdrawnWitness with qualifyingDemand := .refuted }, .conditionsNotMet),
  ("S07 taken back, not separately disposed", s { cannotSellWitness with takenBack := .confirmed }, .conditionsNotMet),
  ("S08 properly disposed, not taken back", s { cannotSellWitness with properlyDisposed := .confirmed }, .conditionsNotMet),
  ("S09 taken back and later properly disposed", s { cannotSellWitness with takenBack := .confirmed, properlyDisposed := .confirmed }, .conditionsNotMet),
  ("S10 missing demand chronology", s { cannotSellWitness with qualifyingDemand := .missing }, .evidenceMissing),
  ("S11 conflicting demand evidence", s { cannotSellWitness with qualifyingDemand := .conflicting }, .factsConflicting),
  ("S12 demand adequacy reserved", s { cannotSellWitness with qualifyingDemand := .reserved }, .assessmentReserved),
  ("S13 retrieval unknown", s { cannotSellWitness with takenBack := .missing }, .evidenceMissing),
  ("S14 disposition unknown", s { cannotSellWitness with properlyDisposed := .missing }, .evidenceMissing),
  ("S15 conflicting retrieval evidence", s { cannotSellWitness with takenBack := .conflicting }, .factsConflicting),
  ("S16 conflicting disposition evidence", s { cannotSellWitness with properlyDisposed := .conflicting }, .factsConflicting),
  ("S17 whether disposition resolves handling is reserved", s { cannotSellWitness with properlyDisposed := .reserved }, .assessmentReserved),
  ("S18 withdrawal suffices despite unknown sale feasibility", s { withdrawnWitness with cannotSell := .missing }, .mayDepositLawfully),
  ("S19 inability to sell suffices despite unknown withdrawal", s { cannotSellWitness with saleWithdrawn := .missing }, .mayDepositLawfully),
  ("S20 sole possible ground missing", s { cannotSellWitness with cannotSell := .missing }, .evidenceMissing),
  ("S21 sole possible ground conflicting", s { withdrawnWitness with saleWithdrawn := .conflicting }, .factsConflicting),
  ("S22 sole possible ground evaluation reserved", s { cannotSellWitness with cannotSell := .reserved }, .assessmentReserved),
  ("S23 known disposition decides despite unknown retrieval", s { cannotSellWitness with takenBack := .missing, properlyDisposed := .confirmed }, .conditionsNotMet),
  ("S24 known retrieval decides despite unknown disposition", s { cannotSellWitness with takenBack := .confirmed, properlyDisposed := .missing }, .conditionsNotMet),
  ("S25 no qualifying demand decides despite missing grounds", s { cannotSellWitness with cannotSell := .missing, qualifyingDemand := .refuted }, .conditionsNotMet)
]

private def replayOk : Bool := replayCases.all fun (_, actual, expected) => actual == expected

private def effectsOk : Bool :=
  [Case.purchase purchaseWitness, Case.sale cannotSellWitness, Case.sale withdrawnWitness].all
    fun c => (assess c).depositEstablished.isNone && (assess c).obligationDischarged.isNone

example : replayOk = true ∧ effectsOk = true := by decide

def main : IO UInt32 := do
  let mut failures := 0
  for (label, actual, expected) in replayCases do
    if actual != expected then
      IO.eprintln s!"FAIL {label}: actual={repr actual}; expected={repr expected}"
      failures := failures + 1
  if !effectsOk then
    IO.eprintln "FAIL qualification must leave deposit establishment and discharge unassessed"
    failures := failures + 1
  if failures != 0 then return 1
  IO.println s!"Art. 957 synthetic replay: {replayCases.length} qualification cases and 3 effect-boundary cases passed."
  return 0
