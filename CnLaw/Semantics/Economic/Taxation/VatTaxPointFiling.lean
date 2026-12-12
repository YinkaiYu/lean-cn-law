import Std.Time
import CnLaw.Semantics.Economic.Taxation.VatGoodsTaxPoint
import CnLaw.Semantics.Economic.Taxation.VatFilingBaseline

namespace CnLaw.Semantics.VatTaxPointFiling

/-- Interpret the tax-point ordinal as whole civil days since 2026-01-01;
    no timezone, timestamp, or holiday adjustments are performed. -/
def civilDate (day : VatGoodsTaxPoint.Day) : VatFilingBaseline.Date :=
  let epoch := (Std.Time.PlainDate.mk 2026 1 1 (by decide)).toEpochDay
  let date := Std.Time.PlainDate.ofEpochDay (.ofInt (epoch.toInt + (day : Int)))
  ⟨date.year.toInt.toNat, date.month.val.toNat, date.day.val.toNat⟩

structure Result where
  assessedDay : VatGoodsTaxPoint.Day
  basis : VatGoodsTaxPoint.Basis
  period : VatFilingBaseline.Baseline
  deriving DecidableEq, Repr

private def chain (dateOf : VatGoodsTaxPoint.Day → VatFilingBaseline.Date)
    (point : Option (VatGoodsTaxPoint.Day × VatGoodsTaxPoint.Basis))
    (b : VatFilingBaseline.Basis) : Option Result := do
  let (day, origin) ← point
  let period ← VatFilingBaseline.baseline b (dateOf day)
  return ⟨day, origin, period⟩

private theorem chain_iff (dateOf : VatGoodsTaxPoint.Day → VatFilingBaseline.Date)
    (point : Option (VatGoodsTaxPoint.Day × VatGoodsTaxPoint.Basis))
    (b : VatFilingBaseline.Basis) (x : Result) :
    chain dateOf point b = some x ↔ point = some (x.assessedDay, x.basis) ∧
      VatFilingBaseline.baseline b (dateOf x.assessedDay) = some x.period := by
  obtain ⟨day, origin, period⟩ := x
  cases point with
  | none => simp [chain]
  | some p =>
    obtain ⟨d, o⟩ := p
    constructor
    · intro h
      cases he : VatFilingBaseline.baseline b (dateOf d) with
      | none => simp [chain, he] at h
      | some q =>
        simp [chain, he] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact ⟨rfl, he⟩
    · rintro ⟨he, h⟩
      cases Option.some.inj he
      simp [chain, h]

/-- The caller supplies the independently confirmed month or quarter basis. -/
def run (s : VatGoodsTaxPoint.Scope) (r : VatGoodsTaxPoint.Receipt)
    (c : VatGoodsTaxPoint.Claim) (i : VatGoodsTaxPoint.Invoice)
    (b : VatFilingBaseline.Basis) : Option Result :=
  chain civilDate (VatGoodsTaxPoint.assess s r c i) b

theorem accepted_iff (s : VatGoodsTaxPoint.Scope) (r : VatGoodsTaxPoint.Receipt)
    (c : VatGoodsTaxPoint.Claim) (i : VatGoodsTaxPoint.Invoice)
    (b : VatFilingBaseline.Basis) (x : Result) :
    run s r c i b = some x ↔
      VatGoodsTaxPoint.assess s r c i = some (x.assessedDay, x.basis) ∧
      VatFilingBaseline.baseline b (civilDate x.assessedDay) = some x.period :=
  chain_iff civilDate (VatGoodsTaxPoint.assess s r c i) b x

theorem unknown_period_refused (s : VatGoodsTaxPoint.Scope) (r : VatGoodsTaxPoint.Receipt)
    (c : VatGoodsTaxPoint.Claim) (i : VatGoodsTaxPoint.Invoice) :
    run s r c i .unknown = none := by
  cases h : VatGoodsTaxPoint.assess s r c i with
  | none => simp [run, h, chain]
  | some p =>
    obtain ⟨d, o⟩ := p
    simp only [run, h, chain, VatFilingBaseline.unknown_refused]
    rfl

private abbrev s : VatGoodsTaxPoint.Scope := .ordinaryDomesticGoodsSingleFullSale
private abbrev r : VatGoodsTaxPoint.Receipt := .checkedAbsent
private abbrev c : VatGoodsTaxPoint.Claim := .writtenDue 365
example : civilDate 0 = ⟨2026, 1, 1⟩ := by decide
example : civilDate 364 = ⟨2026, 12, 31⟩ := by decide
example : civilDate 365 = ⟨2027, 1, 1⟩ := by decide
example : civilDate 789 = ⟨2028, 2, 29⟩ := by decide
example : run s r c (.issued 364) .confirmedDomesticMonth =
    some ⟨364, .earlierInvoice, ⟨⟨2026,12,1⟩, ⟨2026,12,31⟩, ⟨2027,1,15⟩⟩⟩ := by decide
example : run s r c (.issued 364) .confirmedDomesticQuarter =
    some ⟨364, .earlierInvoice, ⟨⟨2026,10,1⟩, ⟨2026,12,31⟩, ⟨2027,1,15⟩⟩⟩ := by decide
example : run s r c .checkedAbsent .confirmedDomesticMonth =
    some ⟨365, .ordinaryEvent, ⟨⟨2027,1,1⟩, ⟨2027,1,31⟩, ⟨2027,2,15⟩⟩⟩ := by decide
example : run s r c .checkedAbsent .confirmedDomesticQuarter =
    some ⟨365, .ordinaryEvent, ⟨⟨2027,1,1⟩, ⟨2027,3,31⟩, ⟨2027,4,15⟩⟩⟩ := by decide
example : run s r c .unknown .confirmedDomesticMonth = none := by decide
example : run s .preTransaction c (.issued 364) .confirmedDomesticMonth = none := by decide
example : run s r c (.issued 364) .unsupported = none := by decide

end CnLaw.Semantics.VatTaxPointFiling
