import Std

/-! VAT Law Art. 9 (2026 baseline); Implementing Regulations Arts. 7, 36;
STA Announcement 2026 No. 2, items 1–3, 6. Ordinary domestic enterprises only.
A period snapshot, not a registration clock, transaction-method or relief calculator. -/
namespace CnLaw.Semantics.VatTaxpayerScale

def limitFen : Nat := 500000000

inductive Registration
  | effective
  /-- Confirmed never registered and no unresolved earlier crossing or transition. -/
  | clearHistory
  deriving DecidableEq, Repr

structure Case where
  year : Nat
  /-- One ordinary domestic enterprise; no special regime or transitional issue. -/
  ordinaryEnterprise : Option Bool
  unchangedArt9Standard : Option Bool
  /-- Complete statutory rolling base verified externally for the same period and taxpayer.
  Not calendar-year receipts. Missing, disputed or incomplete totals must be none. -/
  verifiedAnnualFen : Option Nat
  registration : Option Registration
  soundAccounting : Option Bool
  accurateTaxDataAvailable : Option Bool
  deriving DecidableEq, Repr

inductive Outcome
  | registeredGeneral
  /-- General method required on crossing, not a finding that registration occurred. -/
  | registrationRequired
  | small (mayRegister : Bool)
  deriving DecidableEq, Repr

def InScope (c : Case) : Prop :=
  2026 ≤ c.year ∧ c.ordinaryEnterprise = some true ∧ c.unchangedArt9Standard = some true

instance (c : Case) : Decidable (InScope c) := by unfold InScope; infer_instance

/-- Only request eligibility facts when deciding the voluntary route. -/
def voluntary (c : Case) : Option Outcome := do
  let a ← c.soundAccounting
  let b ← c.accurateTaxDataAvailable
  return .small (a && b)

def assess (c : Case) : Option Outcome :=
  if InScope c then
    match c.verifiedAnnualFen, c.registration with
    | some _, some .effective => some .registeredGeneral
    | some s, some .clearHistory =>
      if limitFen < s then some .registrationRequired else voluntary c
    | _, _ => none
  else none

theorem outside (c : Case) (h : ¬ InScope c) : assess c = none := by
  simp [assess, h]

theorem missing (c : Case) (h : c.verifiedAnnualFen = none ∨ c.registration = none) :
    assess c = none := by
  rcases h with h | h
  · simp [assess, h]
  · cases hs : c.verifiedAnnualFen <;> simp [assess, h, hs]

theorem no_reversion (c : Case) (s : Nat) (h : InScope c)
    (hs : c.verifiedAnnualFen = some s) (hr : c.registration = some .effective) :
    assess c = some .registeredGeneral := by
  simp [assess, h, hs, hr]

theorem mandatory_iff (c : Case) (s : Nat) (h : InScope c)
    (hs : c.verifiedAnnualFen = some s) (hr : c.registration = some .clearHistory) :
    assess c = some .registrationRequired ↔ limitFen < s := by
  simp only [assess, ite_eq_left h, hs, hr]
  by_cases ht : limitFen < s
  · simp [ht]
  · cases ha : c.soundAccounting <;> cases hb : c.accurateTaxDataAvailable <;>
      simp [ht, voluntary, ha, hb]

theorem within_limit (c : Case) (s : Nat) (h : InScope c)
    (hs : c.verifiedAnnualFen = some s) (hr : c.registration = some .clearHistory)
    (ht : s ≤ limitFen) : assess c = voluntary c := by
  simp [assess, h, hs, hr, Nat.not_lt.mpr ht]

theorem voluntary_none_iff (c : Case) :
    voluntary c = none ↔ c.soundAccounting = none ∨ c.accurateTaxDataAvailable = none := by
  cases ha : c.soundAccounting <;> cases hb : c.accurateTaxDataAvailable <;>
    simp [voluntary, ha, hb]

theorem voluntary_yes_iff (c : Case) :
    voluntary c = some (.small true) ↔
      c.soundAccounting = some true ∧ c.accurateTaxDataAvailable = some true := by
  cases ha : c.soundAccounting <;> cases hb : c.accurateTaxDataAvailable <;>
    simp [voluntary, ha, hb]

theorem assess_none_iff (c : Case) :
    assess c = none ↔ ¬ InScope c ∨ c.verifiedAnnualFen = none ∨ c.registration = none ∨
      (c.registration = some .clearHistory ∧
       (∃ s, c.verifiedAnnualFen = some s ∧ s ≤ limitFen) ∧
       (c.soundAccounting = none ∨ c.accurateTaxDataAvailable = none)) := by
  by_cases h : InScope c
  · cases hs : c.verifiedAnnualFen with
    | none => simp [assess, hs, h]
    | some s =>
      cases hr : c.registration with
      | none => simp [assess, hs, hr, h]
      | some r =>
        cases r <;> by_cases ht : limitFen < s <;>
          simp [assess, h, hs, hr, ht, voluntary_none_iff, ← Nat.not_lt]
  · simp [assess, h]

private def edge : Case :=
  ⟨2026, some true, some true, some 500000000, some .clearHistory, some true, some true⟩

example : assess edge = some (.small true) := by decide
example : assess { edge with verifiedAnnualFen := some 499999999 } = some (.small true) := by decide
example : assess { edge with verifiedAnnualFen := some 500000001, soundAccounting := none } =
    some .registrationRequired := by decide
example : assess { edge with registration := some .effective, verifiedAnnualFen := some 0 } =
    some .registeredGeneral := by decide
example : assess { edge with registration := some .effective } = some .registeredGeneral := by decide
example : assess { edge with soundAccounting := some false } = some (.small false) := by decide
example : assess { edge with accurateTaxDataAvailable := some false } = some (.small false) := by decide
example : assess { edge with soundAccounting := none } = none := by decide
example : assess { edge with accurateTaxDataAvailable := none } = none := by decide
example : assess { edge with year := 2025 } = none := by decide
example : assess { edge with ordinaryEnterprise := some false } = none := by decide
example : assess { edge with unchangedArt9Standard := none } = none := by decide
example : assess { edge with unchangedArt9Standard := some false } = none := by decide
example : assess { edge with verifiedAnnualFen := none } = none := by decide
example : assess { edge with registration := none } = none := by decide

end CnLaw.Semantics.VatTaxpayerScale
