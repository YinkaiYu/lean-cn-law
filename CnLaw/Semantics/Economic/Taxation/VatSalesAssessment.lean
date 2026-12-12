import Std

/-!
VAT Law arts. 20, 38; Implementing Regulation art. 18 (2026-01-01 version).
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html

One sale under the applicable version. External factual findings, not an
outlier detector. No compulsory reassessment, final price, tax due or
determination of compliance with tax collection procedures.
-/
namespace CnLaw.Semantics.VatSalesAssessment

inductive Deviation
  | obviouslyLow | obviouslyHigh | neither
  deriving DecidableEq, Repr

structure Findings where
  applicableYear : Nat
  deviation : Option Deviation
  justified : Option Bool
  deriving DecidableEq, Repr

/-- Whether art. 20 offers this power, not whether it is exercised. -/
def mayAssess (f : Findings) : Option Bool :=
  if f.applicableYear < 2026 then none else
    match f.deviation, f.justified with
    | some .neither, _ | _, some true => some false
    | some .obviouslyLow, some false | some .obviouslyHigh, some false => some true
    | _, _ => none

/-- The applicable recent same-kind average price on the same basis for this
sale, externally determined. Unknown includes disputed/nonrepresentable
averages. Only verified inapplicability permits moving to the next method. -/
inductive Average
  | available (fen : Nat)
  | unavailable
  | unknown
  deriving DecidableEq, Repr

structure Inputs where
  own : Average
  others : Average
  /-- Confirm that the statutory 10% cost-profit ratio applies to this industry. -/
  standardRatio : Option Bool
  costFen : Option Nat
  consumptionTaxFen : Option Nat
  deriving DecidableEq, Repr

inductive Candidate
  | ownAverage (fen : Nat)
  | othersAverage (fen : Nat)
  | composite (tenthsOfFen : Nat)
  deriving DecidableEq, Repr

/-- Conditional method selector only; no finding of entitlement. -/
def ordered (i : Inputs) : Option Candidate :=
  match i.own with
  | .available n => some (.ownAverage n)
  | .unknown => none
  | .unavailable =>
    match i.others with
    | .available n => some (.othersAverage n)
    | .unknown => none
    | .unavailable =>
      match i.standardRatio, i.costFen, i.consumptionTaxFen with
      | some true, some c, some t => some (.composite (11 * c + 10 * t))
      | _, _, _ => none

/-- External confirmation that the authority has chosen to proceed under
the applicable procedures. No choice is inferred from the findings. -/
def propose (f : Findings) (authorityProceeds : Option Bool) (i : Inputs) : Option Candidate :=
  if mayAssess f = some true ∧ authorityProceeds = some true then ordered i else none

theorem power_iff (f : Findings) :
    mayAssess f = some true ↔ 2026 ≤ f.applicableYear ∧
      (f.deviation = some .obviouslyLow ∨ f.deviation = some .obviouslyHigh) ∧
      f.justified = some false := by
  rcases f with ⟨y, _ | (_ | _ | _), _ | (_ | _)⟩ <;>
    by_cases h : y < 2026 <;> simp [mayAssess, h, ← Nat.not_lt]

theorem power_unknown_iff (f : Findings) :
    mayAssess f = none ↔ f.applicableYear < 2026 ∨
      (f.deviation ≠ some .neither ∧ f.justified ≠ some true ∧
        (f.deviation = none ∨ f.justified = none)) := by
  rcases f with ⟨y, _ | (_ | _ | _), _ | (_ | _)⟩ <;> simp [mayAssess]

theorem proposal_iff (f : Findings) (p : Option Bool) (i : Inputs) (a : Candidate) :
    propose f p i = some a ↔ mayAssess f = some true ∧ p = some true ∧ ordered i = some a := by
  unfold propose
  split <;> simp_all

theorem proposal_none_iff (f : Findings) (p : Option Bool) (i : Inputs) :
    propose f p i = none ↔ mayAssess f ≠ some true ∨ p ≠ some true ∨ ordered i = none := by
  by_cases h : mayAssess f = some true <;> by_cases k : p = some true <;> simp [propose, h, k]

theorem own_iff (i : Inputs) (n : Nat) :
    ordered i = some (.ownAverage n) ↔ i.own = .available n := by
  unfold ordered
  split <;> simp_all
  split <;> try simp_all
  split <;> simp_all

theorem others_iff (i : Inputs) (n : Nat) :
    ordered i = some (.othersAverage n) ↔
      i.own = .unavailable ∧ i.others = .available n := by
  unfold ordered
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem composite_iff (i : Inputs) (n : Nat) :
    ordered i = some (.composite n) ↔
      i.own = .unavailable ∧ i.others = .unavailable ∧ i.standardRatio = some true ∧
      ∃ c t, i.costFen = some c ∧ i.consumptionTaxFen = some t ∧ 11 * c + 10 * t = n := by
  unfold ordered
  split <;> simp_all
  split <;> simp_all
  cases hr : i.standardRatio with
  | none => simp
  | some b =>
    cases b <;> cases hc : i.costFen <;> cases ht : i.consumptionTaxFen <;> simp

theorem unknown_blocks (i : Inputs)
    (h : i.own = .unknown ∨ (i.own = .unavailable ∧ i.others = .unknown)) :
    ordered i = none := by
  rcases h with h | ⟨h, k⟩
  · simp [ordered, h]
  · simp [ordered, h, k]

theorem ordered_none_iff (i : Inputs) :
    ordered i = none ↔ i.own = .unknown ∨ (i.own = .unavailable ∧
      (i.others = .unknown ∨ (i.others = .unavailable ∧
        (i.standardRatio ≠ some true ∨ i.costFen = none ∨ i.consumptionTaxFen = none)))) := by
  cases ho : i.own <;> simp [ordered, ho]
  cases i.others <;> simp
  rcases i with ⟨_, _, _ | (_ | _), _ | _, _ | _⟩ <;> simp

private def low : Findings := ⟨2026, some .obviouslyLow, some false⟩
private def high : Findings := ⟨2026, some .obviouslyHigh, some false⟩
private def base : Inputs := ⟨.unavailable, .unavailable, some true, some 101, some 7⟩

example : mayAssess low = some true := by decide
example : mayAssess high = some true := by decide
example : mayAssess { low with applicableYear := 2025 } = none := by decide
example : mayAssess { high with justified := some true } = some false := by decide
example : mayAssess { low with justified := none } = none := by decide
example : mayAssess { high with deviation := none } = none := by decide
example : mayAssess { low with deviation := some .neither } = some false := by decide
example : propose high (some false) base = none := by decide
example : propose low none base = none := by decide
example : propose { high with justified := some true } (some true) base = none := by decide
example : propose low (some true) { base with own := .available 80, others := .available 90 } =
    some (.ownAverage 80) := by decide
example : propose high (some true) { base with own := .unknown, others := .available 90 } =
    none := by decide
example : propose high (some true) { base with others := .available 90 } =
    some (.othersAverage 90) := by decide
example : propose high (some true) { base with others := .unknown } = none := by decide
example : propose low (some true) base = some (.composite 1181) := by decide
example : propose low (some true) { base with standardRatio := some false } = none := by decide
example : propose low (some true) { base with standardRatio := none } = none := by decide
example : propose high (some true) { base with costFen := none } = none := by decide
example : propose high (some true) { base with consumptionTaxFen := none } = none := by decide
example : propose high (some true) { base with consumptionTaxFen := some 0 } =
    some (.composite 1111) := by decide

end CnLaw.Semantics.VatSalesAssessment
