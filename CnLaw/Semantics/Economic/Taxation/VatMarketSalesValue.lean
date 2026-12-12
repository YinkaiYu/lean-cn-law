import Std

/-!
PRC VAT Law arts. 5, 17–20, 38; Implementing Regulation arts. 15–18.
Effective 2026-01-01; use only while these versions apply.
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html

Article 19 selects the market price, not the administrative assessment
sequence under Law art. 20 / Regulation art. 18. No valuation, price ranking,
tax stripping, currency conversion or tax calculation is performed.
-/
namespace CnLaw.Semantics.VatMarketSalesValue

/-- Independently confirmed for this taxpayer and event. The second route
    covers only wholly nonmonetary sales; mixed consideration is out of scope.
    Foreign currency alone is not nonmonetary. -/
inductive Trigger where
  | deemedArt5 | nonmonetary | outside | unresolved
  deriving DecidableEq, Repr

/-- Positive opaque identifiers from verified records. The event key includes
    taxpayer identity; the instant key identifies the applicable valuation time
    within the year. Their use is a linkage guard, not a statutory dating rule. -/
structure Reference where
  eventId : Nat
  year : Nat
  instantId : Nat
  deriving DecidableEq, Repr

/-- Only the verified branch attests a market price for the complete transaction,
    already expressed as VAT-exclusive RMB fen on the applicable sales basis.
    Raw quotes, disputed values and unconverted amounts are not verified. -/
inductive Price where
  | verifiedNetMarket (ref : Reference) (fen : Nat)
  | unverified | missing | authorityAssessment
  deriving DecidableEq, Repr

def inScope (r : Reference) (t : Trigger) : Prop :=
  0 < r.eventId ∧ 2026 ≤ r.year ∧ 0 < r.instantId ∧
    (t = .deemedArt5 ∨ t = .nonmonetary)

instance (r : Reference) (t : Trigger) : Decidable (inScope r t) := by
  unfold inScope
  infer_instance

/-- Positive-price slice only. None is no conclusion, not zero sales,
    invalidity of a zero price in law, or authority to reassess. -/
def salesFen (r : Reference) (t : Trigger) (p : Price) : Option Nat :=
  match p with
  | .verifiedNetMarket q n =>
    if inScope r t ∧ r = q ∧ 0 < n then some n else none
  | _ => none

theorem accepted_iff (r : Reference) (t : Trigger) (p : Price) (n : Nat) :
    salesFen r t p = some n ↔
      inScope r t ∧ p = .verifiedNetMarket r n ∧ 0 < n := by
  cases p <;> simp [salesFen]
  grind

theorem refused_iff (r : Reference) (t : Trigger) (p : Price) :
    salesFen r t p = none ↔
      ¬ inScope r t ∨ ¬ ∃ n, p = .verifiedNetMarket r n ∧ 0 < n := by
  cases h : salesFen r t p with
  | none =>
    simp only [true_iff]
    by_cases hs : inScope r t
    · right
      rintro ⟨n, hn⟩
      have he := (accepted_iff r t p n).mpr ⟨hs, hn⟩
      simp [h] at he
    · exact Or.inl hs
  | some n =>
    obtain ⟨hs, hn⟩ := (accepted_iff r t p n).mp h
    have hex : ∃ v, p = .verifiedNetMarket r v ∧ 0 < v := ⟨n, hn⟩
    simp [hs, hex]

theorem no_trigger (r : Reference) (t : Trigger) (p : Price)
    (h : t ≠ .deemedArt5) (k : t ≠ .nonmonetary) : salesFen r t p = none := by
  exact (refused_iff r t p).mpr (Or.inl (by simp [inScope, h, k]))

theorem mismatch (r q : Reference) (t : Trigger) (n : Nat)
    (h : r.eventId ≠ q.eventId ∨ r.year ≠ q.year ∨ r.instantId ≠ q.instantId) :
    salesFen r t (.verifiedNetMarket q n) = none := by
  have hne : r ≠ q := by rintro rfl; simp at h
  simp [salesFen, hne]

theorem no_zero (r : Reference) (t : Trigger) (p : Price) :
    salesFen r t p ≠ some 0 := by simp [accepted_iff]

theorem missing_price (r : Reference) (t : Trigger) : salesFen r t .missing = none := rfl

theorem no_assessment (r : Reference) (t : Trigger) :
    salesFen r t .authorityAssessment = none := rfl

theorem one_fen (r : Reference) (t : Trigger) (h : inScope r t) :
    salesFen r t (.verifiedNetMarket r 1) = some 1 :=
  (accepted_iff ..).mpr ⟨h, rfl, by decide⟩

private def sample : Reference := ⟨7, 2026, 4⟩

example : salesFen sample .deemedArt5 (.verifiedNetMarket sample 12500) = some 12500 := by decide
example : salesFen sample .nonmonetary (.verifiedNetMarket sample 1) = some 1 := by decide
example : salesFen sample .nonmonetary (.verifiedNetMarket sample 0) = none := by decide
example : salesFen sample .outside (.verifiedNetMarket sample 10) = none := by decide
example : salesFen sample .unresolved (.verifiedNetMarket sample 10) = none := by decide
example : salesFen sample .deemedArt5 (.verifiedNetMarket ⟨8, 2026, 4⟩ 10) = none := by decide
example : salesFen sample .nonmonetary (.verifiedNetMarket ⟨7, 2026, 5⟩ 10) = none := by decide
example : salesFen sample .deemedArt5 .missing = none := rfl
example : salesFen sample .nonmonetary .unverified = none := rfl
example : salesFen sample .deemedArt5 .authorityAssessment = none := rfl

end CnLaw.Semantics.VatMarketSalesValue
