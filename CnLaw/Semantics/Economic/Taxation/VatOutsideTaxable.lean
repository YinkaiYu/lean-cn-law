import CnLaw.Semantics.Economic.Taxation.VatFilingBaseline

/-!
《中华人民共和国增值税法》第六条第（一）至（四）项、第三十八条（2026-01-01 起施行）。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html

Only a positive Art. 6 result means 不属于应税交易，不征收增值税. No converse,
exemption, rate, tax amount, input-credit or filing inference. In particular,
Art. 15 of the Implementing Regulation concerns the sales base for specified
pass-through amounts, not an exclusion of an agent's own service.
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
-/
namespace CnLaw.Semantics.VatOutsideTaxable

open VatFilingBaseline (Date eligible)

/-- One independently identified item, possibly after external separation.
    Never apply a component's facts to the unsplit transaction. -/
inductive Scope where
  | single | unsplit | unknown
  deriving Repr, DecidableEq

/-- Verified by the caller for this same item; a label alone is unknown. -/
inductive Fact where
  | yes | no | unknown
  deriving Repr, DecidableEq

inductive Levy where
  | administrativeOrInstitutionalFee | governmentFund | other | unknown
  deriving Repr, DecidableEq

/-- An actual taking affecting the recipient, not a proposal. -/
inductive Taking where
  | expropriation | requisition | neither | unknown
  deriving Repr, DecidableEq

inductive InterestSource where
  | deposit | loan | other | unknown
  deriving Repr, DecidableEq

/-- One candidate characterization. The caller checks the employment relationship,
    legal nature of the levy, taking or deposit, and each causal link.
    Wage or salary and compensation refer to income obtained for that service
    or taking, not a promised payment or an unrelated receipt. -/
inductive Evidence where
  | service (employee forOwnEmployer wageOrSalaryForService : Fact)
  | collection (kind : Levy) (collectedAsSuch : Fact)
  | compensation (actual : Taking) (lawful compensatedForThatTaking : Fact)
  | interest (source : InterestSource) (interestIncomeReceived : Fact)
  | unknown
  deriving Repr, DecidableEq

inductive Ground where
  | employeeService | publicCollection | takingCompensation | depositInterest
  deriving Repr, DecidableEq

/-- notMatched concerns the submitted candidate only; it never means taxable. -/
inductive Outcome where
  | excluded (ground : Ground) | unresolved | outsideScope | notMatched
  deriving Repr, DecidableEq

def Evidence.incomplete : Evidence → Bool
  | .service a b c => a == .unknown || b == .unknown || c == .unknown
  | .collection k r => k == .unknown || r == .unknown
  | .compensation t l c => t == .unknown || l == .unknown || c == .unknown
  | .interest s r => s == .unknown || r == .unknown
  | .unknown => true

private def assess (e : Evidence) : Outcome :=
  if e.incomplete then .unresolved else
    match e with
    | .service .yes .yes .yes => .excluded .employeeService
    | .collection .administrativeOrInstitutionalFee .yes
    | .collection .governmentFund .yes => .excluded .publicCollection
    | .compensation .expropriation .yes .yes
    | .compensation .requisition .yes .yes => .excluded .takingCompensation
    | .interest .deposit .yes => .excluded .depositInterest
    | _ => .notMatched

/-- The date governing the applicable version is independently established;
    reuse only calendar validity and the effective date, not a tax point. -/
def classify (date : Option Date) (scope : Scope) (e : Evidence) : Outcome :=
  match date with
  | none => .unresolved
  | some d =>
    if eligible d then
      match scope with
      | .single => assess e
      | .unsplit => .outsideScope
      | .unknown => .unresolved
    else .outsideScope

/-- Declarative specification of Art. 6, in statutory order. -/
def Supports (e : Evidence) : Ground → Prop
  | .employeeService => e = .service .yes .yes .yes
  | .publicCollection => e = .collection .administrativeOrInstitutionalFee .yes ∨
      e = .collection .governmentFund .yes
  | .takingCompensation => e = .compensation .expropriation .yes .yes ∨
      e = .compensation .requisition .yes .yes
  | .depositInterest => e = .interest .deposit .yes

private theorem assess_iff (e : Evidence) (g : Ground) :
    assess e = .excluded g ↔ Supports e g := by
  constructor
  · unfold assess
    split
    · simp
    · split <;> simp <;> rintro rfl <;> simp [Supports]
  · cases g <;> simp only [Supports] <;> rintro (rfl | rfl) <;> rfl

theorem excluded_iff (date : Option Date) (s : Scope) (e : Evidence) (g : Ground) :
    classify date s e = .excluded g ↔
      (∃ d, date = some d ∧ eligible d = true) ∧ s = .single ∧ Supports e g := by
  cases date with
  | none => simp [classify]
  | some d => cases s <;> cases h : eligible d <;> simp [classify, h, assess_iff]

theorem invalid_date_refused (d : Date) (s : Scope) (e : Evidence) (h : eligible d = false) :
    classify (some d) s e = .outsideScope := by simp [classify, h]

theorem missing_date_unresolved (s : Scope) (e : Evidence) :
    classify none s e = .unresolved := rfl

theorem non_single_refused (date : Option Date) (s : Scope) (e : Evidence) (g : Ground)
    (h : s ≠ .single) : classify date s e ≠ .excluded g := by
  simp [excluded_iff, h]

theorem incomplete_refused (date : Option Date) (s : Scope) (e : Evidence) (g : Ground)
    (h : e.incomplete = true) : classify date s e ≠ .excluded g := by
  cases date with
  | none => simp [classify]
  | some d => cases s <;> cases hd : eligible d <;> simp [classify, hd, assess, h]

theorem incomplete_unresolved (d : Date) (e : Evidence)
    (hd : eligible d = true) (h : e.incomplete = true) :
    classify (some d) .single e = .unresolved := by simp [classify, hd, assess, h]

theorem mismatch_notMatched (d : Date) (e : Evidence)
    (hd : eligible d = true) (hc : e.incomplete = false) (h : ∀ g, ¬ Supports e g) :
    classify (some d) .single e = .notMatched := by
  simp only [classify, hd, ite_true, assess, hc, Bool.false_eq_true, ite_false]
  have h₁ := h .employeeService
  have h₂ := h .publicCollection
  have h₃ := h .takingCompensation
  have h₄ := h .depositInterest
  split <;> simp_all [Supports]

private def start : Option Date := some ⟨2026, 1, 1⟩

-- (一) Employee service, not a contractor fee or a service to another party.
example : classify start .single (.service .yes .yes .yes) = .excluded .employeeService := rfl
example : classify start .single (.service .no .yes .yes) = .notMatched := rfl
example : classify start .single (.service .yes .no .yes) = .notMatched := rfl
example : classify start .single (.service .yes .yes .no) = .notMatched := rfl
example : classify start .single (.service .unknown .yes .yes) = .unresolved := rfl

-- (二) Actual collection of the qualifying item. A label is not a classification.
example : classify start .single (.collection .administrativeOrInstitutionalFee .yes) =
    .excluded .publicCollection := rfl
example : classify start .single (.collection .governmentFund .yes) =
    .excluded .publicCollection := rfl
example : classify start .single (.collection .other .yes) = .notMatched := rfl
example : classify start .single (.collection .governmentFund .no) = .notMatched := rfl
example : classify start .single (.collection .unknown .yes) = .unresolved := rfl
example : classify start .unsplit (.collection .governmentFund .yes) = .outsideScope := rfl

-- (三) Neither ordinary damages nor a taking without the confirmed causal link suffices.
example : classify start .single (.compensation .expropriation .yes .yes) =
    .excluded .takingCompensation := rfl
example : classify start .single (.compensation .requisition .yes .yes) =
    .excluded .takingCompensation := rfl
example : classify start .single (.compensation .neither .no .no) = .notMatched := rfl
example : classify start .single (.compensation .requisition .no .yes) = .notMatched := rfl
example : classify start .single (.compensation .expropriation .yes .no) = .notMatched := rfl
example : classify start .single (.compensation .requisition .unknown .yes) = .unresolved := rfl

-- (四) Interest received on a deposit, not loan interest or principal.
example : classify start .single (.interest .deposit .yes) = .excluded .depositInterest := rfl
example : classify start .single (.interest .loan .yes) = .notMatched := rfl
example : classify start .single (.interest .deposit .no) = .notMatched := rfl
example : classify start .single (.interest .unknown .yes) = .unresolved := rfl

example : classify none .single (.interest .deposit .yes) = .unresolved := rfl
example : classify (some ⟨2025, 12, 31⟩) .single (.interest .deposit .yes) = .outsideScope := rfl
example : classify (some ⟨2026, 2, 29⟩) .single (.interest .deposit .yes) = .outsideScope := rfl
example : classify (some ⟨2028, 2, 29⟩) .single (.interest .deposit .yes) =
    .excluded .depositInterest := rfl
example : classify start .unknown (.interest .deposit .yes) = .unresolved := rfl
example : classify start .single .unknown = .unresolved := rfl

end CnLaw.Semantics.VatOutsideTaxable
