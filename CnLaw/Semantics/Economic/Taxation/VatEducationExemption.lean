import Std

/-!
PRC VAT Law art. 24 para. 1(8), para. 2 and art. 38; Regulation art. 30;
MOF/STA Announcement 2026 No. 10, II(1)7(1)–(3), from 2026-01-01.
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
https://shanghai.chinatax.gov.cn/zcfw/zcfgk/zzs/202602/t479283.html

Item scope only. The caller verifies the applicable version and year, taxable
service context, supplier role and linkage of evidence to one supply and one
receipt. Do not submit employment wages, mixed receipts or disputed routing.
No ruling on other relief, separate accounting, waiver, invoicing or tax due.
-/
namespace CnLaw.Semantics.VatEducationExemption

inductive Fact where
  | yes | no | unknown
  deriving DecidableEq, Repr

inductive Fee where
  | tuition | lodging | textbook | exerciseBook | examRegistration
  deriving DecidableEq, Repr

/-- Standard fees require both official approval and collection at the prescribed
    standard. The school canteen route requires the school's own qualifying meal
    receipts, not merely a restaurant on campus. -/
inductive Receipt where
  | standard (kind : Fee) (approved atStandard : Fact)
  | meal (schoolCanteenCatering : Fact)
  | sponsorship | schoolSelection | otherConfirmed | unknown
  deriving DecidableEq, Repr

/-- School status under Regulation art. 30 and No. 10 II(1)7(2), including
    qualifying private and technical schools. No. 10 II(1)7(1) program and
    actual service delivery, enrollment and admissions plan are distinct facts. -/
structure School where
  qualifyingSchool : Fact
  listedProgram : Fact
  actualEducationService : Fact
  enrolled : Fact
  inAdmissionsPlan : Fact
  receipt : Receipt
  deriving DecidableEq, Repr

/-- The student must personally supply the service as work-study. No inference
    from a campus address, part-time label, stipend or student status alone. -/
inductive Supply where
  | bySchool (s : School)
  | byStudent (student personallySupplied workStudy : Fact)
  | outsideModel
  deriving DecidableEq, Repr

inductive Result where
  | withinItem | outsideItem | unresolved | outOfScope
  deriving DecidableEq, Repr

def Receipt.requirements : Receipt → List Fact
  | .standard _ a b => [a, b]
  | .meal c => [c]
  | .sponsorship | .schoolSelection | .otherConfirmed => [.no]
  | .unknown => [.unknown]

def School.requirements (s : School) : List Fact :=
  [s.qualifyingSchool, s.listedProgram, s.actualEducationService, s.enrolled,
    s.inAdmissionsPlan] ++ s.receipt.requirements

/-- One established disqualifier suffices, even if another fact is unknown. -/
private def classify (xs : List Fact) : Result :=
  if .no ∈ xs then .outsideItem
  else if .unknown ∈ xs then .unresolved else .withinItem

def assess (year : Nat) (s : Supply) : Result :=
  if year < 2026 then .outOfScope else
    match s with
    | .bySchool school => classify school.requirements
    | .byStudent a b c => classify [a, b, c]
    | .outsideModel => .outOfScope

theorem before_effective (y : Nat) (h : y < 2026) (s : Supply) :
    assess y s = .outOfScope := by simp [assess, h]

theorem outside_model (y : Nat) : assess y .outsideModel = .outOfScope := by
  simp [assess]

private theorem classify_iff (xs : List Fact) :
    classify xs = .withinItem ↔ ∀ x ∈ xs, x = .yes := by
  constructor
  · intro h x hx
    cases x with
    | yes => rfl
    | no => simp [classify, hx] at h
    | unknown => simp [classify, hx] at h; grind
  · intro h
    have hn : Fact.no ∉ xs := fun hm => by have := h _ hm; contradiction
    have hu : Fact.unknown ∉ xs := fun hm => by have := h _ hm; contradiction
    simp [classify, hn, hu]

theorem school_iff (y : Nat) (h : 2026 ≤ y) (s : School) :
    assess y (.bySchool s) = .withinItem ↔
      s.qualifyingSchool = .yes ∧ s.listedProgram = .yes ∧
      s.actualEducationService = .yes ∧ s.enrolled = .yes ∧
      s.inAdmissionsPlan = .yes ∧ ∀ x ∈ s.receipt.requirements, x = .yes := by
  simp [assess, Nat.not_lt.mpr h, classify_iff, School.requirements]

theorem standard_fee_iff (k : Fee) (a b : Fact) :
    (∀ x ∈ (Receipt.standard k a b).requirements, x = .yes) ↔ a = .yes ∧ b = .yes := by
  simp [Receipt.requirements]

theorem meal_iff (c : Fact) :
    (∀ x ∈ (Receipt.meal c).requirements, x = .yes) ↔ c = .yes := by
  simp [Receipt.requirements]

theorem school_outside (y : Nat) (h : 2026 ≤ y) (s : School) :
    assess y (.bySchool s) = .outsideItem ↔ Fact.no ∈ s.requirements := by
  simp [assess, Nat.not_lt.mpr h, classify]; grind

theorem school_unresolved (y : Nat) (h : 2026 ≤ y) (s : School) :
    assess y (.bySchool s) = .unresolved ↔
      Fact.no ∉ s.requirements ∧ Fact.unknown ∈ s.requirements := by
  simp [assess, Nat.not_lt.mpr h, classify]; grind

theorem student_iff (y : Nat) (h : 2026 ≤ y) (a b c : Fact) :
    assess y (.byStudent a b c) = .withinItem ↔ a = .yes ∧ b = .yes ∧ c = .yes := by
  simp [assess, Nat.not_lt.mpr h, classify_iff]

theorem student_outside (y : Nat) (h : 2026 ≤ y) (a b c : Fact) :
    assess y (.byStudent a b c) = .outsideItem ↔ a = .no ∨ b = .no ∨ c = .no := by
  simp [assess, Nat.not_lt.mpr h, classify, eq_comm]; grind

theorem student_unresolved (y : Nat) (h : 2026 ≤ y) (a b c : Fact) :
    assess y (.byStudent a b c) = .unresolved ↔
      Fact.no ∉ [a,b,c] ∧ Fact.unknown ∈ [a,b,c] := by
  simp [assess, Nat.not_lt.mpr h, classify]; grind

private def sample (r : Receipt) : School := ⟨.yes, .yes, .yes, .yes, .yes, r⟩
private def tuition := sample (.standard .tuition .yes .yes)

example : assess 2025 (.bySchool tuition) = .outOfScope := by decide
example : assess 2026 (.bySchool tuition) = .withinItem := by decide
example : assess 2026 (.bySchool {tuition with qualifyingSchool := .unknown}) = .unresolved := by decide
example : assess 2026 (.bySchool {tuition with listedProgram := .no}) = .outsideItem := by decide
example : assess 2026 (.bySchool {tuition with actualEducationService := .no}) = .outsideItem := by decide
example : assess 2026 (.bySchool {tuition with enrolled := .no}) = .outsideItem := by decide
example : assess 2026 (.bySchool {tuition with inAdmissionsPlan := .no}) = .outsideItem := by decide
example : assess 2026 (.bySchool (sample (.standard .lodging .yes .no))) = .outsideItem := by decide
example : assess 2026 (.bySchool (sample (.standard .textbook .unknown .yes))) = .unresolved := by decide
example : assess 2026 (.bySchool (sample (.meal .yes))) = .withinItem := by decide
example : assess 2026 (.bySchool (sample .sponsorship)) = .outsideItem := by decide
example : assess 2026 (.bySchool (sample .schoolSelection)) = .outsideItem := by decide
example : assess 2026 (.byStudent .yes .yes .yes) = .withinItem := by decide
example : assess 2026 (.byStudent .yes .yes .unknown) = .unresolved := by decide
example : assess 2026 (.byStudent .yes .no .yes) = .outsideItem := by decide
example : assess 2026 (.byStudent .no .yes .yes) = .outsideItem := by decide

end CnLaw.Semantics.VatEducationExemption
