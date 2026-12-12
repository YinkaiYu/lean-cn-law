import CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTerm

/-! Patent Law (2020 amendment), Art. 15, and Implementing Regulations
(2023 revision), Arts. 5 and 92–94. Dates are certified Gregorian ordinals and
cash amounts are in fen. This model checks one patent's default cash award.
The applicable version, the parties' arrangements and the facts of each case
are determinations supplied to the model. -/
namespace CnLaw.Semantics.PatentServiceAward

abbrev Kind := CnLaw.Semantics.PatentTerm.Kind

inductive Evidence where
  | established
  | absent
  | unresolved
  deriving DecidableEq, Repr

structure ScopeEvidence where
  serviceInvention : Evidence
  unitGrantedPatent : Evidence
  revisedRulesApply : Evidence
  deriving DecidableEq, Repr

inductive Scope where
  | covered
  | outside
  | unresolved
  deriving DecidableEq, Repr

/-- Order No. 559, Art. 17 concerns examination matters. Applicability of the
2023 revised award rules must be verified separately. -/
def scopeOf (facts : ScopeEvidence) : Scope :=
  if facts.serviceInvention = .absent ∨ facts.unitGrantedPatent = .absent ∨
      facts.revisedRulesApply = .absent then .outside
  else if facts.serviceInvention = .established ∧ facts.unitGrantedPatent = .established ∧
      facts.revisedRulesApply = .established then .covered
  else .unresolved

theorem scope_covered_iff (facts : ScopeEvidence) :
    scopeOf facts = .covered ↔
      facts.serviceInvention = .established ∧ facts.unitGrantedPatent = .established ∧
      facts.revisedRulesApply = .established := by
  unfold scopeOf
  split
  · next excluded =>
    simp only [reduceCtorEq, false_iff]
    intro confirmed
    rcases excluded with service | grantee | version
    · simp [service] at confirmed
    · simp [grantee] at confirmed
    · simp [version] at confirmed
  · split <;> simp [*]

structure Arrangements where
  agreement : Evidence
  lawfulRules : Evidence
  deriving DecidableEq, Repr

inductive Source where
  | agreementOrRules
  | statutoryDefault
  | unresolved
  deriving DecidableEq, Repr

/-- Evidence refers to an applicable provision of the relevant method and
amount. Selection leaves validity and any conflict between the two sources
to the caller. Supply separate records for the award and the remuneration. -/
def sourceOf (terms : Arrangements) : Source :=
  if terms.agreement = .established ∨ terms.lawfulRules = .established then .agreementOrRules
  else if terms.agreement = .absent ∧ terms.lawfulRules = .absent then .statutoryDefault
  else .unresolved

theorem agreement_or_rules_controls_iff (terms : Arrangements) :
    sourceOf terms = .agreementOrRules ↔
      terms.agreement = .established ∨ terms.lawfulRules = .established := by
  unfold sourceOf
  split <;> simp [*]
  split <;> simp

theorem statutory_default_iff (terms : Arrangements) :
    sourceOf terms = .statutoryDefault ↔
      terms.agreement = .absent ∧ terms.lawfulRules = .absent := by
  unfold sourceOf
  split
  · next provided =>
    simp only [reduceCtorEq, false_iff]
    intro missing
    rcases provided with agreement | rules
    · simp [agreement] at missing
    · simp [rules] at missing
  · split <;> simp [*]

def minimumFen : Kind → Nat
  | .invention => 400000
  | .utility | .design => 150000

/-- Supply the certified last day three months from the grant announcement.
Art. 5 excludes the starting day when counting, uses the corresponding day
or month-end, and shifts a legal holiday deadline to the next working day. -/
abbrev AwardCalendar := Nat → Option Nat

structure Payment where
  day : Nat
  fen : Nat
  deriving DecidableEq, Repr

inductive DefaultCheck where
  | deadlineUnresolved
  | inconsistentDeadline
  | paymentUnresolved
  | paymentBeforeAnnouncement
  | assessed (meetsMinimum withinDeadline : Bool)
  deriving DecidableEq, Repr

/-- Day-level comparison of a single documented cash award. Payment on the
announcement day can be checked even though counting starts the following
day. An earlier payment needs separate legal and factual review. -/
def checkDefault (kind : Kind) (calendar : AwardCalendar) (announcement : Nat)
    (payment : Option Payment) : DefaultCheck :=
  match calendar announcement with
  | none => .deadlineUnresolved
  | some last =>
    if last ≤ announcement then .inconsistentDeadline
    else
      match payment with
      | none => .paymentUnresolved
      | some paid =>
        if paid.day < announcement then .paymentBeforeAnnouncement
        else .assessed (decide (minimumFen kind ≤ paid.fen)) (decide (paid.day ≤ last))

inductive AwardCheck where
  | outsideScope
  | scopeUnresolved
  | reviewAgreementOrRules
  | termsUnresolved
  | statutoryDefault (check : DefaultCheck)
  deriving DecidableEq, Repr

def checkAward (facts : ScopeEvidence) (terms : Arrangements) (kind : Kind)
    (calendar : AwardCalendar) (announcement : Nat) (payment : Option Payment) : AwardCheck :=
  match scopeOf facts with
  | .outside => .outsideScope
  | .unresolved => .scopeUnresolved
  | .covered =>
    match sourceOf terms with
    | .agreementOrRules => .reviewAgreementOrRules
    | .unresolved => .termsUnresolved
    | .statutoryDefault => .statutoryDefault (checkDefault kind calendar announcement payment)

theorem award_enters_default_iff (facts : ScopeEvidence) (terms : Arrangements) (kind : Kind)
    (calendar : AwardCalendar) (announcement : Nat) (payment : Option Payment)
    (result : DefaultCheck) :
    checkAward facts terms kind calendar announcement payment = .statutoryDefault result ↔
      scopeOf facts = .covered ∧ terms.agreement = .absent ∧ terms.lawfulRules = .absent ∧
      checkDefault kind calendar announcement payment = result := by
  rw [← @and_assoc (terms.agreement = .absent), ← statutory_default_iff terms]
  unfold checkAward
  cases scopeOf facts <;> cases sourceOf terms <;> simp

theorem award_terms_unresolved_iff (facts : ScopeEvidence) (terms : Arrangements)
    (kind : Kind) (calendar : AwardCalendar) (announcement : Nat) (payment : Option Payment) :
    checkAward facts terms kind calendar announcement payment = .termsUnresolved ↔
      scopeOf facts = .covered ∧ sourceOf terms = .unresolved := by
  unfold checkAward
  cases scopeOf facts <;> cases sourceOf terms <;> simp

theorem default_assessment_iff {kind : Kind} {calendar : AwardCalendar}
    {announcement : Nat} {payment : Option Payment} {amount timely : Bool} :
    checkDefault kind calendar announcement payment = .assessed amount timely ↔
      ∃ last paid, calendar announcement = some last ∧ announcement < last ∧
        payment = some paid ∧ announcement ≤ paid.day ∧
        decide (minimumFen kind ≤ paid.fen) = amount ∧ decide (paid.day ≤ last) = timely := by
  unfold checkDefault
  cases hLast : calendar announcement with
  | none => simp
  | some last =>
    cases payment with
    | none => by_cases deadline : last ≤ announcement <;> simp [deadline]
    | some paid =>
      by_cases deadline : last ≤ announcement
      · simp [deadline, Nat.not_lt.mpr deadline]
      · by_cases before : paid.day < announcement
        · simp [deadline, before, Nat.not_le.mpr before]
        · simp [deadline, before, Nat.lt_of_not_ge deadline, Nat.le_of_not_gt before]

theorem default_missing_deadline {kind : Kind} {calendar : AwardCalendar} {announcement : Nat}
    (h : calendar announcement = none) (payment : Option Payment) :
    checkDefault kind calendar announcement payment = .deadlineUnresolved := by
  simp [checkDefault, h]

theorem default_inconsistent_deadline {kind : Kind} {calendar : AwardCalendar}
    {announcement last : Nat} (h : calendar announcement = some last) (invalid : last ≤ announcement)
    (payment : Option Payment) :
    checkDefault kind calendar announcement payment = .inconsistentDeadline := by
  simp [checkDefault, h, invalid]

theorem default_missing_payment {kind : Kind} {calendar : AwardCalendar}
    {announcement last : Nat} (h : calendar announcement = some last)
    (after : announcement < last) :
    checkDefault kind calendar announcement none = .paymentUnresolved := by
  simp [checkDefault, h, Nat.not_le.mpr after]

theorem default_pre_announcement {kind : Kind} {calendar : AwardCalendar}
    {announcement last : Nat} {paid : Payment} (h : calendar announcement = some last)
    (after : announcement < last) (early : paid.day < announcement) :
    checkDefault kind calendar announcement (some paid) = .paymentBeforeAnnouncement := by
  simp [checkDefault, h, Nat.not_le.mpr after, early]

theorem exact_minimum_on_last_day (kind : Kind) {calendar : AwardCalendar}
    {announcement last : Nat} (h : calendar announcement = some last)
    (after : announcement < last) :
    checkDefault kind calendar announcement (some ⟨last, minimumFen kind⟩) =
      .assessed true true := by
  exact default_assessment_iff.mpr ⟨last, _, h, after, rfl, Nat.le_of_lt after, by simp, by simp⟩

theorem one_fen_short_on_last_day (kind : Kind) {calendar : AwardCalendar}
    {announcement last : Nat} (h : calendar announcement = some last)
    (after : announcement < last) :
    checkDefault kind calendar announcement (some ⟨last, minimumFen kind - 1⟩) =
      .assessed false true := by
  have short : ¬ minimumFen kind ≤ minimumFen kind - 1 := by cases kind <;> decide
  exact default_assessment_iff.mpr
    ⟨last, _, h, after, rfl, Nat.le_of_lt after, by simp [short], by simp⟩

theorem exact_minimum_one_day_late (kind : Kind) {calendar : AwardCalendar}
    {announcement last : Nat} (h : calendar announcement = some last)
    (after : announcement < last) :
    checkDefault kind calendar announcement (some ⟨last + 1, minimumFen kind⟩) =
      .assessed true false := by
  exact default_assessment_iff.mpr
    ⟨last, _, h, after, rfl, show announcement ≤ last + 1 by omega, by simp, by simp⟩

inductive PreferentialReview where
  | outsideScope
  | scopeUnresolved
  | reviewRequired
  | causalAdoptionUnresolved
  | causalAdoptionAbsent
  deriving DecidableEq, Repr

/-- Art. 93(2) flags the qualitative requirement when the unit adopted the
inventor or designer's suggestion and that adoption led to the invention.
Review includes its application alongside any agreement or lawful rules. -/
def preferentialReview (facts : ScopeEvidence) (causalAdoption : Evidence) : PreferentialReview :=
  match scopeOf facts, causalAdoption with
  | .outside, _ => .outsideScope
  | .unresolved, _ => .scopeUnresolved
  | .covered, .established => .reviewRequired
  | .covered, .unresolved => .causalAdoptionUnresolved
  | .covered, .absent => .causalAdoptionAbsent

theorem preferential_review_required_iff (facts : ScopeEvidence) (causalAdoption : Evidence) :
    preferentialReview facts causalAdoption = .reviewRequired ↔
      scopeOf facts = .covered ∧ causalAdoption = .established := by
  unfold preferentialReview
  cases scopeOf facts <;> cases causalAdoption <;> simp

inductive RemunerationCheck where
  | outsideScope
  | scopeUnresolved
  | implementationUnresolved
  | implementationAbsent
  | reviewAgreementOrRules
  | termsUnresolved
  | reviewTechnologyTransferLaw
  deriving DecidableEq, Repr

/-- Patent Law Art. 15 and Implementing Regulations Art. 94. Art. 15 calls for
reasonable remuneration after implementation, considering its dissemination,
application and economic benefits. The default refers to the Law on Promoting
the Transformation of Scientific and Technological Achievements. -/
def checkRemuneration (facts : ScopeEvidence) (implemented : Evidence)
    (terms : Arrangements) : RemunerationCheck :=
  match scopeOf facts, implemented with
  | .outside, _ => .outsideScope
  | .unresolved, _ => .scopeUnresolved
  | .covered, .unresolved => .implementationUnresolved
  | .covered, .absent => .implementationAbsent
  | .covered, .established =>
    match sourceOf terms with
    | .agreementOrRules => .reviewAgreementOrRules
    | .unresolved => .termsUnresolved
    | .statutoryDefault => .reviewTechnologyTransferLaw

theorem remuneration_referral_iff (facts : ScopeEvidence) (implemented : Evidence)
    (terms : Arrangements) :
    checkRemuneration facts implemented terms = .reviewTechnologyTransferLaw ↔
      scopeOf facts = .covered ∧ implemented = .established ∧
      terms.agreement = .absent ∧ terms.lawfulRules = .absent := by
  rw [← statutory_default_iff terms]
  unfold checkRemuneration
  cases scopeOf facts <;> cases implemented <;> cases sourceOf terms <;> simp

private def certifiedExampleCalendar : AwardCalendar
  | 738935 => some 739026
  | _ => none

private def coveredExample : ScopeEvidence := ⟨.established, .established, .established⟩
private def absentTerms : Arrangements := ⟨.absent, .absent⟩

-- 19 February 2024 (738935) to 19 May 2024 (Sunday), shifted to 20 May 2024 (739026).
-- The examples use Gregorian ordinals with 1 January 1 as day 1.
example : checkAward coveredExample absentTerms .invention certifiedExampleCalendar
    738935 (some ⟨739026, 400000⟩) = .statutoryDefault (.assessed true true) := by decide
example : checkAward coveredExample absentTerms .invention certifiedExampleCalendar
    738935 (some ⟨739026, 399999⟩) = .statutoryDefault (.assessed false true) := by decide
example : checkAward coveredExample absentTerms .utility certifiedExampleCalendar
    738935 (some ⟨739026, 150000⟩) = .statutoryDefault (.assessed true true) := by decide
example : checkAward coveredExample absentTerms .utility certifiedExampleCalendar
    738935 (some ⟨739026, 149999⟩) = .statutoryDefault (.assessed false true) := by decide
example : checkAward coveredExample absentTerms .design certifiedExampleCalendar
    738935 (some ⟨739026, 150000⟩) = .statutoryDefault (.assessed true true) := by decide
example : checkAward coveredExample absentTerms .design certifiedExampleCalendar
    738935 (some ⟨739026, 149999⟩) = .statutoryDefault (.assessed false true) := by decide
example : checkAward coveredExample absentTerms .invention certifiedExampleCalendar
    738935 (some ⟨739027, 400000⟩) = .statutoryDefault (.assessed true false) := by decide
example : checkAward coveredExample ⟨.established, .unresolved⟩ .invention certifiedExampleCalendar
    738935 (some ⟨739026, 399999⟩) = .reviewAgreementOrRules := by decide
example : checkAward coveredExample ⟨.absent, .unresolved⟩ .invention certifiedExampleCalendar
    738935 (some ⟨739026, 400000⟩) = .termsUnresolved := by decide

end CnLaw.Semantics.PatentServiceAward
