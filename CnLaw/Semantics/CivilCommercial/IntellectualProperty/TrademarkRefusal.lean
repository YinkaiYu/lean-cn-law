import CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkCalendar

/-!
# 商标注册申请驳回、不予公告 / Refusal without publication

Text comparison: Trademark Law (2019 amendment) arts. 34, 36 and Trademark Law
(2026 revision) arts. 37, 39(1), 41, 87. The 2026 text takes effect on 2027-01-01
(Presidential Order No. 77). The 2014 Implementing Regulations arts. 9–12
distinguish filing dates, service, excluded periods, and calendar computation.

This model uses legally verified filing and service dates. Authority receipt of an
application is a separate fact from its filing, acceptance, and the decision's
service. For litigation, filing and service dates must be established under the
applicable rules. The names of authorities below follow the respective statutes.
Use of the 2026 text with implementing or calendar rules requires independent
verification of those rules' applicability. Workday data includes adjusted workdays.
-/

namespace CnLaw.Semantics.TrademarkRefusal

open CnLaw.Semantics.TrademarkCalendar

inductive Version where
  | amendment2019
  | revision2026
  deriving DecidableEq, Repr

inductive Path where
  | refusalWithoutPublication
  | nonregistrationAfterOpposition
  deriving DecidableEq, Repr

def amendmentStart : Nat := (⟨2019, 11, 1⟩ : Date).dayNumber
def revisionStart : Nat := (⟨2027, 1, 1⟩ : Date).dayNumber

/-- The caller supplies the span of relevant procedural events and observations.
    A cross-period span requires a separately verified transition rule. Article 87
    does not itself assign a version to a pending refusal review. -/
def versionForPeriod (path : Path) (first last : Nat) : Option Version :=
  if path = .nonregistrationAfterOpposition ∨ last < first ∨ first < amendmentStart then none
  else if revisionStart ≤ first then some .revision2026
  else if last < revisionStart then some .amendment2019
  else none

inductive ReviewAuthority where
  | trademarkReviewAndAdjudicationBoard
  | stateCouncilTrademarkAdministrationDepartment
  deriving DecidableEq, Repr

def reviewAuthority : Version → ReviewAuthority
  | .amendment2019 => .trademarkReviewAndAdjudicationBoard
  | .revision2026 => .stateCouncilTrademarkAdministrationDepartment

inductive ApprovingAuthority where
  | stateCouncilAdministrationForIndustryAndCommerce
  | headOfStateCouncilTrademarkAdministrationDepartment
  deriving DecidableEq, Repr

def extensionApprover : Version → ApprovingAuthority
  | .amendment2019 => .stateCouncilAdministrationForIndustryAndCommerce
  | .revision2026 => .headOfStateCouncilTrademarkAdministrationDepartment

inductive Extension where
  | noApproval
  /-- Confirmed approval without an exercise of the permitted extension. -/
  | approvalOnly
  | extensionDecided (specialCircumstancesRequiringExtension : Bool) (authority : ApprovingAuthority)
  | unverified
  deriving Repr

def reviewMonths (version : Version) : Extension → Option Nat
  | .noApproval | .approvalOnly => some 9
  | .extensionDecided special authority =>
    some (if special = true ∧ authority = extensionApprover version then 12 else 9)
  | .unverified => none

structure Calendar where
  lastVerified : Nat
  /-- True is a working day, false is a holiday; no value is unavailable evidence. -/
  isWorkday : Nat → Option Bool

private def findWorkday (dayKind : Nat → Option Bool) (day : Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
    match dayKind day with
    | some true => some day
    | some false => findWorkday dayKind (day + 1) fuel
    | none => none

def Calendar.adjust (calendar : Calendar) (nominal : Nat) : Option Nat :=
  if nominal ≤ calendar.lastVerified then
    findWorkday calendar.isWorkday nominal (calendar.lastVerified - nominal + 1)
  else none

inductive PartyRemedy where
  | requestReview
  | sue
  deriving Repr

def partyDays : PartyRemedy → Nat
  | .requestReview => 15
  | .sue => 30

/-- For review, the trigger is receipt of the refusal notice; for litigation it is
    receipt of the review-decision notice. The trigger date is day zero.
    The caller supplies the calendar whose application has been verified. -/
def partyDeadline (calendar : Calendar) (remedy : PartyRemedy)
    (noticeReceipt : Option Nat) : Option Nat := do
  let receipt ← noticeReceipt
  if receipt = 0 then none else calendar.adjust (receipt + partyDays remedy)

inductive ReviewExclusionReason where
  | serviceByPublicNotice
  | supplementaryEvidenceDocumentCorrectionOrNewResponseAfterPartyChange
  | sameDayApplicationEvidenceNegotiationOrLots
  | determinationOfPriority
  | priorRightCaseOnApplicantRequest
  deriving Repr

/-- Article 11 of the 2014 Implementing Regulations supplies grounds for excluding
    periods from examination and adjudication. Whether an exclusion applies and
    its legal effect on the unrolled deadline must be verified for the file.
    This input binds that determination to the nominal date before holiday adjustment.
    An opaque determination avoids treating suspension alone or overlapping dates
    as automatic additions to the clock. -/
inductive ReviewExclusions where
  | noneVerified
  | verifiedAdjustment (reason : ReviewExclusionReason) (nominal adjusted : Nat)
  | unverified
  deriving Repr

def ReviewExclusions.adjust (exclusions : ReviewExclusions) (nominal : Nat) : Option Nat :=
  match exclusions with
  | .noneVerified => some nominal
  | .verifiedAdjustment _ base adjusted =>
    if base = nominal ∧ nominal ≤ adjusted then some adjusted else none
  | .unverified => none

/-- Triggered by authority receipt of the review application. The resulting date
    concerns making the review decision. The written notice obligation is separate. -/
def reviewDecisionDeadline (calendar : Calendar) (version : Version)
    (authorityReceipt : Option Date) (extension : Extension)
    (exclusions : ReviewExclusions) : Option Nat := do
  let receipt ← authorityReceipt
  let months ← reviewMonths version extension
  let nominal ← receipt.monthAnniversary months
  let adjusted ← exclusions.adjust nominal.dayNumber
  calendar.adjust adjusted

inductive SuspensionRule where
  | outsideRevisionArticle41
  | maySuspend
  | groundNotEstablished
  | resumePromptly
  | suspensionGroundContinues
  deriving DecidableEq, Repr

inductive ReviewProceeding where
  | active (priorInterestDependsOnPendingJudicialOrAdministrativeCase : Bool)
  | suspended (groundCeased : Bool)
  deriving Repr

/-- Article 41 concerns procedural discretion and resumption. The caller verifies
    the underlying facts and version. Excluded time is independently established. -/
def suspensionUnderArticle41 (version : Version) (proceeding : ReviewProceeding) :
    SuspensionRule :=
  match version, proceeding with
  | .amendment2019, _ => .outsideRevisionArticle41
  | .revision2026, .active true => .maySuspend
  | .revision2026, .active false => .groundNotEstablished
  | .revision2026, .suspended true => .resumePromptly
  | .revision2026, .suspended false => .suspensionGroundContinues

inductive RemedyEvidence where
  | recordedFiling (filingDate : Nat)
  | confirmedNoTimelyRemedyThrough (coveredThrough : Nat)
  | recordsIncomplete
  deriving Repr

inductive Effect where
  | needsVerification
  | windowStillOpen
  | timelyRemedy
  | effectiveAfterExpiry
  deriving DecidableEq, Repr

/-- The statutory expiry branch for the refusal decision (review) and review
    decision (litigation). A bare late entry does not establish evidence coverage.
    The model observes whole days: the last permissible day must have passed. -/
def effectAfterExpiry (noticeReceipt deadline : Option Nat) (asOf : Nat)
    (evidence : RemedyEvidence) : Effect :=
  match noticeReceipt, deadline with
  | some receipt, some last =>
    if receipt = 0 ∨ last ≤ receipt ∨ asOf < receipt then .needsVerification else
      match evidence with
      | .recordedFiling filed =>
        if receipt ≤ filed ∧ filed ≤ last ∧ filed ≤ asOf then .timelyRemedy
        else .needsVerification
      | .confirmedNoTimelyRemedyThrough covered =>
        if asOf ≤ last then .windowStillOpen
        else if last ≤ covered ∧ covered ≤ asOf then .effectiveAfterExpiry
        else .needsVerification
      | .recordsIncomplete =>
        if asOf ≤ last then .windowStillOpen else .needsVerification
  | _, _ => .needsVerification

/-- Closed interval for a legally verified act date. As the trigger is day zero,
    an act on that day after the relevant triggering event can be timely. -/
def timely (trigger deadline act : Nat) : Bool :=
  decide (trigger ≤ act ∧ act ≤ deadline)

structure RefusalCase where
  path : Path
  firstRelevantDay : Nat
  observedThrough : Nat
  refusalNoticeReceipt : Option Nat
  applicationReceivedByAuthority : Option Date
  reviewDecisionNoticeReceipt : Option Nat
  extension : Extension
  reviewExclusions : ReviewExclusions
  reviewEvidence : RemedyEvidence
  litigationEvidence : RemedyEvidence

structure RefusalDeadlines where
  requestReview : Option Nat
  makeReviewDecision : Option Nat
  bringLawsuit : Option Nat
  deriving Repr

structure RefusalOutcome where
  version : Version
  deadlines : RefusalDeadlines
  refusalEffect : Effect
  reviewDecisionEffect : Effect
  deriving Repr

inductive CaseAssessment where
  | outsideScope
  | needsVerification
  | assessed (outcome : RefusalOutcome)
  deriving Repr

private def datesInObservedPeriod (file : RefusalCase) : Bool :=
  let authorityReceipt := file.applicationReceivedByAuthority.map Date.dayNumber
  let filing : RemedyEvidence → Option Nat
    | .recordedFiling day => some day
    | _ => none
  let dates := [file.refusalNoticeReceipt, filing file.reviewEvidence, authorityReceipt,
    file.reviewDecisionNoticeReceipt, filing file.litigationEvidence]
  let verifiedDates := dates.filterMap id
  let inObservedPeriod := verifiedDates.all fun day =>
    decide (file.firstRelevantDay ≤ day ∧ day ≤ file.observedThrough)
  let ordered := decide (verifiedDates.Pairwise (· ≤ ·))
  let validReceipt := match file.applicationReceivedByAuthority with
    | some receipt => receipt.valid
    | none => true
  inObservedPeriod && ordered && validReceipt

/-- The same file cannot establish both absence of timely review and receipt
of that application within the covered window. A later receipt alone says
nothing about the filing date (Regulation 9). A substantive review decision
also calls for reconciliation before the original refusal can be treated as final. -/
def conflictingReview (file : RefusalCase) (deadline : Option Nat) : Bool :=
  match file.reviewEvidence, deadline with
  | .confirmedNoTimelyRemedyThrough covered, some last =>
    let received := file.applicationReceivedByAuthority.map Date.dayNumber
    received.any (fun day => decide (day ≤ last ∧ day ≤ covered)) ||
      file.reviewDecisionNoticeReceipt.any (fun day => decide (day ≤ covered ∨ last ≤ covered))
  | _, _ => false

theorem receipt_contradicts_absence (file : RefusalCase) (last covered : Nat) (d : Date)
    (absence : file.reviewEvidence = .confirmedNoTimelyRemedyThrough covered)
    (receipt : file.applicationReceivedByAuthority = some d)
    (timelyReceipt : d.dayNumber ≤ last) (withinEvidence : d.dayNumber ≤ covered) :
    conflictingReview file (some last) = true := by
  simp [conflictingReview, absence, receipt, timelyReceipt, withinEvidence]

/-- File-level entry point. The calendar input is present only after verification
    of the calendar rules for the remedies and text at issue. A calculation that
    requires crossing the statutory transition is held for review along with any
    file whose observed span already crosses it. -/
def assessCase (file : RefusalCase) (verifiedCalendar : Option Calendar) : CaseAssessment :=
  if file.path = .nonregistrationAfterOpposition then .outsideScope else
    match versionForPeriod file.path file.firstRelevantDay file.observedThrough, verifiedCalendar with
    | some version, some calendar =>
      if !datesInObservedPeriod file then .needsVerification else
        let deadlines : RefusalDeadlines := {
          requestReview := partyDeadline calendar .requestReview file.refusalNoticeReceipt
          makeReviewDecision := reviewDecisionDeadline calendar version file.applicationReceivedByAuthority
            file.extension file.reviewExclusions
          bringLawsuit := partyDeadline calendar .sue file.reviewDecisionNoticeReceipt
        }
        let relevantEnd := [deadlines.requestReview, deadlines.makeReviewDecision, deadlines.bringLawsuit]
          |>.foldl (fun last deadline => max last (deadline.getD last)) file.observedThrough
        if conflictingReview file deadlines.requestReview then .needsVerification
        else if versionForPeriod file.path file.firstRelevantDay relevantEnd = some version then
          .assessed ⟨version, deadlines,
            effectAfterExpiry file.refusalNoticeReceipt deadlines.requestReview
              file.observedThrough file.reviewEvidence,
            effectAfterExpiry file.reviewDecisionNoticeReceipt deadlines.bringLawsuit
              file.observedThrough file.litigationEvidence⟩
        else .needsVerification
    | _, _ => .needsVerification

theorem opposition_out_of_scope (first last : Nat) :
    versionForPeriod .nonregistrationAfterOpposition first last = none := by
  simp [versionForPeriod]

theorem invalid_period_unresolved (path : Path) (first last : Nat) (h : last < first) :
    versionForPeriod path first last = none := by
  simp [versionForPeriod, h]

theorem cross_period_unresolved (first last : Nat)
    (hfirst : first < revisionStart) (hlast : revisionStart ≤ last) :
    versionForPeriod .refusalWithoutPublication first last = none := by
  have horder : ¬ last < first := by omega
  by_cases h : first < amendmentStart
  · simp [versionForPeriod, h]
  · have hnotFirst : ¬ revisionStart ≤ first := by omega
    have hnotLast : ¬ last < revisionStart := by omega
    simp [versionForPeriod, h, horder, hnotFirst, hnotLast]

theorem opposition_case_excluded (file : RefusalCase) (calendar : Option Calendar)
    (h : file.path = .nonregistrationAfterOpposition) :
    assessCase file calendar = .outsideScope := by
  simp [assessCase, h]

theorem cross_period_case_held_for_verification (file : RefusalCase) (calendar : Option Calendar)
    (hpath : file.path = .refusalWithoutPublication)
    (hfirst : file.firstRelevantDay < revisionStart)
    (hlast : revisionStart ≤ file.observedThrough) :
    assessCase file calendar = .needsVerification := by
  simp [assessCase, hpath, cross_period_unresolved _ _ hfirst hlast]

theorem missing_calendar_rules_hold_case (file : RefusalCase)
    (hpath : file.path = .refusalWithoutPublication) :
    assessCase file none = .needsVerification := by
  cases versionForPeriod file.path file.firstRelevantDay file.observedThrough <;>
    simp [assessCase, *]

theorem amendment_applies_within_window (first last : Nat)
    (hstart : amendmentStart ≤ first) (horder : first ≤ last) (hbefore : last < revisionStart) :
    versionForPeriod .refusalWithoutPublication first last = some .amendment2019 := by
  have hnstart : ¬ first < amendmentStart := by omega
  have hnorder : ¬ last < first := by omega
  have hnotRevision : ¬ revisionStart ≤ first := by omega
  simp [versionForPeriod, hnstart, hnorder, hnotRevision, hbefore]

theorem revision_applies_within_window (first last : Nat)
    (hstart : revisionStart ≤ first) (horder : first ≤ last) :
    versionForPeriod .refusalWithoutPublication first last = some .revision2026 := by
  have hbound : amendmentStart ≤ revisionStart := by decide
  have hnstart : ¬ first < amendmentStart := by omega
  have hnorder : ¬ last < first := by omega
  simp [versionForPeriod, hnstart, hnorder, hstart]

theorem review_months_twelve_iff (version : Version) (extension : Extension) :
    reviewMonths version extension = some 12 ↔
      ∃ (authority : ApprovingAuthority),
        extension = .extensionDecided true authority ∧ authority = extensionApprover version := by
  cases extension with
  | noApproval => simp [reviewMonths]
  | unverified => simp [reviewMonths]
  | approvalOnly => simp [reviewMonths]
  | extensionDecided special authority =>
    by_cases h : authority = extensionApprover version <;> cases special <;>
      simp [reviewMonths, h]

theorem review_months_no_approval (version : Version) :
    reviewMonths version .noApproval = some 9 := rfl

theorem approval_alone_retains_baseline (version : Version) :
    reviewMonths version .approvalOnly = some 9 := rfl

theorem invalid_approval_retains_baseline (version : Version) (special : Bool)
    (authority : ApprovingAuthority)
    (h : ¬ (special = true ∧ authority = extensionApprover version)) :
    reviewMonths version (.extensionDecided special authority) = some 9 := by
  simp [reviewMonths, h]

theorem unknown_approval_has_no_review_deadline (calendar : Calendar) (version : Version)
    (authorityReceipt : Option Date) (exclusions : ReviewExclusions) :
    reviewDecisionDeadline calendar version authorityReceipt .unverified exclusions = none := by
  cases authorityReceipt <;> rfl

theorem unknown_exclusions_have_no_review_deadline (calendar : Calendar) (version : Version)
    (authorityReceipt : Option Date) (extension : Extension) :
    reviewDecisionDeadline calendar version authorityReceipt extension .unverified = none := by
  cases authorityReceipt with
  | none => rfl
  | some receipt =>
    cases hmonths : reviewMonths version extension with
    | none => simp [reviewDecisionDeadline, hmonths]
    | some months =>
      cases receipt.monthAnniversary months <;>
        simp [reviewDecisionDeadline, hmonths, ReviewExclusions.adjust]

theorem exclusion_adjustment_requires_matching_base (reason : ReviewExclusionReason)
    (base adjusted nominal : Nat) :
    (ReviewExclusions.verifiedAdjustment reason base adjusted).adjust nominal = some adjusted ↔
      base = nominal ∧ nominal ≤ adjusted := by
  by_cases h : base = nominal ∧ nominal ≤ adjusted <;> simp [ReviewExclusions.adjust, h]

theorem missing_party_trigger_has_no_deadline (calendar : Calendar) (remedy : PartyRemedy) :
    partyDeadline calendar remedy none = none := rfl

theorem zero_party_trigger_has_no_deadline (calendar : Calendar) (remedy : PartyRemedy) :
    partyDeadline calendar remedy (some 0) = none := rfl

theorem missing_authority_receipt_has_no_deadline (calendar : Calendar) (version : Version)
    (extension : Extension) (exclusions : ReviewExclusions) :
    reviewDecisionDeadline calendar version none extension exclusions = none := rfl

private theorem findWorkday_eq_some_iff (kind : Nat → Option Bool) (start fuel last : Nat) :
    findWorkday kind start fuel = some last ↔ start ≤ last ∧ last < start + fuel ∧
      kind last = some true ∧ ∀ day, start ≤ day → day < last → kind day = some false := by
  induction fuel generalizing start with
  | zero =>
    simp [findWorkday]
    omega
  | succ fuel ih =>
    cases hkind : kind start with
    | none =>
      constructor
      · simp [findWorkday, hkind]
      · intro ⟨hstart, _, hlast, before⟩
        by_cases heq : start = last
        · subst last
          simp [hkind] at hlast
        · have hbad := before start (Nat.le_refl _) (by omega)
          simp [hkind] at hbad
    | some status =>
      cases status with
      | false =>
        simp only [findWorkday, hkind, ih]
        constructor
        · intro ⟨hstart, hend, hlast, before⟩
          refine ⟨by omega, by omega, hlast, ?_⟩
          intro day hday hlt
          by_cases heq : day = start
          · simpa [heq] using hkind
          · exact before day (by omega) hlt
        · intro ⟨hstart, hend, hlast, before⟩
          have hne : start ≠ last := by
            intro heq
            subst last
            simp [hkind] at hlast
          exact ⟨by omega, by omega, hlast, fun day hday hlt => before day (by omega) hlt⟩
      | true =>
        simp only [findWorkday, hkind, Option.some.injEq]
        constructor
        · intro heq
          subst last
          exact ⟨Nat.le_refl _, by omega, hkind, fun _ hday hlt => by omega⟩
        · intro ⟨hstart, _, _, before⟩
          by_cases h : start = last
          · exact h
          · have hbad := before start (Nat.le_refl _) (by omega)
            simp [hkind] at hbad

theorem calendar_returns_first_verified_workday (calendar : Calendar) (nominal last : Nat) :
    calendar.adjust nominal = some last ↔
      nominal ≤ last ∧ last ≤ calendar.lastVerified ∧ calendar.isWorkday last = some true ∧
      ∀ day, nominal ≤ day → day < last → calendar.isWorkday day = some false := by
  unfold Calendar.adjust
  split
  · rename_i h
    rw [findWorkday_eq_some_iff]
    have hbound : nominal + (calendar.lastVerified - nominal + 1) =
        calendar.lastVerified + 1 := by omega
    rw [hbound]
    simp [Nat.lt_succ_iff]
  · rename_i h
    constructor
    · simp
    · intro ⟨hstart, hend, _, _⟩
      exact False.elim (h (Nat.le_trans hstart hend))

theorem party_deadline_uses_notice_receipt (calendar : Calendar) (remedy : PartyRemedy)
    (receipt : Nat) (h : receipt ≠ 0) :
    partyDeadline calendar remedy (some receipt) = calendar.adjust (receipt + partyDays remedy) := by
  simp [partyDeadline, h]

theorem review_deadline_uses_authority_receipt (calendar : Calendar) (version : Version)
    (receipt anniversary : Date) (extension : Extension) (months : Nat)
    (hmonths : reviewMonths version extension = some months)
    (hdate : receipt.monthAnniversary months = some anniversary) :
    reviewDecisionDeadline calendar version (some receipt) extension .noneVerified =
      calendar.adjust anniversary.dayNumber := by
  simp [reviewDecisionDeadline, hmonths, hdate, ReviewExclusions.adjust]

theorem invalid_authority_receipt_has_no_deadline (calendar : Calendar) (version : Version)
    (receipt : Date) (extension : Extension) (exclusions : ReviewExclusions)
    (h : receipt.valid = false) :
    reviewDecisionDeadline calendar version (some receipt) extension exclusions = none := by
  cases hmonths : reviewMonths version extension <;>
    simp [reviewDecisionDeadline, hmonths, Date.monthAnniversary, h]

theorem review_and_litigation_day_boundaries (trigger : Nat) :
    timely trigger (trigger + partyDays .requestReview) (trigger + 15) = true ∧
    timely trigger (trigger + partyDays .requestReview) (trigger + 16) = false ∧
    timely trigger (trigger + partyDays .sue) (trigger + 30) = true ∧
    timely trigger (trigger + partyDays .sue) (trigger + 31) = false := by
  simp [timely, partyDays] <;> omega

theorem timely_at_deadline_iff_ordered (trigger last : Nat) :
    timely trigger last last = true ↔ trigger ≤ last := by
  simp [timely]

theorem untimely_after_deadline (trigger last act : Nat) (h : last < act) :
    timely trigger last act = false := by
  have hnot : ¬ act ≤ last := by omega
  simp [timely, hnot]

theorem expiry_effect_iff (receipt last asOf : Nat) (evidence : RemedyEvidence) :
    effectAfterExpiry (some receipt) (some last) asOf evidence = .effectiveAfterExpiry ↔
      0 < receipt ∧ receipt < last ∧ last < asOf ∧
        ∃ covered, evidence = .confirmedNoTimelyRemedyThrough covered ∧
          last ≤ covered ∧ covered ≤ asOf := by
  have hguard : (¬ (receipt = 0 ∨ last ≤ receipt ∨ asOf < receipt)) ↔
      0 < receipt ∧ receipt < last ∧ receipt ≤ asOf := by omega
  cases evidence with
  | recordedFiling filed =>
    simp [effectAfterExpiry]
    split <;> simp_all
    all_goals split <;> simp_all
  | recordsIncomplete =>
    simp [effectAfterExpiry]
    split <;> simp_all
    all_goals split <;> simp_all
  | confirmedNoTimelyRemedyThrough covered =>
    simp only [effectAfterExpiry, RemedyEvidence.confirmedNoTimelyRemedyThrough.injEq,
      exists_eq_left']
    by_cases h : receipt = 0 ∨ last ≤ receipt ∨ asOf < receipt
    · simp [h]
      omega
    · obtain ⟨hpos, horder, _⟩ := hguard.mp h
      by_cases hlast : asOf ≤ last
      · simp [h, hlast, Nat.not_lt_of_ge hlast]
      · simp [h, hlast, hpos, horder, Nat.lt_of_not_ge hlast]

theorem incomplete_records_never_prove_effect (receipt last : Option Nat) (asOf : Nat) :
    effectAfterExpiry receipt last asOf .recordsIncomplete ≠ .effectiveAfterExpiry := by
  cases receipt <;> cases last <;> simp [effectAfterExpiry]
  split <;> simp_all
  all_goals split <;> simp_all

theorem nonpositive_window_has_no_effect (receipt last asOf : Nat) (evidence : RemedyEvidence)
    (h : last ≤ receipt) :
    effectAfterExpiry (some receipt) (some last) asOf evidence = .needsVerification := by
  simp [effectAfterExpiry, h]

theorem zero_trigger_has_no_effect (last asOf : Nat) (evidence : RemedyEvidence) :
    effectAfterExpiry (some 0) (some last) asOf evidence = .needsVerification := by
  simp [effectAfterExpiry]

theorem active_revision_may_suspend_iff (required : Bool) :
    suspensionUnderArticle41 .revision2026 (.active required) = .maySuspend ↔
      required = true := by
  cases required <;> decide

theorem revision_resumes_promptly_iff (ceased : Bool) :
    suspensionUnderArticle41 .revision2026 (.suspended ceased) = .resumePromptly ↔
      ceased = true := by
  cases ceased <;> decide

theorem missing_trigger_or_deadline_cannot_prove_effect (receipt last : Option Nat)
    (asOf : Nat) (evidence : RemedyEvidence) (h : receipt = none ∨ last = none) :
    effectAfterExpiry receipt last asOf evidence = .needsVerification := by
  cases h with
  | inl h => simp [h, effectAfterExpiry]
  | inr h => cases receipt <;> simp [h, effectAfterExpiry]

private def datesKnownWorking : Calendar :=
  ⟨(⟨2029, 1, 1⟩ : Date).dayNumber, fun _ => some true⟩

example : reviewDecisionDeadline datesKnownWorking .amendment2019
    (some ⟨2024, 5, 31⟩) .noApproval .noneVerified =
      some (⟨2025, 2, 28⟩ : Date).dayNumber := by decide

example : reviewDecisionDeadline datesKnownWorking .revision2026
    (some ⟨2027, 1, 31⟩) (.extensionDecided true .headOfStateCouncilTrademarkAdministrationDepartment)
    .noneVerified = some (⟨2028, 1, 31⟩ : Date).dayNumber := by decide

example : reviewDecisionDeadline datesKnownWorking .revision2026
    (some ⟨2027, 1, 31⟩) (.extensionDecided true .stateCouncilAdministrationForIndustryAndCommerce)
    .noneVerified = some (⟨2027, 10, 31⟩ : Date).dayNumber := by decide

example :
    let receipt : Date := ⟨2024, 5, 31⟩
    let day := (⟨2025, 2, 28⟩ : Date).dayNumber
    let deadline := reviewDecisionDeadline datesKnownWorking .amendment2019
      (some receipt) .noApproval .noneVerified
    deadline.map (fun last => timely receipt.dayNumber last day) = some true ∧
    deadline.map (fun last => timely receipt.dayNumber last (day + 1)) = some false := by decide

example :
    let receipt : Date := ⟨2027, 1, 31⟩
    let day := (⟨2028, 1, 31⟩ : Date).dayNumber
    let deadline := reviewDecisionDeadline datesKnownWorking .revision2026
      (some receipt) (.extensionDecided true .headOfStateCouncilTrademarkAdministrationDepartment)
      .noneVerified
    deadline.map (fun last => timely receipt.dayNumber last day) = some true ∧
    deadline.map (fun last => timely receipt.dayNumber last (day + 1)) = some false := by decide

example :
    let trigger := (⟨2025, 1, 1⟩ : Date).dayNumber
    let review := partyDeadline datesKnownWorking .requestReview (some trigger)
    let suit := partyDeadline datesKnownWorking .sue (some trigger)
    review.map (fun last => timely trigger last (trigger + 15)) = some true ∧
    review.map (fun last => timely trigger last (trigger + 16)) = some false ∧
    suit.map (fun last => timely trigger last (trigger + 30)) = some true ∧
    suit.map (fun last => timely trigger last (trigger + 31)) = some false := by decide

example : ((⟨2024, 2, 29⟩ : Date).monthAnniversary 12).map Date.dayNumber =
    some (⟨2025, 2, 28⟩ : Date).dayNumber := by decide

example : partyDeadline ⟨130, fun day => some (day ≥ 117)⟩ .requestReview (some 100) =
    some 117 := by decide

example : partyDeadline ⟨130, fun day => if day = 115 then none else some true⟩
    .requestReview (some 100) = none := by decide

example : partyDeadline ⟨115, fun _ => some false⟩ .requestReview (some 100) = none := by decide

example : effectAfterExpiry (some 100) (some 115) 115 (.confirmedNoTimelyRemedyThrough 115) =
    .windowStillOpen := by decide

example : effectAfterExpiry (some 100) (some 115) 116 (.confirmedNoTimelyRemedyThrough 115) =
    .effectiveAfterExpiry := by decide

example : effectAfterExpiry (some 100) (some 130) 131 (.confirmedNoTimelyRemedyThrough 129) =
    .needsVerification := by decide

example : effectAfterExpiry (some 100) (some 130) 131 (.recordedFiling 131) =
    .needsVerification := by decide

example :
    let notice := (⟨2026, 12, 31⟩ : Date).dayNumber
    let file : RefusalCase := ⟨.refusalWithoutPublication, notice, notice,
      some notice, none, none, .noApproval, .noneVerified, .recordsIncomplete,
      .recordsIncomplete⟩
    (match assessCase file (some datesKnownWorking) with
    | .needsVerification => true
    | _ => false) = true := by decide

-- A verified filing cannot postdate receipt of that same application.
example :
    let notice := (⟨2025, 1, 1⟩ : Date).dayNumber
    let file : RefusalCase := ⟨.refusalWithoutPublication, notice, notice + 20,
      some notice, some ⟨2025, 1, 10⟩, none, .noApproval, .noneVerified,
      .recordedFiling (notice + 10), .recordsIncomplete⟩
    (match assessCase file (some datesKnownWorking) with
    | .needsVerification => true
    | _ => false) = true := by decide

example :
    let notice := (⟨2025, 1, 1⟩ : Date).dayNumber
    let file : RefusalCase := ⟨.refusalWithoutPublication, notice, notice + 80,
      some notice, some ⟨2025, 1, 10⟩, some (notice + 40), .noApproval, .noneVerified,
      .confirmedNoTimelyRemedyThrough (notice + 15),
      .confirmedNoTimelyRemedyThrough (notice + 70)⟩
    (match assessCase file (some datesKnownWorking) with
    | .needsVerification => true
    | _ => false) = true := by decide

end CnLaw.Semantics.TrademarkRefusal
