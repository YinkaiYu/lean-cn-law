import Std

/-!
# 发明专利授权延迟的期限补偿 / Patent term adjustment for invention grant delay

Patent Law Article 42(2), Implementing Regulations Articles 77–79 and 84, and
CNIPA Announcement No. 559 Article 13. The model accepts certified civil dates
on the proleptic Gregorian ordinal scale (0001-01-01 = 1). In particular,
anniversaries and the filing deadline are calendar determinations supplied
with the case. Subtraction is used only for the interval between civil dates.
-/

namespace CnLaw.Semantics.PatentGrantDelay

/-- 2021-06-01 inclusive grant-announcement cutoff under Announcement No. 559. -/
def grantCutoff : Nat := 737942

/-- 2024-01-20 inclusive commencement of examination under the amended rules. -/
def reviewCutoff : Nat := 738905

inductive FilingAnchor where
  | domesticFiling (day : Nat)
  | nationalPhaseEntry (day : Nat)
  | divisionalSubmission (day : Nat)
  deriving Repr

def FilingAnchor.day : FilingAnchor → Nat
  | .domesticFiling day | .nationalPhaseEntry day | .divisionalSubmission day => day

structure CertifiedDates where
  filingAnchor : FilingAnchor
  /-- Confirmed date by which the substantive request was submitted and its
  examination fee paid in full when due, accounting for an applicable waiver.
  See Guidelines Part V Chapter 9 §2.2. -/
  substantiveRequest : Nat
  applicationPublication : Nat
  filingPlusFourYears : Nat
  substantiveRequestPlusThreeYears : Nat
  announcement : Nat
  request : Nat
  requestDeadline : Nat
  reviewDay : Nat
  deriving Repr

/-- If the application has yet to be published at the effective substantive
request date, the three years run from publication. -/
def substantiveAnchor (dates : CertifiedDates) : Nat :=
  max dates.substantiveRequest dates.applicationPublication

theorem substantiveAnchor_eq_publication_of_le (dates : CertifiedDates)
    (h : dates.substantiveRequest ≤ dates.applicationPublication) :
    substantiveAnchor dates = dates.applicationPublication :=
  Nat.max_eq_right h

theorem substantiveAnchor_eq_request_of_le (dates : CertifiedDates)
    (h : dates.applicationPublication ≤ dates.substantiveRequest) :
    substantiveAnchor dates = dates.substantiveRequest :=
  Nat.max_eq_left h

/-- A domestic filing precedes its request and publication. For a national
phase or divisional case, a relevant date may precede the four-year anchor. -/
private def domesticChronology (dates : CertifiedDates) : Bool :=
  match dates.filingAnchor with
  | .domesticFiling filing =>
    filing ≤ dates.substantiveRequest && filing ≤ dates.applicationPublication
  | _ => true

/-- Consistency checks on the supplied dates. Calendar certification is external. -/
def datesConsistent (dates : CertifiedDates) : Bool :=
  0 < dates.filingAnchor.day &&
  0 < dates.substantiveRequest &&
  0 < dates.applicationPublication &&
  domesticChronology dates &&
  dates.filingAnchor.day < dates.filingPlusFourYears &&
  substantiveAnchor dates < dates.substantiveRequestPlusThreeYears &&
  dates.filingAnchor.day ≤ dates.announcement &&
  substantiveAnchor dates ≤ dates.announcement &&
  dates.announcement < dates.requestDeadline &&
  dates.request ≤ dates.reviewDay

def intervalStart (dates : CertifiedDates) : Nat :=
  max dates.filingPlusFourYears dates.substantiveRequestPlusThreeYears

def grossDays (dates : CertifiedDates) : Nat :=
  dates.announcement - intervalStart dates

theorem intervalStart_eq_filing_of_le (dates : CertifiedDates)
    (h : dates.substantiveRequestPlusThreeYears ≤ dates.filingPlusFourYears) :
    intervalStart dates = dates.filingPlusFourYears :=
  Nat.max_eq_left h

theorem intervalStart_eq_substantive_of_le (dates : CertifiedDates)
    (h : dates.filingPlusFourYears ≤ dates.substantiveRequestPlusThreeYears) :
    intervalStart dates = dates.substantiveRequestPlusThreeYears :=
  Nat.max_eq_right h

theorem grossDays_pos_iff (dates : CertifiedDates) :
    0 < grossDays dates ↔
      dates.filingPlusFourYears < dates.announcement ∧
      dates.substantiveRequestPlusThreeYears < dates.announcement := by
  simp [grossDays, intervalStart, Nat.sub_pos_iff_lt, Nat.max_lt]

/-- Certified day counts within the Article 78 interval. Each category is already
deduplicated internally. `overlap` records days assigned to both categories. -/
structure Deductions where
  reasonable : Nat
  applicantCaused : Nat
  overlap : Nat
  deriving Repr

inductive DelayResult where
  | missingEvidence
  | conflictingDeductions
  | excessiveDeductions
  | days (n : Nat)
  deriving DecidableEq, Repr

def assessDeductions (gross : Nat) (evidence : Option Deductions) : DelayResult :=
  match evidence with
  | none => .missingEvidence
  | some d =>
    if d.overlap ≠ 0 then .conflictingDeductions
    else if gross < d.reasonable + d.applicantCaused then .excessiveDeductions
    else .days (gross - (d.reasonable + d.applicantCaused))

theorem assessDeductions_missing_iff (gross : Nat) (evidence : Option Deductions) :
    assessDeductions gross evidence = .missingEvidence ↔ evidence = none := by
  cases evidence with
  | none => simp [assessDeductions]
  | some d =>
    by_cases overlap : d.overlap = 0 <;>
      by_cases bound : gross < d.reasonable + d.applicantCaused <;>
      simp [assessDeductions, overlap, bound]

theorem assessDeductions_conflict_iff (gross : Nat) (d : Deductions) :
    assessDeductions gross (some d) = .conflictingDeductions ↔ d.overlap ≠ 0 := by
  by_cases h : d.overlap = 0 <;> simp [assessDeductions, h]
  split <;> simp_all

theorem assessDeductions_excess_iff (gross : Nat) (d : Deductions) :
    assessDeductions gross (some d) = .excessiveDeductions ↔
      d.overlap = 0 ∧ gross < d.reasonable + d.applicantCaused := by
  by_cases h : d.overlap = 0 <;> simp [assessDeductions, h]

theorem assessDeductions_days_iff (gross days : Nat) (d : Deductions) :
    assessDeductions gross (some d) = .days days ↔
      d.overlap = 0 ∧ days + (d.reasonable + d.applicantCaused) = gross := by
  by_cases h : d.overlap = 0 <;> simp [assessDeductions, h]
  split <;> rename_i bound <;> simp_all <;> omega

theorem assessDeductions_zero_iff (gross : Nat) (d : Deductions) :
    assessDeductions gross (some d) = .days 0 ↔
      d.overlap = 0 ∧ d.reasonable + d.applicantCaused = gross := by
  simp [assessDeductions_days_iff]

/-- 2024-07-26 inclusive cutoff for the ordinary request-fee window, under
CNIPA's 2024-08-06 fee-payment notice. -/
def feeScheduleCutoff : Nat := 739093

inductive FeePayment where
  /-- The full request fee has not been paid. -/
  | unpaid
  /-- The request fee was paid in full on this certified day. -/
  | paidOn (day : Nat)
  deriving Repr

inductive FeeResult where
  | missingEvidence
  | inconsistentDates
  | unpaid
  | late
  | timely
  deriving DecidableEq, Repr

def assessFee (dates : CertifiedDates) (designatedFeeDeadline : Option Nat)
    (payment : Option FeePayment) : FeeResult :=
  match payment with
  | none => .missingEvidence
  | some .unpaid => .unpaid
  | some (.paidOn day) =>
    if day < dates.request || dates.reviewDay < day then .inconsistentDates
    else if dates.request < feeScheduleCutoff then
      match designatedFeeDeadline with
      | none => .missingEvidence
      | some deadline =>
        if day < feeScheduleCutoff || deadline < feeScheduleCutoff then
          .inconsistentDates
        else if deadline < day then .late else .timely
    else if dates.requestDeadline < day then .late else .timely

theorem assessFee_ordinary_paid_iff (dates : CertifiedDates) (designatedFeeDeadline : Option Nat)
    (day : Nat) (h : feeScheduleCutoff ≤ dates.request) :
    assessFee dates designatedFeeDeadline (some (.paidOn day)) = .timely ↔
      dates.request ≤ day ∧ day ≤ dates.reviewDay ∧ day ≤ dates.requestDeadline := by
  simp only [assessFee, Nat.not_lt_of_ge h, ↓reduceIte]
  split <;> rename_i chronology
  · simp at chronology ⊢
    omega
  · split <;> rename_i deadline <;> simp_all <;> omega

theorem assessFee_designated_paid_iff (dates : CertifiedDates) (designatedFeeDeadline : Option Nat)
    (day deadline : Nat) (h : dates.request < feeScheduleCutoff)
    (designated : designatedFeeDeadline = some deadline) :
    assessFee dates designatedFeeDeadline (some (.paidOn day)) = .timely ↔
      feeScheduleCutoff ≤ day ∧ day ≤ dates.reviewDay ∧ day ≤ deadline := by
  simp only [assessFee, h, ↓reduceIte, designated]
  split <;> rename_i chronology
  · simp at chronology ⊢
    omega
  · split <;> rename_i publication
    · simp at publication ⊢
      omega
    · split <;> rename_i payment <;> simp_all <;> omega

structure Case where
  dates : CertifiedDates
  /-- Certified finding on whether an invention patent is involved and the
  requester is its patentee. A negative finding puts the case outside the rule. -/
  inventionAndPatentee : Option Bool
  /-- True only for an Article 47(4) grant caught by Article 78(4). -/
  sameDayDualFilingException : Option Bool
  /-- Certified designated cutoff for a pre-schedule request, including any
  applicable calendar adjustment. Ignored for ordinary requests. -/
  designatedFeeDeadline : Option Nat
  feePayment : Option FeePayment
  deductions : Option Deductions
  deriving Repr

inductive Outcome where
  | inconsistentDates
  | missingEvidence
  | outsideScope
  | prematureReview
  | excludedDualFiling
  | requestOutsideWindow
  | noGrantDelay
  | feeIssue (status : FeeResult)
  | deductionIssue (status : DelayResult)
  | noCompensableDays
  | compensableDays (days : Nat)
  deriving DecidableEq, Repr

/-- Check the request and quote its qualifying days under the supplied evidence.
The returned amount does not serve as the examination decision under Article 84. -/
def evaluate (record : Case) : Outcome :=
  let dates := record.dates
  if !datesConsistent dates then .inconsistentDates
  else if dates.announcement < grantCutoff then .outsideScope
  else if dates.reviewDay < reviewCutoff then .prematureReview
  else
    match record.inventionAndPatentee, record.sameDayDualFilingException with
    | some false, _ => .outsideScope
    | _, some true => .excludedDualFiling
    | some true, some false =>
      if dates.request < dates.announcement || dates.requestDeadline < dates.request then
        .requestOutsideWindow
      else if dates.announcement ≤ intervalStart dates then .noGrantDelay
      else
        match assessFee dates record.designatedFeeDeadline record.feePayment with
        | .timely =>
          match assessDeductions (grossDays dates) record.deductions with
          | .days 0 => .noCompensableDays
          | .days (n + 1) => .compensableDays (n + 1)
          | issue => .deductionIssue issue
        | issue => .feeIssue issue
    | _, _ => .missingEvidence

theorem evaluate_invalid_dates (record : Case) (h : datesConsistent record.dates = false) :
    evaluate record = .inconsistentDates := by
  simp [evaluate, h]

theorem evaluate_pre_cutoff (record : Case) (h : datesConsistent record.dates = true)
    (early : record.dates.announcement < grantCutoff) :
    evaluate record = .outsideScope := by
  simp [evaluate, h, early]

theorem evaluate_before_rules_commence (record : Case) (h : datesConsistent record.dates = true)
    (grant : grantCutoff ≤ record.dates.announcement)
    (early : record.dates.reviewDay < reviewCutoff) :
    evaluate record = .prematureReview := by
  simp [evaluate, h, Nat.not_lt_of_ge grant, early]

private theorem evaluate_on_review_conditions (record : Case)
    (h : datesConsistent record.dates = true)
    (grant : grantCutoff ≤ record.dates.announcement)
    (review : reviewCutoff ≤ record.dates.reviewDay)
    (party : record.inventionAndPatentee = some true)
    (dual : record.sameDayDualFilingException = some false) :
    evaluate record =
      if record.dates.request < record.dates.announcement ||
          record.dates.requestDeadline < record.dates.request then .requestOutsideWindow
      else if record.dates.announcement ≤ intervalStart record.dates then .noGrantDelay
      else
        match assessFee record.dates record.designatedFeeDeadline record.feePayment with
        | .timely =>
          match assessDeductions (grossDays record.dates) record.deductions with
          | .days 0 => .noCompensableDays
          | .days (n + 1) => .compensableDays (n + 1)
          | issue => .deductionIssue issue
        | issue => .feeIssue issue := by
  simp [evaluate, h, Nat.not_lt_of_ge grant, Nat.not_lt_of_ge review, party, dual]

theorem evaluate_excluded_dual_filing (record : Case) (h : datesConsistent record.dates = true)
    (grant : grantCutoff ≤ record.dates.announcement)
    (review : reviewCutoff ≤ record.dates.reviewDay)
    (party : record.inventionAndPatentee = some true)
    (dual : record.sameDayDualFilingException = some true) :
    evaluate record = .excludedDualFiling := by
  simp [evaluate, h, Nat.not_lt_of_ge grant, Nat.not_lt_of_ge review, party, dual]

theorem evaluate_late_request (record : Case) (h : datesConsistent record.dates = true)
    (grant : grantCutoff ≤ record.dates.announcement)
    (review : reviewCutoff ≤ record.dates.reviewDay)
    (party : record.inventionAndPatentee = some true)
    (dual : record.sameDayDualFilingException = some false)
    (late : record.dates.requestDeadline < record.dates.request) :
    evaluate record = .requestOutsideWindow := by
  simp [evaluate_on_review_conditions record h grant review party dual, late]

theorem evaluate_compensable_iff (record : Case) (days : Nat)
    (h : datesConsistent record.dates = true)
    (grant : grantCutoff ≤ record.dates.announcement)
    (review : reviewCutoff ≤ record.dates.reviewDay)
    (party : record.inventionAndPatentee = some true)
    (dual : record.sameDayDualFilingException = some false) :
    evaluate record = .compensableDays days ↔
      record.dates.announcement ≤ record.dates.request ∧
      record.dates.request ≤ record.dates.requestDeadline ∧
      intervalStart record.dates < record.dates.announcement ∧
      assessFee record.dates record.designatedFeeDeadline record.feePayment = .timely ∧
      0 < days ∧
      assessDeductions (grossDays record.dates) record.deductions = .days days := by
  rw [evaluate_on_review_conditions record h grant review party dual]
  split <;> rename_i window
  · simp at window ⊢
    omega
  · simp at window
    split <;> rename_i threshold
    · simp
      omega
    · have thresholdPassed : intervalStart record.dates < record.dates.announcement := by omega
      simp only [window, thresholdPassed, true_and]
      cases assessFee record.dates record.designatedFeeDeadline record.feePayment <;> simp
      cases assessDeductions (grossDays record.dates) record.deductions <;> simp
      rename_i n
      cases n with
      | zero => cases days <;> simp
      | succ n => cases days <;> simp

/-- Article 13 supplies this commencement for an already expired patent
when the reviewed claim qualifies. The input date is the certified original expiry. -/
def preRulesExpiryStart (originalExpiry : Nat) (result : Outcome) : Option Nat :=
  match result with
  | .compensableDays (_ + 1) =>
    if originalExpiry < reviewCutoff then some originalExpiry else none
  | _ => none

theorem preRulesExpiryStart_iff (originalExpiry start : Nat) (result : Outcome) :
    preRulesExpiryStart originalExpiry result = some start ↔
      originalExpiry < reviewCutoff ∧ start = originalExpiry ∧
      ∃ days, result = .compensableDays (days + 1) := by
  cases result <;> simp [preRulesExpiryStart]
  rename_i days
  cases days with
  | zero => simp
  | succ days =>
    by_cases h : originalExpiry < reviewCutoff <;>
      simp [h, eq_comm]

private def sampleDates : CertifiedDates where
  filingAnchor := .domesticFiling 737545
  substantiveRequest := 737910
  applicationPublication := 737910
  filingPlusFourYears := 739006
  substantiveRequestPlusThreeYears := 739006
  announcement := 739106
  request := 739198
  requestDeadline := 739198
  reviewDay := 739199

example : intervalStart
    { sampleDates with
      substantiveRequest := 737909
      applicationPublication := 737909
      substantiveRequestPlusThreeYears := 739005 } =
    sampleDates.filingPlusFourYears := by decide

example : intervalStart
    { sampleDates with applicationPublication := 737911, substantiveRequestPlusThreeYears := 739007 } =
    739007 := by decide

example : intervalStart sampleDates = sampleDates.filingPlusFourYears ∧
    grossDays sampleDates = 100 := by decide

example : assessDeductions (grossDays sampleDates) (some ⟨20, 15, 0⟩) = .days 65 := by decide

example : assessDeductions 100 (some ⟨85, 15, 0⟩) = .days 0 := by decide

example : assessDeductions 100 (some ⟨20, 15, 1⟩) = .conflictingDeductions := by decide

example : assessDeductions 100 (some ⟨86, 15, 0⟩) = .excessiveDeductions := by decide

private def sampleCase : Case where
  dates := sampleDates
  inventionAndPatentee := some true
  sameDayDualFilingException := some false
  designatedFeeDeadline := none
  feePayment := some (.paidOn sampleDates.requestDeadline)
  deductions := some ⟨20, 15, 0⟩

example : evaluate sampleCase = .compensableDays 65 := by decide

example : evaluate { sampleCase with deductions := some ⟨85, 15, 0⟩ } =
    .noCompensableDays := by decide

example : evaluate { sampleCase with sameDayDualFilingException := some true } =
    .excludedDualFiling := by decide

example : evaluate { sampleCase with
    dates := { sampleDates with request := sampleDates.requestDeadline + 1 } } =
    .requestOutsideWindow := by decide

private def transitionDates : CertifiedDates where
  filingAnchor := .domesticFiling 735630 -- 2015-02-01
  substantiveRequest := 735995 -- 2016-02-01
  applicationPublication := 735995
  filingPlusFourYears := 737091 -- 2019-02-01
  substantiveRequestPlusThreeYears := 737091
  announcement := 737942 -- 2021-06-01
  request := 738034 -- 2021-09-01
  requestDeadline := 738034
  reviewDay := 739200

-- Illustrative input only. Payment predates 26 October, so inclusion of that day is immaterial.
example : assessFee transitionDates (some 739185) (some (.paidOn 739140)) =
    .timely := by decide

example : assessFee transitionDates none (some (.paidOn 739140)) =
    .missingEvidence := by decide

end CnLaw.Semantics.PatentGrantDelay
