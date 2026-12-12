import Std

/-! Patent Law art. 42(3), Implementing Regulations arts. 5 and 80–84,
Announcement 559 art. 13, and Examination Guidelines Part V ch. 9 §3.

Dates are certified civil-day ordinals (1 January 1 = 1). The caller supplies
calendar-derived dates, including anniversaries and the deadline after any
applicable holiday adjustment. The model checks order and computes exact
day differences. -/

namespace CnLaw.Semantics.PatentMarketingTerm

def lawCommencement : Nat := 737942 -- 2021-06-01
def examinationCommencement : Nat := 738905 -- 2024-01-20
def requestFeeStandardPublication : Nat := 739093 -- 2024-07-26

inductive Approval where
  | ordinary (day : Nat)
  | conditional (initial formal : Nat)
  deriving DecidableEq

def Approval.termDate : Approval → Nat
  | .ordinary day => day
  | .conditional initial _ => initial

def Approval.requestTrigger : Approval → Nat
  | .ordinary day => day
  | .conditional _ formal => formal

structure Dates where
  filing : Nat
  announcement : Nat
  approval : Approval
  request : Nat
  threeMonthAnniversary : Nat
  requestDue : Nat
  review : Nat
  /-- Certified five-year deduction measured from filing for these calculations.
  Art. 82 and Guidelines §3.6 do not themselves prescribe this leap-year anchor. -/
  filingPlusFiveYears : Nat
  /-- First day outside the patent's term before marketing compensation,
  including any already determined grant-delay compensation. -/
  termEnd : Nat
  termEndPlusFiveYears : Nat
  approvalPlusFourteenYears : Nat

def Dates.consistent (d : Dates) : Prop :=
  0 < d.filing ∧ d.filing ≤ d.announcement ∧
  d.approval.termDate ≤ d.approval.requestTrigger ∧
  d.approval.requestTrigger < d.threeMonthAnniversary ∧
  d.threeMonthAnniversary ≤ d.requestDue ∧ d.request ≤ d.review ∧
  d.filing < d.filingPlusFiveYears ∧ d.announcement < d.termEnd ∧
  d.termEnd < d.termEndPlusFiveYears ∧ d.approval.termDate < d.approvalPlusFourteenYears

instance (d : Dates) : Decidable d.consistent := by
  unfold Dates.consistent
  infer_instance

def Dates.timely (d : Dates) : Prop :=
  lawCommencement ≤ d.request ∧
  d.approval.requestTrigger ≤ d.request ∧ d.request ≤ d.requestDue

instance (d : Dates) : Decidable d.timely := by
  unfold Dates.timely
  infer_instance

def Dates.legacyExpiry (d : Dates) : Bool :=
  d.termEnd < examinationCommencement

structure Selection where
  patent : Nat
  drug : Nat
  deriving DecidableEq

/-- Only legally operative selections belong in the supplied history.
The same pair does not consume a second selection. -/
def Selection.compatible (chosen entry : Selection) : Prop :=
  (chosen.patent = entry.patent → chosen.drug = entry.drug) ∧
  (chosen.drug = entry.drug → chosen.patent = entry.patent)

instance (chosen entry : Selection) : Decidable (chosen.compatible entry) := by
  unfold Selection.compatible
  infer_instance

def selectionAllowed (chosen : Selection) (history : List Selection) : Bool :=
  history.all (fun entry => decide (chosen.compatible entry))

structure Entitlement where
  qualifiedNewDrugAndPatent : Bool
  patentHolderRequest : Bool
  sameMarketingLicenceHolder : Bool
  writtenConsent : Bool
  properRepresentative : Bool
  activeAtRequest : Bool
  priorMarketingCompensation : Bool
  chosen : Selection
  history : List Selection

def Entitlement.satisfied (e : Entitlement) (d : Dates) : Prop :=
  e.qualifiedNewDrugAndPatent = true ∧ e.patentHolderRequest = true ∧
  (e.sameMarketingLicenceHolder = true ∨ e.writtenConsent = true) ∧
  e.properRepresentative = true ∧ e.activeAtRequest = true ∧
  e.priorMarketingCompensation = false ∧
  d.announcement < d.approval.termDate ∧ d.request < d.termEnd ∧
  selectionAllowed e.chosen e.history = true

instance (e : Entitlement) (d : Dates) : Decidable (e.satisfied d) := by
  unfold Entitlement.satisfied
  infer_instance

structure Fees where
  /-- Certified designated payment deadline for a request submitted before
  publication of the fee standard. -/
  deferredDue : Nat
  /-- Certified effective date of full payment, when established. -/
  paidInFull : Option Nat

def Fees.paymentDue (f : Fees) (d : Dates) : Nat :=
  if d.request < requestFeeStandardPublication then f.deferredDue else d.requestDue

def Fees.paymentValid (f : Fees) (d : Dates) : Bool :=
  match f.paidInFull with
  | none => false
  | some day =>
      decide (requestFeeStandardPublication ≤ day ∧ d.request ≤ day ∧
        day ≤ f.paymentDue d ∧ day ≤ d.review)

inductive GrantDelayStatus where
  | settled
  | decisionPending
  | requestWindowOpen (expresslyWaived : Bool)
  deriving DecidableEq

def GrantDelayStatus.mustWait : GrantDelayStatus → Bool
  | .settled => false
  | .decisionPending => true
  | .requestWindowOpen expresslyWaived => !expresslyWaived

def candidate (d : Dates) : Nat := d.approval.termDate - d.filingPlusFiveYears

theorem candidate_as_statutory_difference (d : Dates) (consistent : d.consistent) :
    candidate d = (d.approval.termDate - d.filing) - (d.filingPlusFiveYears - d.filing) := by
  have afterFiling := consistent.2.2.2.2.2.2.1
  unfold candidate
  omega

def fiveYearLimit (d : Dates) : Nat := d.termEndPlusFiveYears - d.termEnd

def fourteenYearHeadroom (d : Dates) : Nat := d.approvalPlusFourteenYears - d.termEnd

def compensationDays (d : Dates) : Nat :=
  min (candidate d) (min (fiveYearLimit d) (fourteenYearHeadroom d))

structure Grant where
  days : Nat
  startsOn : Nat
  endsOn : Nat
  legacyExpiry : Bool
  deriving DecidableEq

inductive Result where
  | missingDates
  | inconsistentDates
  | untimely
  | grantTimingNeedsReview
  | conditionsNotMet
  | awaitingExaminationCommencement
  | feeUnconfirmed
  | awaitingGrantDelay
  | noPositiveTerm
  | eligible (grant : Grant)
  deriving DecidableEq

/-- A positive result is a rule check for the administrative decision under
art. 84. Registration and announcement follow a favorable actual decision. -/
def evaluate (dates : Option Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) : Result :=
  match dates with
  | none => .missingDates
  | some d =>
    if ¬d.consistent then .inconsistentDates
    else if ¬d.timely then .untimely
    else if ¬e.satisfied d then
      -- §3.2 assigns two clocks without expressly resolving the §3.1 grant test
      -- between those approvals. Escalate that interval for individual review.
      if d.approval.termDate ≤ d.announcement ∧ d.announcement < d.approval.requestTrigger
      then .grantTimingNeedsReview else .conditionsNotMet
    else if d.review < examinationCommencement then .awaitingExaminationCommencement
    else if !f.paymentValid d then .feeUnconfirmed
    else if delay.mustWait then .awaitingGrantDelay
    else if compensationDays d = 0 then .noPositiveTerm
    else .eligible ⟨compensationDays d, d.termEnd, d.termEnd + compensationDays d, d.legacyExpiry⟩

theorem conditional_dates (initial formal : Nat) :
    (Approval.conditional initial formal).termDate = initial ∧
    (Approval.conditional initial formal).requestTrigger = formal := by
  exact ⟨rfl, rfl⟩

theorem timely_iff (d : Dates) :
    d.timely ↔ lawCommencement ≤ d.request ∧ d.approval.requestTrigger ≤ d.request ∧
      d.request ≤ d.requestDue := Iff.rfl

theorem same_drug_conflict (chosen entry : Selection) (history : List Selection)
    (mem : entry ∈ history) (drug : chosen.drug = entry.drug)
    (patent : chosen.patent ≠ entry.patent) :
    selectionAllowed chosen history = false := by
  cases h : selectionAllowed chosen history with
  | false => rfl
  | true =>
    have compatible := (List.all_eq_true.mp h) entry mem
    exact (patent ((of_decide_eq_true compatible).2 drug)).elim

theorem same_patent_conflict (chosen entry : Selection) (history : List Selection)
    (mem : entry ∈ history) (patent : chosen.patent = entry.patent)
    (drug : chosen.drug ≠ entry.drug) :
    selectionAllowed chosen history = false := by
  cases h : selectionAllowed chosen history with
  | false => rfl
  | true =>
    have compatible := (List.all_eq_true.mp h) entry mem
    exact (drug ((of_decide_eq_true compatible).1 patent)).elim

theorem compensation_bounded (d : Dates) :
    compensationDays d ≤ candidate d ∧ compensationDays d ≤ fiveYearLimit d ∧
      compensationDays d ≤ fourteenYearHeadroom d := by
  unfold compensationDays
  omega

theorem compensation_maximal (d : Dates) (days : Nat)
    (candidateBound : days ≤ candidate d) (fiveBound : days ≤ fiveYearLimit d)
    (fourteenBound : days ≤ fourteenYearHeadroom d) : days ≤ compensationDays d := by
  unfold compensationDays
  omega

theorem no_positive_iff (d : Dates) :
    compensationDays d = 0 ↔
      d.approval.termDate ≤ d.filingPlusFiveYears ∨
      d.termEndPlusFiveYears ≤ d.termEnd ∨
      d.approvalPlusFourteenYears ≤ d.termEnd := by
  unfold compensationDays candidate fiveYearLimit fourteenYearHeadroom
  omega

theorem positive_end_bounded (d : Dates) (positive : 0 < compensationDays d) :
    d.termEnd + compensationDays d ≤ d.termEndPlusFiveYears ∧
      d.termEnd + compensationDays d ≤ d.approvalPlusFourteenYears := by
  have ⟨_, five, fourteen⟩ := compensation_bounded d
  unfold fiveYearLimit at five
  unfold fourteenYearHeadroom at fourteen
  omega

theorem missing_dates (e : Entitlement) (f : Fees) (delay : GrantDelayStatus) :
    evaluate none e f delay = .missingDates := rfl

theorem eligible_iff (d : Dates) (e : Entitlement) (f : Fees) (delay : GrantDelayStatus)
    (g : Grant) :
    evaluate (some d) e f delay = .eligible g ↔
      d.consistent ∧ d.timely ∧ e.satisfied d ∧ examinationCommencement ≤ d.review ∧
      f.paymentValid d = true ∧ delay.mustWait = false ∧ 0 < compensationDays d ∧
      g = ⟨compensationDays d, d.termEnd, d.termEnd + compensationDays d, d.legacyExpiry⟩ := by
  simp only [evaluate, Bool.not_eq_true']
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all
  case isFalse => split <;> simp_all
  split <;> simp_all [← Nat.not_lt]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all [Nat.pos_iff_ne_zero]
  exact eq_comm

theorem grant_between_approvals (d : Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) (consistent : d.consistent) (timely : d.timely)
    (fromInitial : d.approval.termDate ≤ d.announcement)
    (beforeFormal : d.announcement < d.approval.requestTrigger) :
    evaluate (some d) e f delay = .grantTimingNeedsReview := by
  have unresolved : ¬e.satisfied d := by
    intro eligible
    exact (Nat.not_lt.mpr fromInitial) eligible.2.2.2.2.2.2.1
  simp [evaluate, consistent, timely, unresolved, fromInitial, beforeFormal]

theorem prior_compensation_blocks (d : Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) (g : Grant) (prior : e.priorMarketingCompensation = true) :
    evaluate (some d) e f delay ≠ .eligible g := by
  intro granted
  have h := (eligible_iff _ _ _ _ _).mp granted
  simp [Entitlement.satisfied, prior] at h

theorem late_request_blocks (d : Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) (g : Grant) (late : d.requestDue < d.request) :
    evaluate (some d) e f delay ≠ .eligible g := by
  intro granted
  exact (Nat.not_le.mpr late) ((eligible_iff _ _ _ _ _).mp granted).2.1.2.2

theorem expired_at_request_blocks (d : Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) (g : Grant) (expired : d.termEnd ≤ d.request) :
    evaluate (some d) e f delay ≠ .eligible g := by
  intro granted
  have h := ((eligible_iff _ _ _ _ _).mp granted).2.2.1
  exact (Nat.not_lt.mpr expired) h.2.2.2.2.2.2.2.1

theorem absent_payment_blocks (d : Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) (g : Grant) (unpaid : f.paidInFull = none) :
    evaluate (some d) e f delay ≠ .eligible g := by
  intro granted
  have h := ((eligible_iff _ _ _ _ _).mp granted).2.2.2.2.1
  simp [Fees.paymentValid, unpaid] at h

theorem deferred_fee_valid (d : Dates) (f : Fees) (day : Nat)
    (requestBeforePublication : d.request < requestFeeStandardPublication)
    (paid : f.paidInFull = some day) (afterPublication : requestFeeStandardPublication ≤ day)
    (byDesignatedDeadline : day ≤ f.deferredDue) (byReview : day ≤ d.review) :
    f.paymentValid d = true := by
  have requestBeforePayment : d.request ≤ day := by omega
  simp [Fees.paymentValid, Fees.paymentDue, requestBeforePublication, paid, afterPublication,
    byDesignatedDeadline, byReview, requestBeforePayment]

theorem late_payment_blocks (d : Dates) (f : Fees) (day : Nat)
    (paid : f.paidInFull = some day) (late : f.paymentDue d < day) :
    f.paymentValid d = false := by
  simp [Fees.paymentValid, paid, Nat.not_le.mpr late]

theorem unresolved_adjustment_blocks (d : Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) (g : Grant) (wait : delay.mustWait = true) :
    evaluate (some d) e f delay ≠ .eligible g := by
  intro granted
  have h := ((eligible_iff _ _ _ _ _).mp granted).2.2.2.2.2.1
  simp [wait] at h

theorem legacy_expiry_start (d : Dates) (e : Entitlement) (f : Fees)
    (delay : GrantDelayStatus) (g : Grant) (granted : evaluate (some d) e f delay = .eligible g)
    (expired : d.termEnd < examinationCommencement) :
    g.legacyExpiry = true ∧ g.startsOn = d.termEnd := by
  have h := ((eligible_iff _ _ _ _ _).mp granted).2.2.2.2.2.2.2
  simp [h, Dates.legacyExpiry, expired]


/-- Same ordinal dates as the case study in the legal mapping. -/
private def fiveCapExample : Dates where
  filing := 733924 -- 2010-06-01
  announcement := 735750 -- 2015-06-01
  approval := .ordinary 738307 -- 2022-06-01
  request := 738308 -- 2022-06-02
  threeMonthAnniversary := 738399 -- 2022-09-01
  requestDue := 738399
  review := 739105 -- 2024-08-07
  filingPlusFiveYears := 735750
  termEnd := 741229 -- 2030-06-01
  termEndPlusFiveYears := 743055 -- 2035-06-01
  approvalPlusFourteenYears := 743421 -- 2036-06-01

private def fourteenCapExample : Dates where
  filing := 736116 -- 2016-06-01
  announcement := 737211 -- 2019-06-01
  approval := .ordinary 739038 -- 2024-06-01
  request := 739131 -- 2024-09-02
  threeMonthAnniversary := 739130 -- 2024-09-01
  requestDue := 739131 -- 2024-09-02
  review := 739132 -- 2024-09-03
  filingPlusFiveYears := 737942 -- 2021-06-01
  termEnd := 743421 -- 2036-06-01
  termEndPlusFiveYears := 745247 -- 2041-06-01
  approvalPlusFourteenYears := 744151 -- 2038-06-01

private def eligibleExample : Entitlement where
  qualifiedNewDrugAndPatent := true
  patentHolderRequest := true
  sameMarketingLicenceHolder := true
  writtenConsent := false
  properRepresentative := true
  activeAtRequest := true
  priorMarketingCompensation := false
  chosen := ⟨1, 1⟩
  history := []

-- Illustrative input only. Payment predates 26 October, so inclusion of that day is immaterial.
private def deferredExampleFees : Fees := ⟨739185, some 739104⟩ -- 2024-10-26, 2024-08-06
private def regularExampleFees : Fees := ⟨739131, some 739131⟩

example : candidate fiveCapExample = 2557 ∧
    evaluate (some fiveCapExample) eligibleExample deferredExampleFees .settled =
      .eligible ⟨1826, 741229, 743055, false⟩ := by decide

example : candidate fourteenCapExample = 1096 ∧
    evaluate (some fourteenCapExample) eligibleExample regularExampleFees .settled =
      .eligible ⟨730, 743421, 744151, false⟩ := by decide

example : evaluate (some { fourteenCapExample with
      termEnd := 744151, termEndPlusFiveYears := 745977 })
    eligibleExample regularExampleFees .settled = .noPositiveTerm := by decide

example : evaluate (some fourteenCapExample) { eligibleExample with history := [⟨2, 1⟩] }
    regularExampleFees .settled = .conditionsNotMet := by decide

example : evaluate (some fourteenCapExample) { eligibleExample with history := [⟨1, 2⟩] }
    regularExampleFees .settled = .conditionsNotMet := by decide

example : evaluate none eligibleExample regularExampleFees .settled = .missingDates := by decide

example : evaluate (some { fiveCapExample with
      filing := 731002, filingPlusFiveYears := 732828, announcement := 732828, approval := .ordinary 737942,
      request := 737943, threeMonthAnniversary := 738034, requestDue := 738034,
      termEnd := 738307, termEndPlusFiveYears := 740133, approvalPlusFourteenYears := 743055 })
    eligibleExample deferredExampleFees .settled = .eligible ⟨1826, 738307, 740133, true⟩ := by decide

example : evaluate (some fourteenCapExample) eligibleExample regularExampleFees .decisionPending =
    .awaitingGrantDelay := by decide


example : evaluate (some { fourteenCapExample with request := 739132 })
    eligibleExample regularExampleFees .settled = .untimely := by decide

private def conditionalExample : Dates :=
  { fourteenCapExample with
    approval := .conditional 739038 739099 -- 2024-06-01, 2024-08-01
    request := 739191 -- 2024-11-01
    threeMonthAnniversary := 739191
    requestDue := 739191
    review := 739191 }

example : evaluate (some conditionalExample) eligibleExample ⟨0, some 739191⟩ .settled =
    .eligible ⟨730, 743421, 744151, false⟩ := by decide

example : evaluate (some { conditionalExample with announcement := 739039 })
    eligibleExample ⟨0, some 739191⟩ .settled = .grantTimingNeedsReview := by decide

example : evaluate (some { conditionalExample with announcement := 739099 })
    eligibleExample ⟨0, some 739191⟩ .settled = .conditionsNotMet := by decide

end CnLaw.Semantics.PatentMarketingTerm
