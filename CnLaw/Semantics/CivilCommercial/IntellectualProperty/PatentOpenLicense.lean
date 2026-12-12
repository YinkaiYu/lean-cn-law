import Std
import CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentTerm

namespace CnLaw.Semantics.PatentOpenLicense

open CnLaw.Semantics.PatentTerm (Kind)

/-! Dates are certified Gregorian day ordinals (0001-01-01 is day 1).
The caller certifies statutory calendar calculations, including any applicable Rule 5
deadline adjustments. The model compares the resulting ordinals. -/

def amendedLawDay : Nat := 737942

def amendedRulesDay : Nat := 738905

/-- CNIPA Announcement No. 559, Article 14 concerns the declaration and review dates. -/
def amendedReviewApplies (submitted reviewed : Nat) : Bool :=
  decide (amendedLawDay ≤ submitted ∧ amendedRulesDay ≤ reviewed ∧ submitted ≤ reviewed)

theorem amendedReviewApplies_iff (submitted reviewed : Nat) :
    amendedReviewApplies submitted reviewed = true ↔
      737942 ≤ submitted ∧ 738905 ≤ reviewed ∧ submitted ≤ reviewed := by
  exact ⟨of_decide_eq_true, decide_eq_true⟩

structure Event where
  day : Nat
  sequence : Nat
  deriving DecidableEq, Repr

/-- Within-day ordering is used solely to determine whether the grant was announced first. -/
def Event.precedes (first second : Event) : Bool :=
  decide (first.day < second.day ∨ first.day = second.day ∧ first.sequence < second.sequence)

inductive Report where
  | absent
  | favorable
  | adverse
  deriving DecidableEq, Repr

def reportMeetsReview (kind : Kind) (report : Report) : Bool :=
  match kind with
  | .invention => true
  | .utility | .design => report == .favorable

theorem report_requirements (report : Report) :
    reportMeetsReview .invention report = true ∧
      (reportMeetsReview .utility report = true ↔ report = .favorable) ∧
      (reportMeetsReview .design report = true ↔ report = .favorable) := by
  cases report <;> decide

inductive Pledge where
  | unpledged
  | consented
  | refused
  | awaitingEvidence
  deriving DecidableEq, Repr

structure Declaration where
  kind : Kind
  grantAnnouncement : Option Event
  submitted : Event
  ownerVoluntarilyFiledInWritingWithCNIPA : Bool
  patentNumberStated : Bool
  ownerNameStated : Bool
  feeMethodStated : Bool
  feeStandardStated : Bool
  licenseTermStated : Bool
  otherRequiredMattersStated : Bool
  accurateClearAndNonPromotional : Bool
  honestMaterialsAndDisclosure : Bool
  exclusiveOrSoleLicenseInForce : Bool
  suspendedUnderRule103Or104 : Bool
  requiredAnnualFeesUnpaid : Bool
  otherImpedimentToImplementation : Bool
  terminated : Bool
  whollyInvalidated : Bool
  guidelinesFormalitiesMet : Bool
  report : Report
  pledge : Pledge
  deriving Repr

/-- Patent Law Art. 50, Implementing Rules 85–86 and 88, and Examination Guidelines
Part V Chapter 11 §§3.1–3.3. The final formalities input is a certified review conclusion
covering applicable format, authentication, co-owner evidence and fee explanation. -/
def Declaration.conditionsApartFromPledge (d : Declaration) : Bool :=
  (d.grantAnnouncement.any (·.precedes d.submitted)) &&
  d.ownerVoluntarilyFiledInWritingWithCNIPA &&
  d.patentNumberStated && d.ownerNameStated && d.feeMethodStated && d.feeStandardStated &&
  d.licenseTermStated && d.otherRequiredMattersStated && d.accurateClearAndNonPromotional &&
  d.honestMaterialsAndDisclosure && !d.exclusiveOrSoleLicenseInForce &&
  !d.suspendedUnderRule103Or104 && !d.requiredAnnualFeesUnpaid &&
  !d.otherImpedimentToImplementation && !d.terminated && !d.whollyInvalidated &&
  d.guidelinesFormalitiesMet && reportMeetsReview d.kind d.report

inductive Review where
  | outsideTransition
  | blocked
  | consentUnverified
  | eligible
  deriving DecidableEq, Repr

def review (d : Declaration) (reviewed : Nat) : Review :=
  if !amendedReviewApplies d.submitted.day reviewed then .outsideTransition
  else if !d.conditionsApartFromPledge then .blocked
  else match d.pledge with
  | .unpledged | .consented => .eligible
  | .refused => .blocked
  | .awaitingEvidence => .consentUnverified

theorem review_outsideTransition_iff (d : Declaration) (reviewed : Nat) :
    review d reviewed = .outsideTransition ↔
      amendedReviewApplies d.submitted.day reviewed = false := by
  cases h : amendedReviewApplies d.submitted.day reviewed
  · simp [review, h]
  · cases hConditions : d.conditionsApartFromPledge <;> cases hp : d.pledge <;>
      simp [review, h, hConditions, hp]

theorem review_eligible_iff (d : Declaration) (reviewed : Nat) :
    review d reviewed = .eligible ↔
      amendedReviewApplies d.submitted.day reviewed = true ∧
      d.conditionsApartFromPledge = true ∧
      (d.pledge = .unpledged ∨ d.pledge = .consented) := by
  cases h : amendedReviewApplies d.submitted.day reviewed <;>
    cases hConditions : d.conditionsApartFromPledge <;> cases hp : d.pledge <;>
    simp [review, h, hConditions, hp]

theorem review_consentUnverified_iff (d : Declaration) (reviewed : Nat) :
    review d reviewed = .consentUnverified ↔
      amendedReviewApplies d.submitted.day reviewed = true ∧
      d.conditionsApartFromPledge = true ∧ d.pledge = .awaitingEvidence := by
  cases h : amendedReviewApplies d.submitted.day reviewed <;>
    cases hConditions : d.conditionsApartFromPledge <;> cases hp : d.pledge <;>
    simp [review, h, hConditions, hp]

theorem review_blocked_iff (d : Declaration) (reviewed : Nat) :
    review d reviewed = .blocked ↔
      amendedReviewApplies d.submitted.day reviewed = true ∧
      (d.conditionsApartFromPledge = false ∨ d.pledge = .refused) := by
  cases h : amendedReviewApplies d.submitted.day reviewed <;>
    cases hc : d.conditionsApartFromPledge <;> cases hp : d.pledge <;>
    simp [review, h, hc, hp]

theorem no_grant_or_statutory_obstacle_blocks (d : Declaration) (reviewed : Nat)
    (ht : amendedReviewApplies d.submitted.day reviewed = true)
    (obstacle : d.grantAnnouncement.any (·.precedes d.submitted) = false ∨
      d.exclusiveOrSoleLicenseInForce = true ∨ d.suspendedUnderRule103Or104 = true ∨
      d.requiredAnnualFeesUnpaid = true ∨ d.otherImpedimentToImplementation = true ∨
      d.honestMaterialsAndDisclosure = false) :
    review d reviewed = .blocked := by
  refine (review_blocked_iff d reviewed).2 ⟨ht, Or.inl ?_⟩
  rcases obstacle with h | h | h | h | h | h <;> simp [Declaration.conditionsApartFromPledge, h]

/-- A certified, duly published offer and the inclusive last day on which it can be accepted. -/
structure Offer where
  publication : Nat
  lastAcquisitionDay : Nat
  deriving Repr

/-- A request may be pending. An effective withdrawal is certified by its CNIPA announcement
day, with the written request submitted on or before that day. -/
structure Withdrawal where
  writtenRequest : Nat
  announcement : Option { day : Nat // writtenRequest ≤ day }

def Withdrawal.effectiveOn (withdrawal : Option Withdrawal) : Option Nat :=
  withdrawal.bind fun request => request.announcement.map Subtype.val

structure Attempt where
  /-- Day of the person's certified written notice to the patent owner for this offer. -/
  notice : Option Nat
  /-- Day of certified compliance with the announced fee standard and payment method. -/
  payment : Option Nat
  deriving Repr

/-- Law Art. 51(1), with the opening and closing of the offer under Art. 50.
The result is the historical date of acquisition for the identified person and offer. -/
def acquisitionDay (offer : Option Offer) (withdrawal : Option Withdrawal)
    (attempt : Attempt) : Option Nat :=
  match offer, attempt.notice, attempt.payment with
  | some published, some notice, some payment =>
    let completed := max notice payment
    if published.publication ≤ notice ∧ published.publication ≤ payment ∧
        completed ≤ published.lastAcquisitionDay ∧
        ((Withdrawal.effectiveOn withdrawal).all (fun day => completed < day)) = true then
      some completed
    else
      none
  | _, _, _ => none

theorem acquisition_without_publication (withdrawal : Option Withdrawal) (attempt : Attempt) :
    acquisitionDay none withdrawal attempt = none := rfl

theorem acquisition_missing_conditions (offer : Option Offer) (withdrawal : Option Withdrawal)
    (attempt : Attempt) (missing : attempt.notice = none ∨ attempt.payment = none) :
    acquisitionDay offer withdrawal attempt = none := by
  rcases missing with missing | missing
  · cases offer <;> simp [acquisitionDay, missing]
  · cases offer <;> cases h : attempt.notice <;> simp [acquisitionDay, h, missing]

theorem acquisition_iff (offer : Offer) (withdrawal : Option Withdrawal)
    (notice payment day : Nat) :
    acquisitionDay (some offer) withdrawal ⟨some notice, some payment⟩ = some day ↔
      offer.publication ≤ notice ∧ offer.publication ≤ payment ∧
      max notice payment ≤ offer.lastAcquisitionDay ∧
      ((Withdrawal.effectiveOn withdrawal).all (fun after => max notice payment < after)) = true ∧
      max notice payment = day := by
  simp only [acquisitionDay]
  split <;> rename_i h
  · simp [h.1, h.2.1, h.2.2.1, h.2.2.2]
  · exact ⟨by simp, fun ht => (h ⟨ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1⟩).elim⟩

theorem pending_withdrawal_has_no_effect (offer : Option Offer) (request : Nat)
    (attempt : Attempt) :
    acquisitionDay offer (some ⟨request, none⟩) attempt = acquisitionDay offer none attempt := rfl

theorem prior_acquisition_survives_withdrawal (offer : Option Offer) (withdrawal : Withdrawal)
    (attempt : Attempt) (acquired announced : Nat)
    (he : Withdrawal.effectiveOn (some withdrawal) = some announced)
    (ha : acquisitionDay offer none attempt = some acquired)
    (prior : acquired < announced) :
    acquisitionDay offer (some withdrawal) attempt = some acquired := by
  cases offer with
  | none => simp [acquisitionDay] at ha
  | some offer =>
    cases hn : attempt.notice with
    | none => simp [acquisitionDay, hn] at ha
    | some notice =>
      cases hp : attempt.payment with
      | none => simp [acquisitionDay, hn, hp] at ha
      | some payment =>
        have hAttempt : attempt = ⟨some notice, some payment⟩ := by
          cases attempt
          simp only [Attempt.mk.injEq]
          exact ⟨hn, hp⟩
        rw [hAttempt] at ha ⊢
        have conditions := (acquisition_iff offer none notice payment acquired).1 ha
        apply (acquisition_iff offer (some withdrawal) notice payment acquired).2
        refine ⟨conditions.1, conditions.2.1, conditions.2.2.1, ?_, conditions.2.2.2.2⟩
        simp [he, conditions.2.2.2.2, prior]

theorem acquisition_blocked_at_or_after_withdrawal (offer : Offer) (withdrawal : Withdrawal)
    (notice payment announced : Nat)
    (he : Withdrawal.effectiveOn (some withdrawal) = some announced)
    (late : announced ≤ max notice payment) :
    acquisitionDay (some offer) (some withdrawal) ⟨some notice, some payment⟩ = none := by
  cases result : acquisitionDay (some offer) (some withdrawal) ⟨some notice, some payment⟩ with
  | none => rfl
  | some acquired =>
    have early := ((acquisition_iff offer (some withdrawal) notice payment acquired).1 result).2.2.2.1
    simp [he] at early
    omega

/-- Rule 87: filing is a post-acquisition duty. Evidence completeness is separately certified. -/
def recordFilingDuty (acquisition : Option Nat) : Bool :=
  acquisition.isSome

def canFileRecord (acquisition : Option Nat) (ownerOrLicensee writtenProof : Bool) : Bool :=
  recordFilingDuty acquisition && ownerOrLicensee && writtenProof

theorem record_filing_iff (acquisition : Option Nat) (ownerOrLicensee writtenProof : Bool) :
    canFileRecord acquisition ownerOrLicensee writtenProof = true ↔
      (∃ day, acquisition = some day) ∧ ownerOrLicensee = true ∧ writtenProof = true := by
  cases acquisition <;> simp [canFileRecord, recordFilingDuty]

inductive ParallelLicense where
  | ordinary
  | exclusive
  | sole
  deriving DecidableEq, Repr

/-- Art. 51(3) permission while the patent is under open licensing. -/
def parallelPermission (license : ParallelLicense) (feeNegotiated : Bool) : Bool :=
  license == .ordinary && feeNegotiated

theorem parallel_permission_iff (license : ParallelLicense) (feeNegotiated : Bool) :
    parallelPermission license feeNegotiated = true ↔
      license = .ordinary ∧ feeNegotiated = true := by
  cases license <;> cases feeNegotiated <;> decide

/-- Art. 51(2), Rules 87–88 and Guidelines §8. The caller certifies the contract period,
fee due status as of record filing, and any cutoff at the next patent year on withdrawal. -/
def feeReductionGround (acquisition : Option Nat) (withinImplementationPeriod recordAccepted
    notDueAtFiling withinWithdrawalFeeCutoff honestMaterialsAndDisclosure : Bool) : Bool :=
  acquisition.isSome && withinImplementationPeriod && recordAccepted && notDueAtFiling &&
    withinWithdrawalFeeCutoff && honestMaterialsAndDisclosure

theorem fee_reduction_ground_iff (acquisition : Option Nat)
    (inPeriod recorded notDue withinCutoff honest : Bool) :
    feeReductionGround acquisition inPeriod recorded notDue withinCutoff honest = true ↔
      (∃ day, acquisition = some day) ∧ inPeriod = true ∧ recorded = true ∧
      notDue = true ∧ withinCutoff = true ∧ honest = true := by
  cases acquisition <;> simp [feeReductionGround, and_assoc]

theorem dishonest_fee_reduction_blocked (acquisition : Option Nat) (inPeriod recorded notDue
    withinCutoff : Bool) :
    feeReductionGround acquisition inPeriod recorded notDue withinCutoff false = false := by
  simp [feeReductionGround]

example : amendedReviewApplies 737942 738905 = true := by decide
example : amendedReviewApplies 737941 738905 = false := by decide
example : amendedReviewApplies 737942 738904 = false := by decide

private def completeDeclaration : Declaration :=
  ⟨.invention, some ⟨737942, 0⟩, ⟨737943, 0⟩, true, true, true, true, true, true, true, true, true,
    false, false, false, false, false, false, true, .absent, .unpledged⟩

example : review completeDeclaration 738905 = .eligible := by decide
example : review { completeDeclaration with kind := .utility } 738905 = .blocked := by decide
example : review { completeDeclaration with kind := .design } 738905 = .blocked := by decide
example : review { completeDeclaration with pledge := .awaitingEvidence } 738905 =
    .consentUnverified := by decide
example : review { completeDeclaration with pledge := .refused } 738905 = .blocked := by decide
example : review { completeDeclaration with pledge := .consented } 738905 = .eligible := by decide

private def exampleOffer : Offer := ⟨738905, 738919⟩
private def exampleWithdrawal : Withdrawal := ⟨738908, some ⟨738910, by decide⟩⟩

example : acquisitionDay (some exampleOffer) (some exampleWithdrawal) ⟨some 738908, some 738909⟩ =
    some 738909 := by decide
example : acquisitionDay (some exampleOffer) (some exampleWithdrawal) ⟨some 738908, some 738910⟩ =
    none := by decide
example : acquisitionDay (some exampleOffer) none ⟨none, none⟩ = none := by decide
example : acquisitionDay (some exampleOffer) none ⟨some 738905, some 738919⟩ = some 738919 := by decide
example : acquisitionDay (some exampleOffer) none ⟨some 738905, some 738920⟩ = none := by decide

end CnLaw.Semantics.PatentOpenLicense
