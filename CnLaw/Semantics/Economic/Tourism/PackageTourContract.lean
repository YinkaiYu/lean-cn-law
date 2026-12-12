import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-!
Tourism Law (second amendment, 2018-10-26), Arts. 35(2)–(3), 63–65, 68 and 70(1)–(2).
Apply these checks to an established package tour governed by that edition. National
corpus anchors: cn_05_045#art35, #art63, #art64, #art65, #art68, #art70 and #art111.
Amounts are in fen. Missing evidence is distinct from an established negative fact.
-/
namespace CnLaw.Semantics.PackageTourContract

inductive Result (α : Type) where
  | outside
  | pending
  | invalid
  | applies (value : α)
  deriving DecidableEq, Repr

private def require (fact : Option Bool) (outcome : Result α) : Result α :=
  match fact with
  | some true => outcome
  | some false => .outside
  | none => .pending

private def both : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private theorem both_true (a b : Option Bool) :
    both a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem both_false_right (a : Option Bool) : both a (some false) = some false := by
  rcases a with _ | (_ | _) <;> decide

private theorem require_applies_iff (fact : Option Bool) (outcome : Result α) (value : α) :
    require fact outcome = .applies value ↔ fact = some true ∧ outcome = .applies value := by
  cases fact with
  | none => simp [require]
  | some b => cases b <;> simp [require]

/-- Findings for the particular arrangement, including separate evidence
of agreement or a tourist request and the effect on other tourists. -/
structure ArrangementFacts where
  made : Option Bool
  mutualAgreement : Option Bool
  touristRequest : Option Bool
  affectsOthers : Option Bool
  deriving DecidableEq, Repr

private def either (a b : Option Bool) : Option Bool :=
  (both (a.map (! ·)) (b.map (! ·))).map (! ·)

private theorem either_true (a b : Option Bool) :
    either a b = some true ↔ a = some true ∨ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

/-- Art. 35(2). A known adverse effect defeats the exception. -/
def arrangementResult (f : ArrangementFacts) : Result Bool :=
  require f.made <|
    match both (either f.mutualAgreement f.touristRequest) (f.affectsOthers.map (! ·)) with
    | some justified => .applies justified
    | none => .pending

/-- Each kind is checked against its own evidence. -/
def assessArrangements (shopping project : ArrangementFacts) : Result Bool × Result Bool :=
  (arrangementResult shopping, arrangementResult project)

theorem arrangement_exception_iff (f : ArrangementFacts) :
    arrangementResult f = .applies true ↔
      f.made = some true ∧ (f.mutualAgreement = some true ∨ f.touristRequest = some true) ∧
      f.affectsOthers = some false := by
  unfold arrangementResult
  rw [require_applies_iff]
  have h (b : Option Bool) :
      (match b with | some ok => Result.applies ok | none => .pending) = .applies true ↔
        b = some true := by cases b <;> simp
  rw [h, both_true, either_true]
  cases h : f.affectsOthers with
  | none => simp
  | some b => cases b <;> simp

theorem affected_arrangement_prohibited (agreed requested : Option Bool) :
    arrangementResult ⟨some true, agreed, requested, some true⟩ = .applies false := by
  simp [arrangementResult, require, both_false_right]

theorem arrangement_missing_evidence (agreement request affected : Option Bool) :
    arrangementResult ⟨none, agreement, request, affected⟩ = .pending ∧
    arrangementResult ⟨some true, some true, request, none⟩ = .pending ∧
    arrangementResult ⟨some true, none, some false, some false⟩ = .pending ∧
    arrangementResult ⟨some true, some false, none, some false⟩ = .pending := by
  refine ⟨rfl, ?_, rfl, rfl⟩
  rcases request with _ | (_ | _) <;> decide

/-- The subject of a request arising from a violation of either paragraph.
Goods can be the subject even when no specific shop was designated. -/
inductive RemedySubject where
  | goods
  | paidProject
  deriving DecidableEq, Repr

inductive ShoppingRemedy where
  | arrangeReturnAndAdvancePrice
  | refundProjectFee
  deriving DecidableEq, Repr

def remedyFor : RemedySubject → ShoppingRemedy
  | .goods => .arrangeReturnAndAdvancePrice
  | .paidProject => .refundProjectFee

/-- Gregorian ordinals from the same verified calendar and time zone.
The last day incorporates any legally applicable extension. The clock finding
is needed on that day alone. Same-date requests need separate legal and time
findings; this date-only check leaves those requests pending. -/
structure ReturnCalendar where
  ended : Nat
  requested : Nat
  lastDay : Nat
  afterClosing : Option Bool

/-- Art. 35(3). The linked violation is the established finding under paragraph
1 or 2 for the goods or project underlying this particular request. -/
def shoppingRemedy (subject : RemedySubject) (linkedViolation : Option Bool)
    (calendar : Option ReturnCalendar) : Result ShoppingRemedy :=
  require linkedViolation <| match calendar with
    | none => .pending
    | some c =>
      if c.ended = 0 ∨ c.requested < c.ended ∨ c.lastDay < c.ended + 30 then .invalid
      else if c.requested = c.ended then .pending
      else match CivilTimeLimits.afterCutoff c.ended c.lastDay c.requested c.afterClosing with
        | some false => .applies (remedyFor subject)
        | some true => .outside
        | none => .pending

theorem shopping_missing_evidence (subject : RemedySubject) (calendar : Option ReturnCalendar) :
    shoppingRemedy subject none calendar = .pending ∧
    shoppingRemedy subject (some true) none = .pending := by
  simp [shoppingRemedy, require]

theorem shopping_same_day_pending (subject : RemedySubject) (ended last : Nat)
    (closing : Option Bool) (positive : 0 < ended) (valid : ended + 30 ≤ last) :
    shoppingRemedy subject (some true) (some ⟨ended, ended, last, closing⟩) = .pending := by
  simp [shoppingRemedy, require, show ended ≠ 0 by omega, show ¬ last < ended + 30 by omega]

theorem shopping_before_last_day (subject : RemedySubject) (c : ReturnCalendar)
    (positive : 0 < c.ended) (valid : c.ended + 30 ≤ c.lastDay)
    (afterEnd : c.ended < c.requested) (beforeLast : c.requested < c.lastDay) :
    shoppingRemedy subject (some true) (some c) = .applies (remedyFor subject) := by
  simp [shoppingRemedy, require, CivilTimeLimits.afterCutoff,
    show c.ended ≠ 0 by omega, show ¬ c.requested < c.ended by omega,
    show ¬ c.lastDay < c.ended + 30 by omega, show c.requested ≠ c.ended by omega,
    show ¬ c.lastDay ≤ c.ended by omega, show c.requested ≠ c.lastDay by omega,
    show ¬ c.lastDay < c.requested by omega]

theorem shopping_last_day (subject : RemedySubject) (ended last : Nat) (closing : Option Bool)
    (positive : 0 < ended) (valid : ended + 30 ≤ last) :
    shoppingRemedy subject (some true) (some ⟨ended, last, last, closing⟩) =
      (match closing with
       | some false => .applies (remedyFor subject)
       | some true => .outside
       | none => .pending) := by
  simp [shoppingRemedy, require, CivilTimeLimits.afterCutoff,
    show ended ≠ 0 by omega, show ¬ last < ended by omega,
    show ¬ last < ended + 30 by omega, show last ≠ ended by omega,
    show ¬ last ≤ ended by omega]

theorem shopping_after_last_day (subject : RemedySubject) (c : ReturnCalendar)
    (positive : 0 < c.ended) (valid : c.ended + 30 ≤ c.lastDay)
    (late : c.lastDay < c.requested) :
    shoppingRemedy subject (some true) (some c) = .outside := by
  have cutoff := CivilTimeLimits.after_cutoff_later c.ended c.lastDay c.requested
    c.afterClosing (by omega) late
  simp [shoppingRemedy, require, cutoff, show c.ended ≠ 0 by omega,
    show ¬ c.requested < c.ended by omega, show ¬ c.lastDay < c.ended + 30 by omega,
    show c.requested ≠ c.ended by omega]

theorem shopping_invalid_calendar (subject : RemedySubject) (c : ReturnCalendar)
    (bad : c.ended = 0 ∨ c.requested < c.ended ∨ c.lastDay < c.ended + 30) :
    shoppingRemedy subject (some true) (some c) = .invalid := by
  simp [shoppingRemedy, require, bad]

inductive TripKind where
  | domestic
  | outbound
  deriving DecidableEq, Repr

def noticeDays : TripKind → Nat
  | .domestic => 7
  | .outbound => 30

inductive Notice where
  | notGiven
  | given (day : Nat)
  deriving DecidableEq, Repr

/-- Art. 63(1). Compare certified Gregorian ordinals for effective notice and
scheduled departure once the trip has been classified. The output concerns
timely notice of cancellation only. -/
def shortfallNotice (cannotTourDueToShortfall : Option Bool) (kind : Option TripKind)
    (departure : Nat) (notice : Option Notice) : Result Bool :=
  require cannotTourDueToShortfall <| match kind with
    | none => .pending
    | some kind =>
      if departure = 0 then .invalid else
      match notice with
      | none => .pending
      | some .notGiven => .applies false
      | some (.given day) =>
        if day = 0 then .invalid else .applies (decide (day + noticeDays kind ≤ departure))

theorem notice_timely_iff (kind : TripKind) (departure day : Nat)
    (depValid : departure ≠ 0) (noticeValid : day ≠ 0) :
    shortfallNotice (some true) (some kind) departure (some (.given day)) = .applies true ↔
      day + noticeDays kind ≤ departure := by
  simp [shortfallNotice, require, depValid, noticeValid]

theorem notice_threshold (kind : TripKind) (day : Nat) (valid : 0 < day) :
    shortfallNotice (some true) (some kind) (day + noticeDays kind) (some (.given day)) =
        .applies true ∧
    shortfallNotice (some true) (some kind) (day + noticeDays kind - 1) (some (.given day)) =
        .applies false := by
  have threshold : 1 < noticeDays kind := by cases kind <;> decide
  simp [shortfallNotice, require, show day ≠ 0 by omega,
    show day + noticeDays kind - 1 ≠ 0 by omega,
    show ¬ day + noticeDays kind ≤ day + noticeDays kind - 1 by omega]

theorem notice_input_boundary (kind : TripKind) (departure : Nat) (notice : Option Notice)
    (valid : departure ≠ 0) :
    shortfallNotice (some true) none departure notice = .pending ∧
    shortfallNotice (some true) (some kind) departure none = .pending ∧
    shortfallNotice (some true) (some kind) departure (some .notGiven) = .applies false ∧
    shortfallNotice (some true) (some kind) departure (some (.given 0)) = .invalid := by
  simp [shortfallNotice, require, valid]

theorem notice_ground_and_departure (kind : Option TripKind) (departure : Nat)
    (notice : Option Notice) :
    shortfallNotice none kind departure notice = .pending ∧
    ∀ knownKind, shortfallNotice (some true) (some knownKind) 0 notice = .invalid := by
  exact ⟨rfl, fun _ => rfl⟩

inductive DelegationConsent where
  | written
  | oralOnly
  | disagrees
  deriving DecidableEq, Repr

inductive DelegationResponsibility where
  | organizerToTourist
  | delegateToOrganizer
  deriving DecidableEq, Repr

inductive Delegation where
  | allowed (responsibilities : List DelegationResponsibility)
  | writtenConsentMissing
  | touristMayCancel
  deriving DecidableEq, Repr

def shortfallDelegation (cannotTourDueToShortfall : Option Bool)
    (consent : Option DelegationConsent) : Result Delegation :=
  require cannotTourDueToShortfall <| match consent with
    | none => .pending
    | some .written => .applies (.allowed [.organizerToTourist, .delegateToOrganizer])
    | some .oralOnly => .applies .writtenConsentMissing
    | some .disagrees => .applies .touristMayCancel

theorem delegation_allowed_iff (shortfall : Option Bool) (consent : Option DelegationConsent)
    (responsibilities : List DelegationResponsibility) :
    shortfallDelegation shortfall consent = .applies (.allowed responsibilities) ↔
      shortfall = some true ∧ consent = some .written ∧
        responsibilities = [.organizerToTourist, .delegateToOrganizer] := by
  unfold shortfallDelegation
  rw [require_applies_iff]
  cases consent with
  | some c => cases c <;> simp [eq_comm (a := responsibilities)]
  | none => simp

/-- The established ground for this actual termination. Missing or disputed
attribution is none. A tourist declining delegation may terminate on the
group-size ground. Other established grounds include Article 67 events. -/
inductive CancellationGround where
  | groupSizeShortfall
  | voluntaryTourist
  | other
  deriving DecidableEq, Repr

/-- Art. 63(3). The actual termination and its causal ground are established
independently of the notice or delegation checks. -/
def shortfallRefund (ground : Option CancellationGround) (collected : Option Nat) : Result Nat :=
  require (ground.map (· == .groupSizeShortfall)) <|
    match collected with
    | some paid => .applies paid
    | none => .pending

theorem shortfall_full_refund (ground : Option CancellationGround) (collected : Option Nat)
    (refund : Nat) :
    shortfallRefund ground collected = .applies refund ↔
      ground = some .groupSizeShortfall ∧ collected = some refund := by
  unfold shortfallRefund
  rw [require_applies_iff]
  cases ground with
  | none => simp
  | some g => cases g <;> cases collected <;> simp

theorem shortfall_missing_evidence (collected : Option Nat) (consent : Option DelegationConsent) :
    shortfallDelegation (some true) none = .pending ∧
    shortfallDelegation none consent = .pending ∧
    shortfallRefund (some .groupSizeShortfall) none = .pending ∧
    shortfallRefund none collected = .pending := by
  exact ⟨rfl, rfl, rfl, rfl⟩

inductive Stage where
  | beforeStart
  | inProgress
  | ended
  deriving DecidableEq, Repr

inductive Refusal where
  | mustNotRefuse
  | justified
  deriving DecidableEq, Repr

/-- Art. 64. The first finding confirms that the tourist proposes to
transfer their own package-tour rights and obligations to a third party.
The ground for refusal is externally adjudicated. -/
def transferRefusal (proposed : Option Bool) (stage : Option Stage)
    (justified : Option Bool) : Result Refusal :=
  require (both proposed (stage.map (· == .beforeStart))) <|
    match justified with
    | none => .pending
    | some true => .applies .justified
    | some false => .applies .mustNotRefuse

theorem refusal_bar_iff (proposed : Option Bool) (stage : Option Stage) (ground : Option Bool) :
    transferRefusal proposed stage ground = .applies .mustNotRefuse ↔
      proposed = some true ∧ stage = some .beforeStart ∧ ground = some false := by
  unfold transferRefusal
  rw [require_applies_iff, both_true]
  have pre (s : Option Stage) : s.map (· == .beforeStart) = some true ↔
      s = some .beforeStart := by
    rcases s with _ | s
    · simp
    · cases s <;> decide
  rw [pre]
  rcases ground with _ | (_ | _) <;> simp

/-- Art. 64. The first input confirms an effective pre-departure transfer.
The second is the verified extra cost caused by it, zero if there is none. -/
def transferCost (effectiveTransfer : Option Bool) (increment : Option Nat) : Result Nat :=
  require effectiveTransfer <| match increment with
    | none => .pending
    | some total => .applies total

/-- The arithmetic condition on a proposed allocation to tourist and
transferee. The agreement or decision establishing shares is external. -/
def allocationMatches (total tourist transferee : Nat) : Bool :=
  decide (tourist + transferee = total)

theorem allocation_conserves (effective : Option Bool) (increment : Option Nat)
    (total tourist transferee : Nat) :
    (transferCost effective increment = .applies total ∧
      allocationMatches total tourist transferee = true) ↔
    effective = some true ∧ increment = some total ∧ tourist + transferee = total := by
  unfold transferCost
  rw [require_applies_iff]
  cases increment <;> simp [allocationMatches, and_assoc]

theorem transfer_missing_evidence (increment : Option Nat) (justified : Option Bool) :
    transferRefusal (some true) (some .beforeStart) none = .pending ∧
    transferRefusal none (some .beforeStart) justified = .pending ∧
    transferRefusal (some true) none justified = .pending ∧
    transferCost (some true) none = .pending ∧
    transferCost none increment = .pending := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 65. The amount of necessary expenses includes only verified
deductible expenses. The termination must be on the voluntary ground. -/
def voluntaryRefund (ground : Option CancellationGround) (stage : Option Stage)
    (collected necessary : Option Nat) : Result Nat :=
  require (ground.map (· == .voluntaryTourist)) <| match stage with
    | none => .pending
    | some .ended => .outside
    | some .beforeStart | some .inProgress =>
      match collected, necessary with
      | some paid, some costs => if costs ≤ paid then .applies (paid - costs) else .invalid
      | _, _ => .pending

theorem voluntary_refund_iff (stage : Stage) (paid costs refund : Nat) :
    voluntaryRefund (some .voluntaryTourist) (some stage) (some paid) (some costs) = .applies refund ↔
      stage ≠ .ended ∧ costs ≤ paid ∧ refund + costs = paid := by
  by_cases within : costs ≤ paid
  · have balance (h : paid - costs = refund) : refund + costs = paid := by omega
    have amount (h : refund + costs = paid) : paid - costs = refund := by omega
    cases stage <;> simp [voluntaryRefund, require, within, show paid - costs = refund ↔
      refund + costs = paid from ⟨balance, amount⟩]
  · cases stage <;> simp [voluntaryRefund, require, within]

theorem voluntary_conservation (stage : Stage) (paid costs refund : Nat)
    (result : voluntaryRefund (some .voluntaryTourist) (some stage) (some paid) (some costs) = .applies refund) :
    refund + costs = paid := by
  exact ((voluntary_refund_iff stage paid costs refund).mp result).2.2

theorem voluntary_overdrawn (stage : Stage) (paid costs : Nat)
    (beforeEnd : stage ≠ .ended) (over : paid < costs) :
    voluntaryRefund (some .voluntaryTourist) (some stage) (some paid) (some costs) = .invalid := by
  cases stage <;> simp_all [voluntaryRefund, require, show ¬ costs ≤ paid by omega]

theorem voluntary_missing_evidence (stage : Stage) (amount : Nat) (beforeEnd : stage ≠ .ended) :
    voluntaryRefund (some .voluntaryTourist) (some stage) (some amount) none = .pending ∧
    voluntaryRefund (some .voluntaryTourist) (some stage) none (some amount) = .pending ∧
    voluntaryRefund (some .voluntaryTourist) none (some amount) (some amount) = .pending := by
  cases stage <;> simp_all [voluntaryRefund, require]

theorem other_grounds_exclude_deduction (stage : Option Stage) (collected necessary : Option Nat) :
    voluntaryRefund (some .groupSizeShortfall) stage collected necessary = .outside ∧
    voluntaryRefund (some .other) stage collected necessary = .outside ∧
    voluntaryRefund none stage collected necessary = .pending := by
  exact ⟨rfl, rfl, rfl⟩

inductive ReturnAssistance where
  | departureOrReasonableTouristDestination
  deriving DecidableEq, Repr

inductive TerminationCause where
  | travelAgency
  | performanceAssistant
  | other
  deriving DecidableEq, Repr

private def duringCancellation (cancelled : Option Bool) (stage : Option Stage) : Option Bool :=
  both cancelled (stage.map (· == .inProgress))

/-- Art. 68. Assistance applies without a finding on the cause of termination. -/
def returnAssistance (cancelled : Option Bool) (stage : Option Stage) : Result ReturnAssistance :=
  require (duringCancellation cancelled stage) (.applies .departureOrReasonableTouristDestination)

/-- Art. 68. A positive result identifies the travel agency as payer. -/
def agencyReturnCost (cancelled : Option Bool) (stage : Option Stage)
    (cause : Option TerminationCause) : Result Unit :=
  require (duringCancellation cancelled stage) <| match cause with
    | some .travelAgency | some .performanceAssistant => .applies ()
    | some .other => .outside
    | none => .pending

theorem return_assistance_iff (cancelled : Option Bool) (stage : Option Stage) :
    returnAssistance cancelled stage = .applies .departureOrReasonableTouristDestination ↔
      cancelled = some true ∧ stage = some .inProgress := by
  rw [returnAssistance, require_applies_iff, duringCancellation, both_true]
  cases stage with
  | none => simp
  | some s => cases s <;> simp

theorem agency_return_cause_iff (cause : Option TerminationCause) :
    agencyReturnCost (some true) (some .inProgress) cause = .applies () ↔
      cause = some .travelAgency ∨ cause = some .performanceAssistant := by
  cases cause with
  | none => simp [agencyReturnCost, duringCancellation, both, require]
  | some c => cases c <;> simp [agencyReturnCost, duringCancellation, both, require]

theorem return_cost_evidence (cancelled : Option Bool) :
    agencyReturnCost cancelled (some .beforeStart) none = .outside ∧
    agencyReturnCost (some true) (some .inProgress) (some .other) = .outside ∧
    agencyReturnCost (some true) (some .inProgress) none = .pending := by
  refine ⟨?_, rfl, rfl⟩
  simp [agencyReturnCost, duringCancellation, both_false_right, require,
    show (Stage.beforeStart == Stage.inProgress) = false by decide]

theorem return_missing_evidence (cause : Option TerminationCause) :
    returnAssistance none (some .inProgress) = .pending ∧
    returnAssistance (some true) none = .pending ∧
    agencyReturnCost none (some .inProgress) cause = .pending ∧
    agencyReturnCost (some true) none cause = .pending := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 70(1)–(2). Each check uses the own-cause finding for the particular
nonperformance, defective performance or harm at issue. False means this
exclusion has been ruled out for that claim; disputed attribution is none. -/
private def ordinaryGround (breachOrCausalInjury touristOwnCause : Option Bool) : Result Unit :=
  require (both breachOrCausalInjury (touristOwnCause.map (! ·))) (.applies ())

/-- Nonperformance or nonconforming performance, for the contractual claim. -/
def breachGround (breach touristOwnCause : Option Bool) : Result Unit :=
  ordinaryGround breach touristOwnCause

/-- Personal injury or property loss caused by nonperformance or
nonconforming performance of the package tour contract. -/
def damageGround (breach injuryCausedByBreach touristOwnCause : Option Bool) : Result Unit :=
  ordinaryGround (both breach injuryCausedByBreach) touristOwnCause

theorem ordinary_ground_iff (breach injury own : Option Bool) :
    (breachGround breach own = .applies () ↔ breach = some true ∧ own = some false) ∧
    (damageGround breach injury own = .applies () ↔
      breach = some true ∧ injury = some true ∧ own = some false) := by
  simp only [breachGround, damageGround, ordinaryGround, require_applies_iff, both_true]
  rcases own with _ | (_ | _) <;> simp

theorem ordinary_pending_iff (breach injury own : Option Bool) :
    (breachGround breach own = .pending ↔
      breach ≠ some false ∧ own ≠ some true ∧ (breach = none ∨ own = none)) ∧
    (damageGround breach injury own = .pending ↔
      breach ≠ some false ∧ injury ≠ some false ∧ own ≠ some true ∧
        (breach = none ∨ injury = none ∨ own = none)) := by
  rcases breach with _ | (_ | _) <;> rcases injury with _ | (_ | _) <;>
    rcases own with _ | (_ | _) <;> decide

structure RefusalFacts where
  ableToPerform : Option Bool
  touristDemanded : Option Bool
  stillRefused : Option Bool
  refusalCausedSeriousConsequences : Option Bool
  touristOwnCause : Option Bool

def qualifiedRefusal (f : RefusalFacts) : Option Bool :=
  both (both f.ableToPerform f.touristDemanded)
    (both (both f.stillRefused f.refusalCausedSeriousConsequences) (f.touristOwnCause.map (! ·)))

structure ClaimRange where
  lower : Nat
  upper : Nat
  deriving DecidableEq, Repr

/-- The additional Art. 70(1) request range for a positive confirmed fee. -/
def additionalClaim (f : RefusalFacts) (fee : Option Nat) : Result ClaimRange :=
  require (qualifiedRefusal f) <| match fee with
    | none => .pending
    | some 0 => .invalid
    | some amount => .applies ⟨amount, 3 * amount⟩

theorem qualified_refusal_iff (f : RefusalFacts) :
    qualifiedRefusal f = some true ↔
      f.ableToPerform = some true ∧ f.touristDemanded = some true ∧
      f.stillRefused = some true ∧ f.refusalCausedSeriousConsequences = some true ∧
      f.touristOwnCause = some false := by
  unfold qualifiedRefusal
  repeat rw [both_true]
  cases h : f.touristOwnCause with
  | none => simp
  | some b => cases b <;> simp [and_assoc]

theorem additional_range_iff (f : RefusalFacts) (fee : Nat) (r : ClaimRange) :
    additionalClaim f (some fee) = .applies r ↔
      qualifiedRefusal f = some true ∧ 0 < fee ∧ r = ⟨fee, 3 * fee⟩ := by
  unfold additionalClaim
  rw [require_applies_iff]
  cases fee <;> simp [eq_comm (a := r)]

theorem additional_bounds (f : RefusalFacts) (fee : Nat) (r : ClaimRange)
    (h : additionalClaim f (some fee) = .applies r) :
    0 < r.lower ∧ r.lower = fee ∧ r.upper = 3 * fee ∧ r.lower ≤ r.upper := by
  obtain ⟨_, positive, rfl⟩ := (additional_range_iff f fee r).mp h
  exact ⟨positive, rfl, rfl, by change fee ≤ 3 * fee; omega⟩

theorem additional_fee_boundary (f : RefusalFacts) (qualified : qualifiedRefusal f = some true) :
    additionalClaim f none = .pending ∧ additionalClaim f (some 0) = .invalid ∧
    additionalClaim f (some 1) = .applies ⟨1, 3⟩ := by
  simp [additionalClaim, qualified, require]

theorem refusal_evidence_pending (fee : Option Nat) :
    additionalClaim ⟨none, some true, some true, some true, some false⟩ fee = .pending ∧
    additionalClaim ⟨some true, none, some true, some true, some false⟩ fee = .pending ∧
    additionalClaim ⟨some true, some true, none, some true, some false⟩ fee = .pending ∧
    additionalClaim ⟨some true, some true, some true, none, some false⟩ fee = .pending ∧
    additionalClaim ⟨some true, some true, some true, some true, none⟩ fee = .pending := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem own_cause_excludes (ground injury : Option Bool) (f : RefusalFacts) (fee : Option Nat)
    (own : f.touristOwnCause = some true) :
    breachGround ground (some true) = .outside ∧ damageGround ground injury (some true) = .outside ∧
      additionalClaim f fee = .outside := by
  simp [breachGround, damageGround, ordinaryGround, additionalClaim, qualifiedRefusal, own,
    both_false_right, require]

section Examples

-- Art. 35: one shop agreement does not cover the separate paid activity.
example : assessArrangements ⟨some true, some true, none, some false⟩
    ⟨some true, some false, some false, some false⟩ = (.applies true, .applies false) := by
  decide

example : arrangementResult ⟨some true, some true, none, some true⟩ = .applies false ∧
    arrangementResult ⟨some true, none, some true, some false⟩ = .applies true ∧
    arrangementResult ⟨some true, some true, some false, none⟩ = .pending := by decide

-- End 2025-03-16. Day 30 is 04-15 and day 31 is 04-16.
example : shoppingRemedy .goods (some true) (some ⟨739326, 739356, 739356, some false⟩) =
    .applies .arrangeReturnAndAdvancePrice ∧
    shoppingRemedy .paidProject (some true) (some ⟨739326, 739356, 739356, some false⟩) =
      .applies .refundProjectFee ∧
    shoppingRemedy .paidProject (some true) (some ⟨739326, 739357, 739356, none⟩) = .outside := by
  decide

example : shoppingRemedy .paidProject (some true) (some ⟨739326, 739356, 739356, none⟩) = .pending ∧
    shoppingRemedy .paidProject (some true) (some ⟨739326, 739356, 739356, some true⟩) = .outside ∧
    shoppingRemedy .paidProject (some true) (some ⟨739326, 739325, 739356, none⟩) = .invalid := by
  decide

-- End 2025-04-02. If the holiday extension applies, the cutoff moves from
-- 05-02 to 05-06 and the request on 05-03 remains in time.
example : shoppingRemedy .paidProject (some true) (some ⟨739343, 739374, 739377, none⟩) =
    .applies .refundProjectFee := by decide

-- Art. 63: scheduled departure 2025-06-10. Notices given on 06-04 and 06-03
-- (domestic), and 05-12 and 05-11 (outbound).
example : shortfallNotice (some true) (some .domestic) 739412 (some (.given 739406)) = .applies false ∧
    shortfallNotice (some true) (some .domestic) 739412 (some (.given 739405)) = .applies true ∧
    shortfallNotice (some true) (some .outbound) 739412 (some (.given 739383)) = .applies false ∧
    shortfallNotice (some true) (some .outbound) 739412 (some (.given 739382)) = .applies true := by decide

example : shortfallDelegation (some true) (some .oralOnly) = .applies .writtenConsentMissing ∧
    shortfallDelegation (some true) (some .written) =
      .applies (.allowed [.organizerToTourist, .delegateToOrganizer]) ∧
    shortfallDelegation (some true) (some .disagrees) = .applies .touristMayCancel ∧
    shortfallRefund (some .groupSizeShortfall) (some 500000) = .applies 500000 ∧
    voluntaryRefund (some .groupSizeShortfall) (some .beforeStart) (some 500000) (some 120000) =
      .outside := by decide

example : shortfallDelegation (some true) none = .pending ∧
    shortfallRefund none (some 500000) = .pending ∧
    shortfallRefund (some .groupSizeShortfall) (some 0) = .applies 0 := by decide

-- Art. 64: both the equal and the unequal arithmetic allocations conserve the total.
example : transferRefusal (some true) (some .beforeStart) (some false) = .applies .mustNotRefuse ∧
    transferRefusal (some true) (some .beforeStart) (some true) = .applies .justified ∧
    transferRefusal (some true) (some .inProgress) (some false) = .outside ∧
    transferRefusal (some true) (some .beforeStart) none = .pending ∧
    transferRefusal (some false) (some .beforeStart) (some false) = .outside ∧
    transferRefusal none (some .beforeStart) (some false) = .pending := by decide

example : transferCost (some true) (some 60000) = .applies 60000 ∧
    allocationMatches 60000 30000 30000 = true ∧ allocationMatches 60000 10000 50000 = true ∧
    allocationMatches 60000 10000 49999 = false ∧ transferCost (some true) none = .pending := by
  decide

-- Arts. 65 and 68: return costs and assistance have independent conditions.
example : voluntaryRefund (some .voluntaryTourist) (some .beforeStart) (some 480000) (some 120000) =
    .applies 360000 ∧
    voluntaryRefund (some .voluntaryTourist) (some .inProgress) (some 480000) (some 480000) = .applies 0 ∧
    voluntaryRefund (some .voluntaryTourist) (some .inProgress) (some 480000) (some 480001) = .invalid ∧
    voluntaryRefund (some .voluntaryTourist) (some .inProgress) (some 480000) none = .pending ∧
    voluntaryRefund (some .other) (some .inProgress) (some 600000) (some 200000) = .outside := by
  decide

example : returnAssistance (some true) (some .beforeStart) = .outside ∧
    returnAssistance (some true) (some .inProgress) = .applies .departureOrReasonableTouristDestination ∧
    agencyReturnCost (some true) (some .inProgress) (some .travelAgency) = .applies () ∧
    agencyReturnCost (some true) (some .inProgress) (some .performanceAssistant) = .applies () ∧
    agencyReturnCost (some true) (some .inProgress) (some .other) = .outside ∧
    agencyReturnCost (some true) (some .inProgress) none = .pending := by decide

-- Art. 70: ordinary breach can qualify independently of the additional claim.
private def refusalCase : RefusalFacts :=
  ⟨some true, some true, some true, some true, some false⟩

example : breachGround (some true) (some false) = .applies () ∧
    damageGround (some true) (some false) (some false) = .outside ∧
    damageGround (some false) (some true) (some false) = .outside ∧
    damageGround (some true) (some true) (some true) = .outside ∧
    damageGround (some true) (some true) (some false) = .applies () ∧
    additionalClaim refusalCase (some 400000) = .applies ⟨400000, 1200000⟩ := by decide

example : additionalClaim { refusalCase with ableToPerform := some false } (some 400000) = .outside ∧
    additionalClaim { refusalCase with touristDemanded := some false } (some 400000) = .outside ∧
    additionalClaim { refusalCase with stillRefused := some false } (some 400000) = .outside ∧
    additionalClaim { refusalCase with refusalCausedSeriousConsequences := some false }
      (some 400000) = .outside ∧
    additionalClaim { refusalCase with touristOwnCause := some true } (some 400000) = .outside := by
  decide

example : additionalClaim { refusalCase with refusalCausedSeriousConsequences := none }
      (some 400000) = .pending ∧
    additionalClaim refusalCase none = .pending ∧
    additionalClaim refusalCase (some 0) = .invalid := by decide

end Examples

end CnLaw.Semantics.PackageTourContract
