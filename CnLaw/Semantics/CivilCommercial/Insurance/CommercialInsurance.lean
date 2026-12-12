import Std

/-! Insurance Law (2015), Arts. 22–25, 32(2)–(3), 36, and Insurance Interpretation II
(2020 revision), Art. 15. Statutory time inputs use certified Gregorian ordinal days.
Amounts are in fen. Missing evidence is represented by `none`. -/
namespace CnLaw.Semantics.CommercialInsurance

structure Stamp where
  day : Nat
  minute : Fin 1440
  deriving DecidableEq, Repr

/-- An externally certified civil deadline. Midnight is minute 0 of the next day.
The calendar supplies the cutoff for the start day and the count of days, with any
applicable holiday, business-hours or other adjustment already incorporated. -/
abbrev Calendar := Nat → Nat → Option Stamp

def Stamp.minutes (stamp : Stamp) : Nat := stamp.day * 1440 + stamp.minute

private def compareCutoff (start : Nat) (cutoff event : Stamp) : Option Ordering :=
  if cutoff.day < start ∨ event.day < start then none
  else some (compare (event.minutes) (cutoff.minutes))

def periodPosition (cal : Calendar) (start days : Nat) (event : Stamp) : Option Ordering :=
  (cal start days).bind fun cutoff =>
    if cutoff.day < start + days then none else compareCutoff start cutoff event

def onTime (position : Option Ordering) : Option Bool :=
  position.map (· != .gt)

/-- The clock starts when both the request and some relevant initial material have been received.
Their verified dates can differ. The later date is the first day on which both are present. -/
structure Receipt where
  request : Option Nat
  initialMaterials : Option Nat
  deriving Repr

def Receipt.start (r : Receipt) : Option Nat := do
  return max (← r.request) (← r.initialMaterials)

structure SupplementEvidence where
  issued : Nat
  delivered : Option Nat
  fulfilled : Option Nat
  /-- Amount of time judicially credited from delivery to receipt of the requested material. -/
  creditedDays : Option Nat
  prompt : Option Bool
  /-- Verified request under the contract, addressed to a statutory recipient. -/
  qualified : Option Bool
  deriving Repr

inductive SupplementRecord where
  | unnecessary
  | required (notices : List SupplementEvidence)
  deriving Repr

/-- Article 22(2) compliance, with the need for a request already established. -/
def supplementCompliance : SupplementRecord → Option Bool
  | .unnecessary => some true
  | .required [notice] => do
      let delivered ← notice.delivered
      let prompt ← notice.prompt
      let qualified ← notice.qualified
      if delivered < notice.issued then none else return prompt && qualified
  | .required _ => some false

/-- Article 15 credit for an established claim to deduct a completed supplementation period.
The deductible interval starts on arrival. Only days within the running determination period can
be credited here. Unresolved or nonqualifying claimed credits require review. -/
def deductionDays (start determination : Nat) (claimed : Option Bool)
    (record : SupplementRecord) : Option Nat :=
  match claimed, record with
  | some false, _ => some 0
  | some true, .required [notice] => do
      if supplementCompliance record != some true then none else
        let delivered ← notice.delivered
        let fulfilled ← notice.fulfilled
        let days ← notice.creditedDays
        if delivered ≤ fulfilled ∧ fulfilled ≤ determination ∧
            days ≤ fulfilled - max start delivered then some days else none
  | _, _ => none

inductive DeterminationRule where
  | ordinary (prompt : Option Bool)
  | complexDefault
  | agreed (start : Nat) (cutoff : Stamp)
  deriving Repr

def determinationTimeliness (cal : Calendar) (receipt : Receipt) (determination : Stamp)
    (rule : DeterminationRule) (claimed : Option Bool) (record : SupplementRecord) : Option Bool :=
  match rule with
  | .ordinary prompt => do
      let request ← receipt.request
      if determination.day < request then none else prompt
  | .complexDefault => do
      let start ← receipt.start
      let days ← deductionDays start determination.day claimed record
      onTime (periodPosition cal start (30 + days) determination)
  | .agreed start cutoff => onTime (compareCutoff start cutoff determination)

inductive PaymentRule where
  | statutory (agreement : Option Stamp)
  | agreed (cutoff : Stamp)
  deriving Repr

def paymentTimeliness (cal : Calendar) (determination : Stamp) (rule : PaymentRule)
    (payment : Stamp) : Option Bool :=
  if payment.minutes < determination.minutes then none else
    match rule with
    | .statutory (some agreement) =>
        if agreement.minutes < determination.minutes ∨ payment.minutes < agreement.minutes then none
        else onTime (periodPosition cal agreement.day 10 payment)
    | .statutory none => none
    | .agreed cutoff => some (decide (payment.minutes ≤ cutoff.minutes))

/-- Article 24 checks dispatch of the refusal letter to the insured or beneficiary and its reasons.
A known dispatch before determination has inconsistent chronology for this assessment. -/
def refusalCompliance (cal : Calendar) (determination : Stamp) (dispatch : Option Stamp)
    (reasons : Option Bool) : Option Bool :=
  if dispatch.any (fun sent => sent.minutes < determination.minutes) then none else
    let timely := onTime (dispatch.bind (periodPosition cal determination.day 3 ·))
    match reasons with
    | some false => some false
    | some true => timely
    | none => if timely == some false then some false else none

inductive DeterminedClaim where
  | covered (rule : PaymentRule) (payment : Option Stamp)
  | refused (dispatch : Option Stamp) (reasons : Option Bool)
  deriving Repr

structure ClaimDuties where
  resultNotification : Option Bool
  branchCompliance : Option Bool
  deriving DecidableEq, Repr

/-- The Article 23 notification finding is independent of payment and refusal compliance. -/
def claimDuties (cal : Calendar) (determination : Stamp) (notification : Option Bool)
    (claim : DeterminedClaim) : ClaimDuties :=
  ⟨notification, match claim with
    | .covered rule payment => payment.bind (paymentTimeliness cal determination rule)
    | .refused dispatch reasons => refusalCompliance cal determination dispatch reasons⟩

/-- Facts at the close of the Article 25 period, independent of later final determination.
`unsettled` carries the amount substantiated by existing material and the advance paid by cutoff. -/
inductive AdvanceAtCutoff where
  | amountDeterminedWithinPeriod
  | unsettled (substantiatedFen paidByCutoffFen : Nat)
  deriving Repr

inductive AdvanceStatus where
  | beforeCutoff
  | amountDeterminedWithinPeriod
  | due (remainingFen : Nat)
  | unpaidAtCutoff (remainingFen : Nat)
  | satisfied
  deriving DecidableEq, Repr

def advanceStatus (cal : Calendar) (receipt : Receipt) (asOf : Stamp)
    (facts : Option AdvanceAtCutoff) : Option AdvanceStatus := do
  let start ← receipt.start
  let position ← periodPosition cal start 60 asOf
  if position == .lt then return .beforeCutoff else
    match ← facts with
    | .amountDeterminedWithinPeriod => return .amountDeterminedWithinPeriod
    | .unsettled substantiated paid =>
        if substantiated ≤ paid then return .satisfied
        else if position == .eq then return .due (substantiated - paid)
        else return .unpaidAtCutoff (substantiated - paid)

/-- With an established final amount and actual advance, positive differences are payable.
An advance above the final amount requires separate review. -/
def finalBalance (advanceFen finalFen : Nat) : Option Nat :=
  if advanceFen ≤ finalFen then some (finalFen - advanceFen) else none

inductive AgeElection where
  | collectShortfall
  | prorateBenefit
  deriving Repr

inductive AgeAdjustment where
  | outsideScope
  | unchanged
  | collect (shortfallFen : Nat)
  | prorate (benefitFen : Rat)
  | refund (excessFen : Nat)
  deriving DecidableEq, Repr

/-- Eligibility means a verified age misstatement within the policy's true-age limits
and a premium difference attributable to that misstatement (where there is a difference).
The prorated benefit is an exact rational number of fen. Proration requires a shortfall,
which implies a positive denominator. -/
def adjustAge (eligible : Option Bool) (owedFen paidFen benefitFen : Nat)
    (election : Option AgeElection) : Option AgeAdjustment := do
  if !(← eligible) then return .outsideScope
  if paidFen < owedFen then
    match ← election with
    | .collectShortfall => return .collect (owedFen - paidFen)
    | .prorateBenefit => return .prorate ((benefitFen : Rat) * paidFen / owedFen)
  else if owedFen < paidFen then return .refund (paidFen - owedFen)
  else return .unchanged

inductive DemandEvidence where
  | established (day : Nat)
  | noDemand
  | unresolved
  deriving Repr

inductive GraceStatus where
  | outsideScope
  | within
  | expired
  deriving DecidableEq, Repr

private def expiredOnEither (demand due : Option Bool) : Option GraceStatus :=
  if demand == some true || due == some true then some .expired
  else if demand == some false && due == some false then some .within
  else none

private def afterWindow (cal : Calendar) (start days : Nat) (event : Stamp) : Option Bool :=
  (periodPosition cal start days event).map (· == .gt)

/-- The scope finding establishes installment life insurance, first premium paid, the later
installment still unpaid at the observation and no contractual displacement. A demand marked
established is a verified effective demand for this installment. Dates refer to the same installment. -/
def graceStatus (cal : Calendar) (scope : Option Bool) (demand : DemandEvidence)
    (dueDay : Option Nat) (event : Stamp) : Option GraceStatus := do
  if !(← scope) then return .outsideScope
  if dueDay.any (event.day < ·) then return .outsideScope
  let demandExpired := match demand with
    | .noDemand => some false
    | .unresolved => none
    | .established day =>
        if dueDay.any (day < ·) then none
        else if event.day < day then some false else afterWindow cal day 30 event
  expiredOnEither demandExpired (dueDay.bind fun day => afterWindow cal day 60 event)

inductive ArrearsEffect where
  | suspend
  | reduce (newSumFen : Nat)
  deriving DecidableEq, Repr

/-- Supply the established route after expiry. Reduction presupposes a verified election
by the insurer and the applicable contractual conditions and amount. -/
def arrearsEffect (status : Option GraceStatus) (originalSumFen : Nat)
    (route : Option ArrearsEffect) : Option ArrearsEffect := do
  if status != some .expired then none else
    match ← route with
    | .suspend => return .suspend
    | .reduce sum => if sum < originalSumFen then return .reduce sum else none

/-- The accident otherwise qualifies under the contract. Deduction is optional.
Amounts with arrears exceeding the benefit require further determination on the deduction branch. -/
def graceBenefit (status : Option GraceStatus) (benefitFen arrearsFen : Nat)
    (deduct : Option Bool) : Option Nat := do
  if status != some .within then none else
    if ← deduct then
      if arrearsFen ≤ benefitFen then return benefitFen - arrearsFen else none
    else return benefitFen

theorem missing_receipt (request materials : Nat) :
    (Receipt.mk none (some materials)).start = none ∧
    (Receipt.mk (some request) none).start = none := ⟨rfl, rfl⟩

theorem initial_receipt_starts (request materials : Nat) :
    (Receipt.mk (some request) (some materials)).start = some (max request materials) := rfl

theorem unclaimed_deduction (start finish : Nat) (record : SupplementRecord) :
    deductionDays start finish (some false) record = some 0 := rfl

theorem single_supplement_deduction (start finish issued delivered fulfilled days : Nat)
    (arrival : issued ≤ delivered) (provided : delivered ≤ fulfilled)
    (completed : fulfilled ≤ finish) (bounded : days ≤ fulfilled - max start delivered) :
    deductionDays start finish (some true)
      (.required [⟨issued, some delivered, some fulfilled, some days, some true, some true⟩]) =
      some days := by
  simp [deductionDays, supplementCompliance, Nat.not_lt.mpr arrival, provided,
    completed, bounded]

theorem repeated_supplement (start finish : Nat) (a b : SupplementEvidence)
    (rest : List SupplementEvidence) :
    supplementCompliance (.required (a :: b :: rest)) = some false ∧
    deductionDays start finish (some true) (.required (a :: b :: rest)) = none :=
  ⟨rfl, rfl⟩

theorem missing_delivery (start finish issued : Nat) (provided credit : Option Nat)
    (prompt qualified : Option Bool) :
    deductionDays start finish (some true)
      (.required [⟨issued, none, provided, credit, prompt, qualified⟩]) = none := rfl

theorem determination_keeps_initial_start (cal : Calendar) (r : Receipt) (event : Stamp)
    (claim : Option Bool) (record : SupplementRecord) (start days : Nat)
    (receipt : r.start = some start)
    (credited : deductionDays start event.day claim record = some days) :
    determinationTimeliness cal r event .complexDefault claim record =
      onTime (periodPosition cal start (30 + days) event) := by
  simp [determinationTimeliness, receipt, credited]

theorem ordinary_prompt (cal : Calendar) (r : Receipt) (event : Stamp) (start : Nat)
    (claim prompt : Option Bool) (record : SupplementRecord)
    (receipt : r.request = some start) (chronology : start ≤ event.day) :
    determinationTimeliness cal r event (.ordinary prompt) claim record = prompt := by
  simp [determinationTimeliness, receipt, Nat.not_lt.mpr chronology]

theorem payment_uses_agreement (cal : Calendar) (determination agreement pay : Stamp)
    (order : determination.minutes ≤ agreement.minutes) (chronology : agreement.minutes ≤ pay.minutes) :
    paymentTimeliness cal determination (.statutory (some agreement)) pay =
      onTime (periodPosition cal agreement.day 10 pay) := by
  simp [paymentTimeliness, Nat.not_lt.mpr (Nat.le_trans order chronology),
    Nat.not_lt.mpr order, Nat.not_lt.mpr chronology]

theorem no_agreement_no_default_deadline (cal : Calendar) (determination pay : Stamp) :
    paymentTimeliness cal determination (.statutory none) pay = none := by
  simp [paymentTimeliness]

theorem refusal_uses_determination (cal : Calendar) (determination dispatch : Stamp)
    (position : Ordering) (chronology : determination.minutes ≤ dispatch.minutes)
    (found : periodPosition cal determination.day 3 dispatch = some position) :
    refusalCompliance cal determination (some dispatch) (some true) =
      some (position != .gt) := by
  simp [refusalCompliance, Nat.not_lt.mpr chronology, onTime, found]

theorem refusal_requires_reasons (cal : Calendar) (determination : Stamp) (dispatch : Option Stamp)
    (chronology : ∀ sent, dispatch = some sent → determination.minutes ≤ sent.minutes) :
    refusalCompliance cal determination dispatch (some false) = some false := by
  cases dispatch with
  | none => rfl
  | some sent => simp [refusalCompliance, Nat.not_lt.mpr (chronology sent rfl)]

theorem premature_refusal_pending (cal : Calendar) (determination dispatch : Stamp)
    (reasons : Option Bool) (premature : dispatch.minutes < determination.minutes) :
    refusalCompliance cal determination (some dispatch) reasons = none := by
  simp [refusalCompliance, premature]

theorem notification_separate (cal : Calendar) (determination : Stamp) (claim : DeterminedClaim)
    (a b : Option Bool) :
    (claimDuties cal determination a claim).resultNotification = a ∧
    (claimDuties cal determination a claim).branchCompliance =
      (claimDuties cal determination b claim).branchCompliance := ⟨rfl, rfl⟩

theorem advance_before_cutoff (cal : Calendar) (r : Receipt) (event : Stamp)
    (facts : Option AdvanceAtCutoff) (start : Nat) (receipt : r.start = some start)
    (calendar : periodPosition cal start 60 event = some .lt) :
    advanceStatus cal r event facts = some .beforeCutoff := by
  simp [advanceStatus, receipt, calendar]

theorem unpaid_advance_at_and_after_cutoff (cal : Calendar) (r : Receipt)
    (atCutoff afterCutoff : Stamp) (start substantiated paid : Nat)
    (receipt : r.start = some start) (short : paid < substantiated)
    (atDate : periodPosition cal start 60 atCutoff = some .eq)
    (afterDate : periodPosition cal start 60 afterCutoff = some .gt) :
    advanceStatus cal r atCutoff (some (.unsettled substantiated paid)) =
      some (.due (substantiated - paid)) ∧
    advanceStatus cal r afterCutoff (some (.unsettled substantiated paid)) =
      some (.unpaidAtCutoff (substantiated - paid)) := by
  simp [advanceStatus, receipt, atDate, afterDate, Nat.not_le.mpr short]

theorem final_balance_conserves (advance final : Nat) (valid : advance ≤ final) :
    finalBalance advance final = some (final - advance) ∧ advance + (final - advance) = final := by
  simp [finalBalance, valid, Nat.add_sub_of_le valid]

theorem advance_above_final (advance final : Nat) (excess : final < advance) :
    finalBalance advance final = none := by
  simp [finalBalance, Nat.not_le.mpr excess]

theorem age_zero_owed (paid benefit : Nat) (election : Option AgeElection) :
    adjustAge (some true) 0 paid benefit election =
      some (if 0 < paid then .refund paid else .unchanged) := by
  cases paid <;> simp [adjustAge]

theorem age_shortfall_and_proration (owed paid benefit : Nat) (short : paid < owed) :
    adjustAge (some true) owed paid benefit (some .collectShortfall) =
      some (.collect (owed - paid)) ∧
    adjustAge (some true) owed paid benefit (some .prorateBenefit) =
      some (.prorate ((benefit : Rat) * paid / owed)) ∧
    paid + (owed - paid) = owed := by
  simp [adjustAge, short, Nat.add_sub_of_le (Nat.le_of_lt short)]

theorem prorated_benefit_bounded (owed paid benefit : Nat) (short : paid < owed) :
    0 ≤ (benefit : Rat) * paid / owed ∧ (benefit : Rat) * paid / owed ≤ (benefit : Rat) := by
  have positive : (0 : Rat) < (owed : Rat) := Rat.natCast_pos.mpr (by omega)
  constructor
  · rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr positive))
  · apply Rat.le_of_mul_le_mul_right _ positive
    rw [Rat.div_mul_cancel (Rat.ne_of_gt positive)]
    exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_of_lt short))
      Rat.natCast_nonneg

theorem age_excess_refund (owed paid benefit : Nat) (election : Option AgeElection)
    (excess : owed < paid) :
    adjustAge (some true) owed paid benefit election = some (.refund (paid - owed)) ∧
    owed + (paid - owed) = paid := by
  simp [adjustAge, Nat.not_lt.mpr (Nat.le_of_lt excess), excess,
    Nat.add_sub_of_le (Nat.le_of_lt excess)]

theorem either_grace_route_expires (cal : Calendar) (due demand : Nat) (event : Stamp)
    (order : due ≤ demand) (observed : demand ≤ event.day)
    (late : periodPosition cal demand 30 event = some .gt ∨
      periodPosition cal due 60 event = some .gt) :
    graceStatus cal (some true) (.established demand) (some due) event = some .expired := by
  have dueBefore : ¬ event.day < due := Nat.not_lt.mpr (Nat.le_trans order observed)
  rcases late with demandLate | dueLate
  · simp [graceStatus, dueBefore, Nat.not_lt.mpr observed, Nat.not_lt.mpr order,
      afterWindow, demandLate, expiredOnEither]
  · simp [graceStatus, dueBefore, Nat.not_lt.mpr observed, Nat.not_lt.mpr order,
      afterWindow, dueLate]
    simp [expiredOnEither]

theorem unresolved_demand_leaves_due_route (cal : Calendar) (due : Nat) (event : Stamp)
    (chronology : due ≤ event.day) (late : periodPosition cal due 60 event = some .gt) :
    graceStatus cal (some true) .unresolved (some due) event = some .expired := by
  simp [graceStatus, Nat.not_lt.mpr chronology, afterWindow, late, expiredOnEither]

theorem arrears_reduction_requires_lower_sum (status : Option GraceStatus) (original reduced : Nat) :
    arrearsEffect status original (some (.reduce reduced)) = some (.reduce reduced) ↔
      status = some .expired ∧ reduced < original := by
  by_cases h : status = some .expired <;> simp [arrearsEffect, h]

theorem grace_deduction_optional (benefit arrears : Nat) (valid : arrears ≤ benefit) :
    graceBenefit (some .within) benefit arrears (some false) = some benefit ∧
    graceBenefit (some .within) benefit arrears (some true) = some (benefit - arrears) ∧
    arrears + (benefit - arrears) = benefit := by
  simp [graceBenefit, valid, Nat.add_sub_of_le valid]

theorem excessive_grace_deduction (benefit arrears : Nat) (excess : benefit < arrears) :
    graceBenefit (some .within) benefit arrears (some true) = none := by
  simp [graceBenefit, Nat.not_le.mpr excess]

theorem missing_calendar_leaves_period_open (cal : Calendar) (start days : Nat) (event : Stamp)
    (missing : cal start days = none) :
    periodPosition cal start days event = none := by
  simp [periodPosition, missing]

theorem same_cutoff_is_in_time (cal : Calendar) (start days : Nat) (cutoff : Stamp)
    (certified : cal start days = some cutoff) (valid : start + days ≤ cutoff.day) :
    periodPosition cal start days cutoff = some .eq := by
  have chronology : start ≤ cutoff.day := by omega
  simp [periodPosition, compareCutoff, certified, Nat.not_lt.mpr valid,
    Nat.not_lt.mpr chronology]

theorem advance_satisfied_at_close (cal : Calendar) (r : Receipt) (event : Stamp)
    (start substantiated paid : Nat) (receipt : r.start = some start)
    (paidInFull : substantiated ≤ paid)
    (closed : periodPosition cal start 60 event = some .eq ∨
      periodPosition cal start 60 event = some .gt) :
    advanceStatus cal r event (some (.unsettled substantiated paid)) = some .satisfied := by
  rcases closed with position | position <;> simp [advanceStatus, receipt, position, paidInFull]

theorem missing_age_election (owed paid benefit : Nat) (short : paid < owed) :
    adjustAge (some true) owed paid benefit none = none := by
  simp [adjustAge, short]

theorem missing_demand_when_due_route_open (cal : Calendar) (due : Nat) (event : Stamp)
    (chronology : due ≤ event.day)
    (notLate : periodPosition cal due 60 event = some .lt ∨
      periodPosition cal due 60 event = some .eq) :
    graceStatus cal (some true) .unresolved (some due) event = none := by
  rcases notLate with position | position <;>
    simp [graceStatus, Nat.not_lt.mpr chronology, afterWindow, position, expiredOnEither]

theorem suspension_after_expiry (status : Option GraceStatus) (original : Nat) :
    arrearsEffect status original (some .suspend) = some .suspend ↔ status = some .expired := by
  by_cases h : status = some .expired <;> simp [arrearsEffect, h]

theorem cutoff_too_early (cal : Calendar) (start days : Nat) (cutoff event : Stamp)
    (given : cal start days = some cutoff) (early : cutoff.day < start + days) :
    periodPosition cal start days event = none := by
  simp [periodPosition, given, early]

theorem excessive_supplement_credit (start finish issued delivered fulfilled days : Nat)
    (excess : fulfilled - max start delivered < days) :
    deductionDays start finish (some true)
      (.required [⟨issued, some delivered, some fulfilled, some days, some true, some true⟩]) =
      none := by
  by_cases order : delivered < issued <;>
    simp [deductionDays, supplementCompliance, order, Nat.not_le.mpr excess]

theorem both_grace_routes_open (cal : Calendar) (due demand : Nat) (event : Stamp)
    (order : due ≤ demand) (observed : demand ≤ event.day)
    (byDemand : periodPosition cal demand 30 event = some .lt ∨
      periodPosition cal demand 30 event = some .eq)
    (byDue : periodPosition cal due 60 event = some .lt ∨
      periodPosition cal due 60 event = some .eq) :
    graceStatus cal (some true) (.established demand) (some due) event = some .within := by
  have dueBefore : ¬ event.day < due := Nat.not_lt.mpr (Nat.le_trans order observed)
  rcases byDemand with demandPosition | demandPosition <;>
    rcases byDue with duePosition | duePosition <;>
    simp [graceStatus, dueBefore, Nat.not_lt.mpr observed, Nat.not_lt.mpr order,
      afterWindow, expiredOnEither, demandPosition, duePosition]

theorem event_before_period_start (cal : Calendar) (start days : Nat) (event : Stamp)
    (early : event.day < start) :
    periodPosition cal start days event = none := by
  cases known : cal start days <;> simp [periodPosition, known, compareCutoff, early]

theorem inconsistent_supplement_chronology (start finish issued delivered fulfilled days : Nat)
    (inconsistent : delivered < issued ∨ fulfilled < delivered ∨ finish < fulfilled) :
    deductionDays start finish (some true)
      (.required [⟨issued, some delivered, some fulfilled, some days, some true, some true⟩]) =
      none := by
  rcases inconsistent with beforeIssue | beforeDelivery | afterDetermination
  · simp [deductionDays, supplementCompliance, beforeIssue]
  · by_cases order : delivered < issued <;>
      simp [deductionDays, supplementCompliance, order, Nat.not_le.mpr beforeDelivery]
  · by_cases order : delivered < issued <;>
      simp [deductionDays, supplementCompliance, order, Nat.not_le.mpr afterDetermination]

theorem premature_statutory_payment (cal : Calendar) (determination agreement payment : Stamp)
    (inconsistent : agreement.minutes < determination.minutes ∨ payment.minutes < agreement.minutes) :
    paymentTimeliness cal determination (.statutory (some agreement)) payment = none := by
  rcases inconsistent with earlyAgreement | earlyPayment
  · simp [paymentTimeliness, earlyAgreement]
  · simp [paymentTimeliness, earlyPayment]

theorem missing_advance_at_cutoff (cal : Calendar) (r : Receipt) (event : Stamp)
    (start : Nat) (receipt : r.start = some start)
    (closed : periodPosition cal start 60 event = some .eq ∨
      periodPosition cal start 60 event = some .gt) :
    advanceStatus cal r event none = none := by
  rcases closed with position | position <;> simp [advanceStatus, receipt, position]

theorem equal_premiums_unchanged (owed benefit : Nat) (election : Option AgeElection) :
    adjustAge (some true) owed owed benefit election = some .unchanged := by
  simp [adjustAge]

theorem zero_paid_zero_prorated_benefit (owed benefit : Nat) (positive : 0 < owed) :
    adjustAge (some true) owed 0 benefit (some .prorateBenefit) = some (.prorate 0) := by
  simp [adjustAge, positive, Rat.div_def]

theorem grace_missing_scope (cal : Calendar) (demand : DemandEvidence) (due : Option Nat)
    (event : Stamp) :
    graceStatus cal none demand due event = none := rfl

theorem grace_full_arrears_deduction (benefit : Nat) :
    graceBenefit (some .within) benefit benefit (some true) = some 0 := by
  simp [graceBenefit]

private def close (day : Nat) : Stamp := ⟨day, 17 * 60⟩

/-- Certified dates for the hypothetical cases. The relevant businesses close at 17:00.
April 4–6, 2025 is the Qingming holiday under the State Council schedule. -/
private def examplesCalendar : Calendar
  | 739257, 3 => some (close 739260)    -- Jan 6 → Jan 9, 2025
  | 739257, 30 => some (close 739287)   -- Jan 6 → Feb 5
  | 739257, 35 => some (close 739292)   -- Jan 6 → Feb 10
  | 739257, 60 => some (close 739317)   -- Jan 6 → Mar 7
  | 739261, 10 => some (close 739271)   -- Jan 10 → Jan 20
  | 739266, 30 => some (close 739296)   -- Jan 15 → Feb 14
  | 739300, 30 => some (close 739330)   -- Feb 18 → Mar 20
  | 739342, 3 => some (close 739348)    -- Apr 1 → Apr 7
  | 738942, 3 => some (close 738945)    -- Feb 26 → Feb 29, 2024
  | _, _ => none

private def januaryReceipt : Receipt := ⟨some 739256, some 739257⟩

private def januarySupplement : SupplementEvidence :=
  ⟨739259, some 739260, some 739265, some 5, some true, some true⟩

-- #1306: 35 and 36 gross days, 30 and 31 net days after a five-day credit.
example :
    determinationTimeliness examplesCalendar januaryReceipt (close 739292)
      .complexDefault (some true) (.required [januarySupplement]) = some true ∧
    determinationTimeliness examplesCalendar januaryReceipt (close 739293)
      .complexDefault (some true) (.required [januarySupplement]) = some false ∧
    determinationTimeliness examplesCalendar januaryReceipt (close 739292)
      .complexDefault (some false) (.required [januarySupplement]) = some false := by decide +kernel

example :
    determinationTimeliness examplesCalendar ⟨some 739256, none⟩ (close 739292)
      (.ordinary (some true)) none .unnecessary = some true ∧
    determinationTimeliness examplesCalendar ⟨none, none⟩ (close 739292)
      (.agreed 739256 (close 739292)) none .unnecessary = some true ∧
    deductionDays 739257 739292 (some true)
      (.required [{ januarySupplement with issued := 739256 }]) = some 5 ∧
    deductionDays 739257 739292 (some true)
      (.required [⟨739254, some 739255, some 739260, some 3, some true, some true⟩]) =
      some 3 := by decide +kernel

example :
    determinationTimeliness examplesCalendar januaryReceipt (close 739292)
      (.ordinary none) (some true) (.required [januarySupplement]) = none ∧
    supplementCompliance (.required [{ januarySupplement with prompt := some false }]) = some false ∧
    deductionDays 739257 739292 (some true) (.required [januarySupplement, januarySupplement]) = none ∧
    deductionDays 739257 739292 (some true)
      (.required [{ januarySupplement with delivered := none }]) = none ∧
    deductionDays 739257 739292 (some true)
      (.required [{ januarySupplement with creditedDays := some 6 }]) = none := by decide +kernel

-- #1307: ten days from agreement, three days from determination, with reasons.
example :
    claimDuties examplesCalendar (close 739257) (some false)
      (.covered (.statutory (some (close 739261))) (some (close 739271))) = ⟨some false, some true⟩ ∧
    paymentTimeliness examplesCalendar (close 739257) (.statutory (some (close 739261))) (close 739272) = some false ∧
    paymentTimeliness examplesCalendar (close 739257) (.statutory none) (close 739271) = none ∧
    paymentTimeliness examplesCalendar (close 739257) (.agreed (close 739272)) (close 739272) = some true ∧
    paymentTimeliness examplesCalendar (close 739257) (.agreed (close 739256)) (close 739260) = some false := by decide +kernel

example :
    refusalCompliance examplesCalendar (close 739257) (some (close 739260)) (some true) = some true ∧
    refusalCompliance examplesCalendar (close 739257) (some (close 739261)) (some true) = some false ∧
    refusalCompliance examplesCalendar (close 739257) (some (close 739260)) (some false) = some false ∧
    refusalCompliance examplesCalendar (close 739257) (some (close 739256)) (some true) = none ∧
    refusalCompliance examplesCalendar (close 739257) (some ⟨739257, 8 * 60⟩) (some true) = none := by decide +kernel

example :
    refusalCompliance examplesCalendar (close 739342) (some (close 739348)) (some true) = some true ∧
    refusalCompliance examplesCalendar (close 739342) (some ⟨739348, 17 * 60 + 1⟩) (some true) = some false ∧
    refusalCompliance examplesCalendar (close 738942) (some (close 738945)) (some true) = some true := by decide +kernel

-- #1308: day 59, the cutoff on day 60, day 61, and the final balance.
example :
    advanceStatus examplesCalendar januaryReceipt (close 739316) none = some .beforeCutoff ∧
    advanceStatus examplesCalendar januaryReceipt (close 739317) (some (.unsettled 3_000_000 0)) =
      some (.due 3_000_000) ∧
    advanceStatus examplesCalendar januaryReceipt (close 739318) (some (.unsettled 3_000_000 0)) =
      some (.unpaidAtCutoff 3_000_000) ∧
    advanceStatus examplesCalendar januaryReceipt (close 739317)
      (some (.unsettled 3_000_000 3_000_000)) = some .satisfied ∧
    advanceStatus examplesCalendar januaryReceipt (close 739317) none = none ∧
    finalBalance 3_000_000 8_000_000 = some 5_000_000 ∧
    finalBalance 8_000_001 8_000_000 = none := by decide +kernel

-- #1309: 300 yuan extra premium or a 60,000 yuan benefit, and a 100 yuan refund.
example :
    adjustAge (some true) 120_000 90_000 8_000_000 (some .collectShortfall) = some (.collect 30_000) ∧
    adjustAge (some true) 120_000 90_000 8_000_000 (some .prorateBenefit) = some (.prorate 6_000_000) ∧
    adjustAge (some true) 120_000 130_000 8_000_000 none = some (.refund 10_000) ∧
    adjustAge (some true) 3 2 1 (some .prorateBenefit) = some (.prorate (2 / 3)) ∧
    adjustAge (some true) 0 90_000 8_000_000 (some .prorateBenefit) = some (.refund 90_000) ∧
    adjustAge none 120_000 90_000 8_000_000 (some .collectShortfall) = none := by decide +kernel

-- #1310: keep the other route open in each comparison.
example :
    graceStatus examplesCalendar (some true) (.established 739266) (some 739257)
      (close 739296) = some .within ∧
    graceStatus examplesCalendar (some true) (.established 739266) (some 739257)
      (close 739297) = some .expired ∧
    graceStatus examplesCalendar (some true) (.established 739300) (some 739257)
      (close 739317) = some .within ∧
    graceStatus examplesCalendar (some true) (.established 739300) (some 739257)
      (close 739318) = some .expired ∧
    graceStatus examplesCalendar (some true) .unresolved (some 739257)
      (close 739318) = some .expired ∧
    graceStatus examplesCalendar (some false) (.established 739266) (some 739257)
      (close 739297) = some .outsideScope := by decide +kernel

example :
    arrearsEffect (some .expired) 1_000_000 (some (.reduce 700_000)) = some (.reduce 700_000) ∧
    arrearsEffect (some .expired) 1_000_000 (some .suspend) = some .suspend ∧
    arrearsEffect (some .expired) 1_000_000 (some (.reduce 1_200_000)) = none ∧
    graceBenefit (some .within) 1_000_000 60_000 (some true) = some 940_000 ∧
    graceBenefit (some .within) 1_000_000 60_000 (some false) = some 1_000_000 ∧
    graceBenefit (some .expired) 1_000_000 60_000 (some true) = none := by decide +kernel

end CnLaw.Semantics.CommercialInsurance
