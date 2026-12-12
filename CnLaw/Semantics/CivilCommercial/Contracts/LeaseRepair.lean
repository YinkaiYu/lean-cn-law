import Std

/-!
Civil Code Articles 712 and 713; issue #1428.
Version: adopted 2020-05-28, effective 2021-01-01.
Official source:
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html
Corpus: corpus/civil_code_contracts.md, Articles 712 and 713.

This verifies the ordinary requested-repair route for one identified repair
episode. Applicability, causal tenant fault, reasonableness of the last permitted
instant, actual performance and admissible repair expenses are established
externally. No universal number of days is supplied. Urgent repairs and other
independent contractual or statutory grounds are outside this route.

Other repair agreements are routed to their actual terms; their existence does
not identify a payer. The statutory fault exception does not cancel a voluntary
contractual assumption of liability. Repair-related interference with use is
assessed separately. A fault case's rent/term adjustment remains for legal
review: Article 713 paragraph 2 expressly addresses the repair duty.

Money is exact integer fen. A supplied amount is a verified expense of this
episode, not an unchecked invoice. Negative raw amounts are rejected; an absent
amount is not zero. All times use one verified chronological scale.
-/
namespace CnLaw.Semantics.LeaseRepair

inductive Fact where
  | established
  | refuted
  | unknown
  deriving DecidableEq, Repr

/-- Other terms are effective and applicable, but must be read separately. -/
inductive Agreement where
  | noDifferentAgreement
  | otherVerified
  | unknown
  deriving DecidableEq, Repr

structure DutyFacts where
  applicable : Fact
  repairNeeded : Fact
  tenantFaultCausedNeed : Fact
  repairAgreement : Agreement
  deriving DecidableEq, Repr

inductive DutyGap where
  | applicability
  | repairNeed
  | tenantFault
  | agreement
  deriving DecidableEq, Repr

inductive Duty where
  | lessor
  | noRepairNeed
  | statutoryFaultException
  | agreementControls
  | outsideScope
  | pending (gap : DutyGap)
  deriving DecidableEq, Repr

/-- Articles 712 and 713(2). This identifies only this statutory repair duty. -/
def repairDuty (f : DutyFacts) : Duty :=
  match f.applicable with
  | .refuted => .outsideScope
  | .unknown => .pending .applicability
  | .established =>
    match f.repairNeeded with
    | .refuted => .noRepairNeed
    | .unknown => .pending .repairNeed
    | .established =>
      match f.repairAgreement with
      | .otherVerified => .agreementControls
      | a =>
        match f.tenantFaultCausedNeed with
        | .established => .statutoryFaultException
        | .unknown => .pending .tenantFault
        | .refuted =>
          match a with
          | .noDifferentAgreement => .lessor
          | _ => .pending .agreement

inductive Request where
  | absent
  | madeAt (time : Nat)
  | unknown
  deriving DecidableEq, Repr

/-- Complete performance of this episode, or its established absence through
the observation time. An unknown record must not be treated as nonperformance. -/
inductive Performance where
  | notDoneThroughObservation
  | completedAt (time : Nat)
  | unknown
  deriving DecidableEq, Repr

structure Procedure where
  request : Request
  lastReasonableInstant : Option Nat
  observedAt : Nat
  performance : Performance
  deriving DecidableEq, Repr

inductive TimeGap where
  | request
  | reasonableDeadline
  | performance
  deriving DecidableEq, Repr

inductive TimeError where
  | evaluationAfterObservation
  | requestAfterObservation
  | deadlineNotAfterRequest
  | completionAfterObservation
  | completionBeforeRequest
  deriving DecidableEq, Repr

inductive Stage where
  | noRequest
  | beforeRequest
  | withinReasonablePeriod
  | fulfilledTimely
  | fulfilledLate
  | unfulfilledAfterPeriod
  | pending (gap : TimeGap)
  | invalid (error : TimeError)
  deriving DecidableEq, Repr

/-- The deadline is the externally confirmed LAST included instant. In the
ordinary route, the first later instant matures nonperformance. Historical
evaluation is allowed only within the record's observation horizon. -/
def stageAt (p : Procedure) (atTime : Nat) : Stage :=
  if p.observedAt < atTime then .invalid .evaluationAfterObservation
  else
    match p.request with
    | .absent => .noRequest
    | .unknown => .pending .request
    | .madeAt requested =>
      if p.observedAt < requested then .invalid .requestAfterObservation
      else if atTime < requested then .beforeRequest
      else
        match p.lastReasonableInstant with
        | none => .pending .reasonableDeadline
        | some last =>
          if last ≤ requested then .invalid .deadlineNotAfterRequest
          else
            match p.performance with
            | .notDoneThroughObservation =>
              if atTime ≤ last then .withinReasonablePeriod else .unfulfilledAfterPeriod
            | .unknown =>
              if atTime ≤ last then .withinReasonablePeriod else .pending .performance
            | .completedAt completed =>
              if p.observedAt < completed then .invalid .completionAfterObservation
              else if completed < requested then .invalid .completionBeforeRequest
              else if completed ≤ atTime then
                if completed ≤ last then .fulfilledTimely else .fulfilledLate
              else if atTime ≤ last then .withinReasonablePeriod else .unfulfilledAfterPeriod

inductive SelfRepair where
  | notUndertaken
  | undertaken (startedAt : Nat) (verifiedCostFen : Option Int)
  | unknown
  deriving DecidableEq, Repr

inductive Expense where
  | lessorPays (fen : Nat)
  | quantumPending
  | invalidNegativeAmount
  | noSelfRepair
  | selfRepairPending
  | dutyNotEstablished (duty : Duty)
  | procedureNotEstablished (stage : Stage)
  deriving DecidableEq, Repr

private def verifiedExpense (amount : Option Int) : Expense :=
  match amount with
  | none => .quantumPending
  | some fen =>
    if 0 ≤ fen then .lessorPays fen.toNat else .invalidNegativeAmount

/-- Reimbursement uses the actual START of self-repair. A later observation
of default cannot validate premature self-repair. A failure result denies no
independent emergency, contract, restitution or damages claim. -/
def selfRepairExpense (f : DutyFacts) (p : Procedure) (s : SelfRepair) : Expense :=
  let duty := repairDuty f
  if duty ≠ .lessor then .dutyNotEstablished duty
  else
    match s with
    | .notUndertaken => .noSelfRepair
    | .unknown => .selfRepairPending
    | .undertaken started amount =>
      let stage := stageAt p started
      if stage ≠ .unfulfilledAfterPeriod then .procedureNotEstablished stage
      else verifiedExpense amount

inductive ReliefGap where
  | applicability
  | causalUseImpact
  | tenantFault
  | adjustmentAgreement
  deriving DecidableEq, Repr

inductive UseRelief where
  | reduceRentOrExtendTerm
  | noCausalUseImpact
  | outsideScope
  | faultInteractionReview
  | adjustmentAgreementReview
  | pending (gap : ReliefGap)
  deriving DecidableEq, Repr

/-- The impact fact means actual repair CAUSES interference with use; it does not
mean mere delay or a bare allegation. Adjustment terms are separate from repair
allocation. No amount, duration, election or cumulative double recovery is
invented. Fault cases remain for review, not a decision against rent relief. -/
def useRelief (applicable causalUseImpact tenantFault : Fact)
    (adjustmentAgreement : Agreement) : UseRelief :=
  match applicable with
  | .refuted => .outsideScope
  | .unknown => .pending .applicability
  | .established =>
    match causalUseImpact with
    | .refuted => .noCausalUseImpact
    | .unknown => .pending .causalUseImpact
    | .established =>
      match adjustmentAgreement with
      | .otherVerified => .adjustmentAgreementReview
      | a =>
        match tenantFault with
        | .established => .faultInteractionReview
        | .unknown => .pending .tenantFault
        | .refuted =>
          match a with
          | .noDifferentAgreement => .reduceRentOrExtendTerm
          | _ => .pending .adjustmentAgreement

structure Case where
  dutyFacts : DutyFacts
  procedure : Procedure
  selfRepair : SelfRepair
  repairCausedUseImpact : Fact
  adjustmentAgreement : Agreement
  deriving DecidableEq, Repr

structure Report where
  duty : Duty
  currentStage : Stage
  expense : Expense
  relief : UseRelief
  deriving DecidableEq, Repr

def assess (c : Case) : Report :=
  { duty := repairDuty c.dutyFacts
    currentStage := stageAt c.procedure c.procedure.observedAt
    expense := selfRepairExpense c.dutyFacts c.procedure c.selfRepair
    relief := useRelief c.dutyFacts.applicable c.repairCausedUseImpact
      c.dutyFacts.tenantFaultCausedNeed c.adjustmentAgreement }

/-! Universal characterizations and defenses. -/

theorem repair_duty_iff (f : DutyFacts) :
    repairDuty f = .lessor ↔
      f.applicable = .established ∧ f.repairNeeded = .established ∧
      f.tenantFaultCausedNeed = .refuted ∧ f.repairAgreement = .noDifferentAgreement := by
  rcases f with ⟨a, n, t, g⟩
  cases a <;> cases n <;> cases t <;> cases g <;> simp [repairDuty]

theorem other_agreement_controls (fault : Fact) :
    repairDuty ⟨.established, .established, fault, .otherVerified⟩ = .agreementControls := by
  rfl

theorem fault_never_creates_default_duty (a n : Fact) (g : Agreement) :
    repairDuty ⟨a, n, .established, g⟩ ≠ .lessor := by
  cases a <;> cases n <;> cases g <;> decide

theorem missing_duty_evidence :
    repairDuty ⟨.established, .established, .refuted, .unknown⟩ = .pending .agreement ∧
    repairDuty ⟨.established, .established, .unknown, .noDifferentAgreement⟩ =
      .pending .tenantFault ∧
    repairDuty ⟨.established, .unknown, .refuted, .noDifferentAgreement⟩ =
      .pending .repairNeed := by
  decide

theorem unfulfilled_after_period (requested last atTime observed : Nat)
    (h : requested < last ∧ last < atTime ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .notDoneThroughObservation⟩ atTime =
      .unfulfilledAfterPeriod := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem within_period (requested last atTime observed : Nat)
    (h : requested ≤ atTime ∧ atTime ≤ last ∧ requested < last ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .notDoneThroughObservation⟩ atTime =
      .withinReasonablePeriod := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem cutoff_is_still_in_period (requested last observed : Nat)
    (h : requested < last ∧ last ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .notDoneThroughObservation⟩ last =
      .withinReasonablePeriod := by
  apply within_period
  omega

theorem first_instant_after_cutoff (requested last : Nat) (h : requested < last) :
    stageAt ⟨.madeAt requested, some last, last + 1, .notDoneThroughObservation⟩ (last + 1) =
      .unfulfilledAfterPeriod := by
  apply unfulfilled_after_period
  omega

theorem timely_fulfillment (requested last completed atTime observed : Nat)
    (h : requested ≤ completed ∧ completed ≤ last ∧ requested < last ∧
      completed ≤ atTime ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .completedAt completed⟩ atTime =
      .fulfilledTimely := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem late_fulfillment (requested last completed atTime observed : Nat)
    (h : requested < last ∧ last < completed ∧ completed ≤ atTime ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .completedAt completed⟩ atTime =
      .fulfilledLate := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

/-- Later completion does not rewrite the historical nonperformance at self-repair. -/
theorem later_completion_preserves_history (requested last started completed observed : Nat)
    (h : requested < last ∧ last < started ∧ started < completed ∧ completed ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .completedAt completed⟩ started =
      .unfulfilledAfterPeriod := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem missing_reasonable_deadline (requested atTime observed : Nat) (work : Performance)
    (h : requested ≤ atTime ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, none, observed, work⟩ atTime =
      .pending .reasonableDeadline := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem invalid_deadline (requested last atTime observed : Nat) (work : Performance)
    (h : last ≤ requested ∧ requested ≤ atTime ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, work⟩ atTime =
      .invalid .deadlineNotAfterRequest := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem observation_horizon (p : Procedure) (atTime : Nat) (h : p.observedAt < atTime) :
    stageAt p atTime = .invalid .evaluationAfterObservation := by
  simp [stageAt, h]

theorem future_request (requested atTime observed : Nat) (last : Option Nat) (work : Performance)
    (h : atTime ≤ observed ∧ observed < requested) :
    stageAt ⟨.madeAt requested, last, observed, work⟩ atTime =
      .invalid .requestAfterObservation := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem before_request (requested last atTime observed : Nat) (work : Performance)
    (h : atTime < requested ∧ requested ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, work⟩ atTime = .beforeRequest := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem absent_request (last : Option Nat) (atTime observed : Nat) (work : Performance)
    (h : atTime ≤ observed) :
    stageAt ⟨.absent, last, observed, work⟩ atTime = .noRequest := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem unknown_request (last : Option Nat) (atTime observed : Nat) (work : Performance)
    (h : atTime ≤ observed) :
    stageAt ⟨.unknown, last, observed, work⟩ atTime = .pending .request := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem unknown_performance_after_period (requested last atTime observed : Nat)
    (h : requested < last ∧ last < atTime ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .unknown⟩ atTime =
      .pending .performance := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem future_completion (requested last completed atTime observed : Nat)
    (h : requested < last ∧ requested ≤ atTime ∧ atTime ≤ observed ∧ observed < completed) :
    stageAt ⟨.madeAt requested, some last, observed, .completedAt completed⟩ atTime =
      .invalid .completionAfterObservation := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem completion_before_request (requested last completed atTime observed : Nat)
    (h : completed < requested ∧ requested < last ∧ requested ≤ atTime ∧ atTime ≤ observed) :
    stageAt ⟨.madeAt requested, some last, observed, .completedAt completed⟩ atTime =
      .invalid .completionBeforeRequest := by
  simp only [stageAt]
  (repeat' split) <;> simp_all <;> omega

theorem expense_requires_duty (f : DutyFacts) (p : Procedure) (s : SelfRepair)
    (h : repairDuty f ≠ .lessor) :
    selfRepairExpense f p s = .dutyNotEstablished (repairDuty f) := by
  simp [selfRepairExpense, h]

/-- Every request, deadline, performance record, repair time and amount is covered. -/
theorem notice_cannot_override_fault (p : Procedure) (s : SelfRepair) :
    selfRepairExpense ⟨.established, .established, .established, .noDifferentAgreement⟩ p s =
      .dutyNotEstablished .statutoryFaultException := by
  rfl

theorem other_agreement_does_not_identify_payer (fault : Fact) (p : Procedure) (s : SelfRepair) :
    selfRepairExpense ⟨.established, .established, fault, .otherVerified⟩ p s =
      .dutyNotEstablished .agreementControls := by
  rfl

theorem no_actual_self_repair (f : DutyFacts) (p : Procedure) (h : repairDuty f = .lessor) :
    selfRepairExpense f p .notUndertaken = .noSelfRepair ∧
    selfRepairExpense f p .unknown = .selfRepairPending := by
  simp [selfRepairExpense, h]

theorem procedure_blocks_expense (f : DutyFacts) (p : Procedure) (started : Nat)
    (amount : Option Int) (hd : repairDuty f = .lessor)
    (hp : stageAt p started ≠ .unfulfilledAfterPeriod) :
    selfRepairExpense f p (.undertaken started amount) =
      .procedureNotEstablished (stageAt p started) := by
  simp [selfRepairExpense, hd, hp]

theorem expense_exact (f : DutyFacts) (p : Procedure) (started amount : Nat)
    (hd : repairDuty f = .lessor) (hp : stageAt p started = .unfulfilledAfterPeriod) :
    selfRepairExpense f p (.undertaken started (some (Int.ofNat amount))) =
      .lessorPays amount := by
  simp [selfRepairExpense, hd, hp, verifiedExpense]


/-- Full output characterization: no amount or procedural prerequisite can be
silently supplied by the evaluator. -/
theorem lessor_expense_iff (f : DutyFacts) (p : Procedure) (s : SelfRepair) (amount : Nat) :
    selfRepairExpense f p s = .lessorPays amount ↔
      repairDuty f = .lessor ∧
        ∃ started, s = .undertaken started (some (Int.ofNat amount)) ∧
          stageAt p started = .unfulfilledAfterPeriod := by
  by_cases hd : repairDuty f = .lessor
  · cases s with
    | notUndertaken => simp [selfRepairExpense, hd]
    | unknown => simp [selfRepairExpense, hd]
    | undertaken started cost =>
      by_cases hp : stageAt p started = .unfulfilledAfterPeriod
      · cases cost with
        | none => simp [selfRepairExpense, hd, hp, verifiedExpense]
        | some value =>
          cases value <;> simp [selfRepairExpense, hd, hp, verifiedExpense, and_assoc] <;> omega
      · simp [selfRepairExpense, hd, hp]
  · simp [selfRepairExpense, hd]


theorem missing_amount_is_not_zero (f : DutyFacts) (p : Procedure) (started : Nat)
    (hd : repairDuty f = .lessor) (hp : stageAt p started = .unfulfilledAfterPeriod) :
    selfRepairExpense f p (.undertaken started none) = .quantumPending := by
  simp [selfRepairExpense, hd, hp, verifiedExpense]

theorem negative_amount_rejected (f : DutyFacts) (p : Procedure) (started : Nat) (amount : Int)
    (hd : repairDuty f = .lessor) (hp : stageAt p started = .unfulfilledAfterPeriod)
    (hn : amount < 0) :
    selfRepairExpense f p (.undertaken started (some amount)) = .invalidNegativeAmount := by
  simp [selfRepairExpense, hd, hp, verifiedExpense, show ¬ 0 ≤ amount by omega]

/-- Known zero and one fen are ordinary exact amounts, not missing evidence. -/
theorem zero_and_one_fen (f : DutyFacts) (p : Procedure) (started : Nat)
    (hd : repairDuty f = .lessor) (hp : stageAt p started = .unfulfilledAfterPeriod) :
    selfRepairExpense f p (.undertaken started (some 0)) = .lessorPays 0 ∧
    selfRepairExpense f p (.undertaken started (some 1)) = .lessorPays 1 := by
  exact ⟨expense_exact f p started 0 hd hp, expense_exact f p started 1 hd hp⟩

theorem one_fen_sensitivity (f : DutyFacts) (p : Procedure) (started amount : Nat)
    (hd : repairDuty f = .lessor) (hp : stageAt p started = .unfulfilledAfterPeriod) :
    selfRepairExpense f p (.undertaken started (some (Int.ofNat amount))) = .lessorPays amount ∧
    selfRepairExpense f p (.undertaken started (some (Int.ofNat (amount + 1)))) =
      .lessorPays (amount + 1) := by
  exact ⟨expense_exact f p started amount hd hp, expense_exact f p started (amount + 1) hd hp⟩

theorem premature_repair_not_cured_by_later_delay (f : DutyFacts)
    (requested last started observed : Nat) (amount : Option Int)
    (hd : repairDuty f = .lessor)
    (h : requested ≤ started ∧ started ≤ last ∧ requested < last ∧ last < observed) :
    selfRepairExpense f ⟨.madeAt requested, some last, observed, .notDoneThroughObservation⟩
      (.undertaken started amount) = .procedureNotEstablished .withinReasonablePeriod := by
  have hs := within_period requested last started observed
    (by omega : requested ≤ started ∧ started ≤ last ∧ requested < last ∧ started ≤ observed)
  simp [selfRepairExpense, hd, hs]

theorem relief_iff (applicable impact fault : Fact) (agreement : Agreement) :
    useRelief applicable impact fault agreement = .reduceRentOrExtendTerm ↔
      applicable = .established ∧ impact = .established ∧ fault = .refuted ∧
      agreement = .noDifferentAgreement := by
  cases applicable <;> cases impact <;> cases fault <;> cases agreement <;> simp [useRelief]

theorem fault_relief_requires_review :
    useRelief .established .established .established .noDifferentAgreement =
      .faultInteractionReview := by
  rfl

theorem impact_unknown_is_not_no_impact (fault : Fact) (agreement : Agreement) :
    useRelief .established .unknown fault agreement = .pending .causalUseImpact ∧
    useRelief .established .refuted fault agreement = .noCausalUseImpact := by
  exact ⟨rfl, rfl⟩

theorem relief_independent_of_notice_and_expense (c : Case) (p : Procedure) (s : SelfRepair) :
    (assess { c with procedure := p, selfRepair := s }).relief = (assess c).relief := by
  rfl

theorem repair_allocation_does_not_set_adjustment_terms (c : Case) (g : Agreement) :
    (assess { c with dutyFacts := { c.dutyFacts with repairAgreement := g } }).relief =
      (assess c).relief := by
  rfl

theorem expense_independent_of_use_impact (c : Case) (impact : Fact) (agreement : Agreement) :
    (assess { c with repairCausedUseImpact := impact, adjustmentAgreement := agreement }).expense =
      (assess c).expense := by
  rfl

/-- Constructive, nonempty family: every exact nonnegative cost is realizable. -/
def ordinaryCase (amount : Nat) : Case :=
  { dutyFacts := ⟨.established, .established, .refuted, .noDifferentAgreement⟩
    procedure := ⟨.madeAt 10, some 20, 30, .notDoneThroughObservation⟩
    selfRepair := .undertaken 21 (some (Int.ofNat amount))
    repairCausedUseImpact := .established
    adjustmentAgreement := .noDifferentAgreement }

theorem ordinary_family (amount : Nat) :
    (assess (ordinaryCase amount)).duty = .lessor ∧
    (assess (ordinaryCase amount)).currentStage = .unfulfilledAfterPeriod ∧
    (assess (ordinaryCase amount)).expense = .lessorPays amount ∧
    (assess (ordinaryCase amount)).relief = .reduceRentOrExtendTerm := by
  simp [assess, ordinaryCase, repairDuty, stageAt, selfRepairExpense, verifiedExpense, useRelief]

theorem nonempty_reimbursement (amount : Nat) :
    ∃ c : Case, (assess c).expense = .lessorPays amount := by
  exact ⟨ordinaryCase amount, (ordinary_family amount).2.2.1⟩

theorem acceptance_800_yuan :
    (assess (ordinaryCase (800 * 100))).expense = .lessorPays 80000 := by
  exact (ordinary_family 80000).2.2.1

theorem eligible_amount_missing_with_relief :
    let c := { ordinaryCase 80000 with selfRepair := .undertaken 21 none }
    (assess c).expense = .quantumPending ∧
    (assess c).relief = .reduceRentOrExtendTerm := by
  decide

def demoOutput : IO Unit := do
  IO.println s!"第713条 核定自行维修费用800元（分）：{repr (assess (ordinaryCase 80000))}"

end CnLaw.Semantics.LeaseRepair
