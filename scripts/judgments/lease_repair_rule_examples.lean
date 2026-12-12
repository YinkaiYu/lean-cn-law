import CnLaw.Semantics.CivilCommercial.Contracts.LeaseRepair

/-!
Synthetic rule-acceptance fixtures for issue #1428, NOT reported judgments.
Source: Civil Code Arts. 712–713, effective 2021-01-01;
corpus/civil_code_contracts.md.
Question: who bears the verified 800-yuan expense in the ordinary requested
repair route, and which unresolved facts prevent a statutory conclusion?
-/
open CnLaw.Semantics.LeaseRepair

private def base : Case := ordinaryCase 80000
private def expected : Report :=
  ⟨.lessor, .unfulfilledAfterPeriod, .lessorPays 80000, .reduceRentOrExtendTerm⟩

private def cases : List (String × Case × Report) :=
  [
    ("verified 800 yuan", base, expected),
    ("zero fen is known", ordinaryCase 0, { expected with expense := .lessorPays 0 }),
    ("one fen exact", ordinaryCase 1, { expected with expense := .lessorPays 1 }),
    ("800 yuan plus one fen", ordinaryCase 80001, { expected with expense := .lessorPays 80001 }),
    ("unknown amount retains entitlement",
      { base with selfRepair := .undertaken 21 none },
      { expected with expense := .quantumPending }),
    ("negative amount rejected",
      { base with selfRepair := .undertaken 21 (some (-1)) },
      { expected with expense := .invalidNegativeAmount }),
    ("no actual self-repair",
      { base with selfRepair := .notUndertaken }, { expected with expense := .noSelfRepair }),
    ("self-repair evidence unknown",
      { base with selfRepair := .unknown }, { expected with expense := .selfRepairPending }),
    ("fault is not overridden by request",
      { base with dutyFacts := { base.dutyFacts with tenantFaultCausedNeed := .established } },
      { expected with duty := .statutoryFaultException
                      expense := .dutyNotEstablished .statutoryFaultException
                      relief := .faultInteractionReview }),
    ("fault evidence unknown",
      { base with dutyFacts := { base.dutyFacts with tenantFaultCausedNeed := .unknown } },
      { expected with duty := .pending .tenantFault
                      expense := .dutyNotEstablished (.pending .tenantFault)
                      relief := .pending .tenantFault }),
    ("other repair agreement requires its terms",
      { base with dutyFacts := { base.dutyFacts with repairAgreement := .otherVerified } },
      { expected with duty := .agreementControls
                      expense := .dutyNotEstablished .agreementControls }),
    ("unknown agreement is not absence",
      { base with dutyFacts := { base.dutyFacts with repairAgreement := .unknown } },
      { expected with duty := .pending .agreement
                      expense := .dutyNotEstablished (.pending .agreement) }),
    ("no repair needed",
      { base with dutyFacts := { base.dutyFacts with repairNeeded := .refuted }
                  repairCausedUseImpact := .refuted },
      { expected with duty := .noRepairNeed
                      expense := .dutyNotEstablished .noRepairNeed
                      relief := .noCausalUseImpact }),
    ("repair need unknown",
      { base with dutyFacts := { base.dutyFacts with repairNeeded := .unknown } },
      { expected with duty := .pending .repairNeed
                      expense := .dutyNotEstablished (.pending .repairNeed) }),
    ("outside verified version or lease scope",
      { base with dutyFacts := { base.dutyFacts with applicable := .refuted } },
      { expected with duty := .outsideScope
                      expense := .dutyNotEstablished .outsideScope
                      relief := .outsideScope }),
    ("applicability unknown",
      { base with dutyFacts := { base.dutyFacts with applicable := .unknown } },
      { expected with duty := .pending .applicability
                      expense := .dutyNotEstablished (.pending .applicability)
                      relief := .pending .applicability }),
    ("reasonable deadline missing",
      { base with procedure := { base.procedure with lastReasonableInstant := none } },
      { expected with currentStage := .pending .reasonableDeadline
                      expense := .procedureNotEstablished (.pending .reasonableDeadline) }),
    ("deadline is before request",
      { base with procedure := { base.procedure with lastReasonableInstant := some 9 } },
      { expected with currentStage := .invalid .deadlineNotAfterRequest
                      expense := .procedureNotEstablished (.invalid .deadlineNotAfterRequest) }),
    ("deadline equals request",
      { base with procedure := { base.procedure with lastReasonableInstant := some 10 } },
      { expected with currentStage := .invalid .deadlineNotAfterRequest
                      expense := .procedureNotEstablished (.invalid .deadlineNotAfterRequest) }),
    ("last included instant is still open",
      { base with procedure := { base.procedure with observedAt := 20 }
                  selfRepair := .undertaken 20 (some 80000) },
      { expected with currentStage := .withinReasonablePeriod
                      expense := .procedureNotEstablished .withinReasonablePeriod }),
    ("first instant after deadline",
      { base with procedure := { base.procedure with observedAt := 21 } }, expected),
    ("later default cannot validate premature self-repair",
      { base with selfRepair := .undertaken 19 (some 80000) },
      { expected with expense := .procedureNotEstablished .withinReasonablePeriod }),
    ("self-repair before request",
      { base with selfRepair := .undertaken 9 (some 80000) },
      { expected with expense := .procedureNotEstablished .beforeRequest }),
    ("no request ordinary route unestablished",
      { base with procedure := { base.procedure with request := .absent } },
      { expected with currentStage := .noRequest
                      expense := .procedureNotEstablished .noRequest }),
    ("request unknown",
      { base with procedure := { base.procedure with request := .unknown } },
      { expected with currentStage := .pending .request
                      expense := .procedureNotEstablished (.pending .request) }),
    ("timely completion at deadline",
      { base with procedure := { base.procedure with performance := .completedAt 20 } },
      { expected with currentStage := .fulfilledTimely
                      expense := .procedureNotEstablished .fulfilledTimely }),
    ("late completion before tenant starts",
      { base with procedure := { base.procedure with performance := .completedAt 21 } },
      { expected with currentStage := .fulfilledLate
                      expense := .procedureNotEstablished .fulfilledLate }),
    ("later completion preserves historical claim",
      { base with procedure := { base.procedure with performance := .completedAt 25 } },
      { expected with currentStage := .fulfilledLate }),
    ("unproven nonperformance is pending",
      { base with procedure := { base.procedure with performance := .unknown } },
      { expected with currentStage := .pending .performance
                      expense := .procedureNotEstablished (.pending .performance) }),
    ("future completion record rejected",
      { base with procedure := { base.procedure with performance := .completedAt 31 } },
      { expected with currentStage := .invalid .completionAfterObservation
                      expense := .procedureNotEstablished (.invalid .completionAfterObservation) }),
    ("completion before same-episode request rejected",
      { base with procedure := { base.procedure with performance := .completedAt 9 } },
      { expected with currentStage := .invalid .completionBeforeRequest
                      expense := .procedureNotEstablished (.invalid .completionBeforeRequest) }),
    ("future request record rejected",
      { base with procedure := { base.procedure with request := .madeAt 31 } },
      { expected with currentStage := .invalid .requestAfterObservation
                      expense := .procedureNotEstablished (.invalid .requestAfterObservation) }),
    ("future self-repair exceeds observation",
      { base with selfRepair := .undertaken 31 (some 80000) },
      { expected with expense := .procedureNotEstablished (.invalid .evaluationAfterObservation) }),
    ("no causal use interference",
      { base with repairCausedUseImpact := .refuted },
      { expected with relief := .noCausalUseImpact }),
    ("use impact evidence missing",
      { base with repairCausedUseImpact := .unknown },
      { expected with relief := .pending .causalUseImpact }),
    ("adjustment terms separately agreed",
      { base with adjustmentAgreement := .otherVerified },
      { expected with relief := .adjustmentAgreementReview }),
    ("adjustment terms unknown",
      { base with adjustmentAgreement := .unknown },
      { expected with relief := .pending .adjustmentAgreement })
  ]

def main : IO UInt32 := do
  for (label, input, result) in cases do
    let actual := assess input
    if actual != result then
      IO.eprintln s!"FAIL {label}\nexpected: {reprStr result}\nactual: {reprStr actual}"
      return 1
    IO.println s!"PASS {label}: {reprStr actual}"
  IO.println s!"Lease repair rule acceptance: {cases.length} synthetic cases passed."
  return 0
