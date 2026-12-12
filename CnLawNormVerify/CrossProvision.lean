import CnLawNormVerify.Pilot

/-! One cross-provision fixture, not a global Norm-to-theorem registry.
A source match and a manually reviewed proof scope are deliberately distinct. -/
namespace NormSemanticsPilot.CrossProvision

open CnLaw
open CnLaw.Semantics.CivilTimeLimits (Calendar lastDay ordinaryClaimDeadline timely_demand_restarts)

inductive Facet where
  | ordinaryThreeYearPeriod
  | knowledgeDate
  | twentyYearCeiling
  | timelyHolderDemand
  | specialLimitationRule
  | courtGrantedExtension
  | otherInterruptionGrounds
  deriving DecidableEq, Repr

structure ReviewedScope where
  anchor : Provision
  covered : List Facet
  outsideProof : List Facet

def demandScope : List ReviewedScope :=
  [⟨⟨civilCode.law, civilCode.edition, ⟨188, 0⟩, "1"⟩,
      [.ordinaryThreeYearPeriod], [.specialLimitationRule]⟩,
   ⟨⟨civilCode.law, civilCode.edition, ⟨188, 0⟩, "2"⟩,
      [.knowledgeDate, .twentyYearCeiling], [.courtGrantedExtension]⟩,
   ⟨⟨civilCode.law, civilCode.edition, ⟨195, 0⟩, "1"⟩,
      [.timelyHolderDemand], [.otherInterruptionGrounds]⟩]

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

-- These three real anchors each contribute one extracted procedural rule.
example : demandScope.map (fun s => kinds (lookup s.anchor civilCode)) =
    [some [.procedure], some [.procedure], some [.procedure]] := by decide

def outsideProof (scope : List ReviewedScope) : List Facet :=
  scope.flatMap ReviewedScope.outsideProof

example : outsideProof demandScope =
    [.specialLimitationRule, .courtGrantedExtension, .otherInterruptionGrounds] := by decide

-- An existing production theorem supplies the result. These are synthetic,
-- caller-certified last days, not a new interpretation of the legal calendar.
private def fixtureCalendar : Calendar
  | 0, .twentyYears => some 20
  | 1, .threeYears => some 10
  | 8, .threeYears => some 24
  | _, _ => none

-- A request on day 8 is timely; the restarted ordinary end (32) is capped at 20.
theorem timely_demand_respects_original_ceiling :
    ordinaryClaimDeadline fixtureCalendar 0 1 (some 8) = some 20 := by
  have h := timely_demand_restarts (cal := fixtureCalendar) (injury := 0)
    (known := 1) (demand := 8) (ceiling := 20) (original := 11) (restarted := 32)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

end NormSemanticsPilot.CrossProvision
