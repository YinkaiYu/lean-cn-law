import Init

/-! 《民法典》第 944 条（2021-01-01 起），corpus/civil_code_contracts.md。
只核验拒付理由、约定的逾期欠费和催告阶段。其他抗辩及程序资格另核。 -/
namespace CnLaw.Semantics.PropertyFeeCollection

inductive Ground where
  | nonReceipt | noNeed | otherOrMixed
  deriving DecidableEq, Repr

inductive Objection where
  | cannotRefuseOnThisGround | review
  deriving DecidableEq, Repr

/-- Compliance covers both the agreement and applicable regulations. -/
def objection (compliant : Option Bool) (soleGround : Option Ground) : Objection :=
  match compliant, soleGround with
  | some true, some .nonReceipt | some true, some .noNeed => .cannotRefuseOnThisGround
  | _, _ => .review

inductive Stage where
  | beforeDemand | withinReasonablePeriod | periodExpired
  deriving DecidableEq, Repr

inductive Route where
  | noCurrentArrears | demand | awaitDeadline | suitOrArbitration | review
  deriving DecidableEq, Repr

/-- Arrears are verified, overdue and in breach of contract, net of payments.
A known running or expired period presupposes a valid demand. -/
def route (arrearsFen : Option Nat) (stage : Option Stage) : Route :=
  match arrearsFen with
  | none => .review
  | some 0 => .noCurrentArrears
  | some (_ + 1) =>
    match stage with
    | none => .review
    | some .beforeDemand => .demand
    | some .withinReasonablePeriod => .awaitDeadline
    | some .periodExpired => .suitOrArbitration

inductive Utility where
  | power | water | heat | gas
  deriving DecidableEq, Repr

/-- Only discontinuation by the property service provider to collect fees. -/
def cutoffAllowed (_route : Route) (_service : Utility) : Bool := false

theorem sole_ground_iff (c g) :
    objection c g = .cannotRefuseOnThisGround ↔
      c = some true ∧ (g = some .nonReceipt ∨ g = some .noNeed) := by
  cases c with
  | none => simp [objection]
  | some c =>
    cases c <;> cases g with
    | none => decide
    | some g => cases g <;> decide

theorem missing_service (g) : objection none g = .review := rfl

theorem escalation_iff (a s) :
    route a s = .suitOrArbitration ↔
      (∃ n, a = some (n + 1)) ∧ s = some .periodExpired := by
  cases a with
  | none => simp [route]
  | some a =>
    cases a with
    | zero => simp [route]
    | succ n =>
      cases s with
      | none => simp [route]
      | some s => cases s <;> simp [route]

theorem unpaid_timeline (n : Nat) :
    route (some (n + 1)) (some .beforeDemand) = .demand ∧
    route (some (n + 1)) (some .withinReasonablePeriod) = .awaitDeadline ∧
    route (some (n + 1)) (some .periodExpired) = .suitOrArbitration ∧
    route (some (n + 1)) none = .review := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem paid_in_full (s) : route (some 0) s = .noCurrentArrears := rfl

theorem unknown_arrears (s) : route none s = .review := rfl

theorem cutoff_never_authorized (a s u) : cutoffAllowed (route a s) u = false := rfl

theorem one_fen_examples :
    route (some 1) (some .periodExpired) = .suitOrArbitration ∧
    route (some 0) (some .periodExpired) = .noCurrentArrears ∧
    objection (some true) (some .noNeed) = .cannotRefuseOnThisGround ∧
    objection (some true) (some .otherOrMixed) = .review := by decide

def demoOutput : IO Unit := do
  let r := route (some 1) (some .periodExpired)
  IO.println s!"《民法典》第944条：期限届满欠1分 {repr r}，可停水催费 {cutoffAllowed r .water}"

end CnLaw.Semantics.PropertyFeeCollection
