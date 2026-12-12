import Init

/-! 《民法典》第 963、964、510 条（2021-01-01 起），corpus/civil_code_contracts.md。
排除第 965 条跳单及其他特别规则。媒介分摊限两方；金额以分计。 -/
namespace CnLaw.Semantics.BrokerRemuneration

inductive FeeBasis where
  | fixed (fen : Nat)
  | unresolvedAfter510 (reasonableFen : Option Nat)
  deriving Repr

inductive Fee where
  | review
  | barred
  | assessByLabor
  | clientPays (fen : Nat)
  | equalShares (eachFen : Nat)
  | fractionalFen (totalFen : Nat)
  deriving DecidableEq, Repr

inductive Expenses where
  | review
  | brokerBears
  | noAgreedClaim
  | claimNecessary (fen : Nat)
  deriving DecidableEq, Repr

structure Result where
  fee : Fee
  costs : Expenses
  deriving DecidableEq, Repr

def allocate (mediation : Option Bool) (total : Nat) : Fee :=
  match mediation with
  | none => .review
  | some false => .clientPays total
  | some true =>
    if total % 2 = 0 then .equalShares (total / 2)
    else .fractionalFen total

private def successFee (mediation : Option Bool) (basis : Option FeeBasis) : Fee :=
  match basis with
  | none => .review
  | some (.unresolvedAfter510 none) => .assessByLabor
  | some (.unresolvedAfter510 (some n)) | some (.fixed n) => allocate mediation n

/-- Success requires causal procurement. Necessary expenses are verified sums
actually incurred and covered by the agreement, not all claimed costs. -/
def assess (success mediation : Option Bool) (basis : Option FeeBasis)
    (expenseAgreement : Option Bool) (necessaryFen : Option Nat) : Result :=
  match success with
  | none => ⟨.review, .review⟩
  | some true => ⟨successFee mediation basis, .brokerBears⟩
  | some false =>
    let costs := match expenseAgreement, necessaryFen with
      | some false, _ => Expenses.noAgreedClaim
      | some true, some n => .claimNecessary n
      | _, _ => .review
    ⟨.barred, costs⟩

theorem equal_iff (total each : Nat) :
    allocate (some true) total = .equalShares each ↔ each + each = total := by
  by_cases h : total % 2 = 0
  · simp [allocate, h]; omega
  · simp [allocate, h]; omega

theorem odd_fee_preserved (n : Nat) :
    allocate (some true) (2 * n + 1) = .fractionalFen (2 * n + 1) := by
  simp [allocate]

theorem successful_split (n : Nat) (g x) :
    assess (some true) (some true) (some (.fixed (n + n))) g x =
      ⟨.equalShares n, .brokerBears⟩ := by
  change Result.mk (allocate (some true) (n + n)) .brokerBears = _
  rw [(equal_iff _ _).mpr (show n + n = n + n from rfl)]

theorem client_only (n g x) :
    assess (some true) (some false) (some (.fixed n)) g x =
      ⟨.clientPays n, .brokerBears⟩ := rfl

theorem success_costs (m b g x) :
    (assess (some true) m b g x).costs = .brokerBears := rfl

theorem unresolved_fee (m n g x) :
    (assess (some true) m (some (.unresolvedAfter510 none)) g x).fee = .assessByLabor ∧
    (assess (some true) m (some (.unresolvedAfter510 (some n))) g x).fee = allocate m n ∧
    (assess (some true) m none g x).fee = .review := by
  exact ⟨rfl, rfl, rfl⟩

theorem failure_bars_fee (m b g x) :
    (assess (some false) m b g x).fee = .barred := rfl

theorem necessary_expense_iff (m b g x n) :
    (assess (some false) m b g x).costs = .claimNecessary n ↔
      g = some true ∧ x = some n := by
  cases g with
  | none => simp [assess]
  | some g => cases g <;> cases x <;> simp [assess]

theorem missing_expense_evidence (m b x) :
    (assess (some false) m b none x).costs = .review ∧
    (assess (some false) m b (some true) none).costs = .review ∧
    (assess (some false) m b (some false) x).costs = .noAgreedClaim := by
  exact ⟨rfl, rfl, rfl⟩

theorem unknown_success (m b g x) : assess none m b g x = ⟨.review,.review⟩ := rfl

theorem fee_examples :
    assess (some true) (some true) (some (.fixed 300000)) none none =
      ⟨.equalShares 150000, .brokerBears⟩ ∧
    assess (some true) (some true) (some (.fixed 1)) none none =
      ⟨.fractionalFen 1, .brokerBears⟩ ∧
    assess (some false) none none (some true) (some 5000) =
      ⟨.barred, .claimNecessary 5000⟩ ∧
    assess (some false) none none (some false) (some 5000) =
      ⟨.barred, .noAgreedClaim⟩ := by decide

def demoOutput : IO Unit := do
  for s in [true, false] do
    let r := assess (some s) (some true) (some (.fixed 300000)) (some true) (some 5000)
    IO.println s!"《民法典》第963、964条：促成={s}，报酬和费用（分）{repr r}"

end CnLaw.Semantics.BrokerRemuneration
