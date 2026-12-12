import Init

/-!
《民法典》第 921 条。限定已成立的委托关系及处理该事务的同一笔费用，
区分预付义务与垫付后的偿还。金额为分，不计算利率、期间、报酬或转委托。
-/
namespace CnLaw.Semantics.MandateAdvance

/-- Only money actually applied from prepaid funds enters this ledger.
The agent's outlay is established independently of any funding gap. -/
structure Ledger where
  expense : Nat
  prepaidApplied : Nat
  agentOutlay : Nat

inductive Interest where
  | basisPending
  | basisEstablished
  deriving Repr, DecidableEq

inductive Reimbursement where
  | noQualifyingAdvance
  | review
  | repayWithInterest (principal : Nat) (basis : Interest)
  deriving Repr, DecidableEq

def interestBasis (rateKnown periodKnown : Bool) : Interest :=
  if rateKnown && periodKnown then .basisEstablished else .basisPending

/-- Both sources must be disjoint. A residual may be funded elsewhere
and is not imputed to the agent. -/
def reimbursement (record : Option Ledger) (necessary : Option Bool)
    (rateKnown periodKnown : Bool) : Reimbursement :=
  match record with
  | none => .review
  | some l =>
    if l.expense < l.prepaidApplied + l.agentOutlay then .review
    else if l.agentOutlay = 0 then .noQualifyingAdvance
    else match necessary with
      | none => .review
      | some false => .noQualifyingAdvance
      | some true => .repayWithInterest l.agentOutlay (interestBasis rateKnown periodKnown)

structure Obligations where
  principalMustPrepay : Bool
  settlement : Reimbursement
  deriving Repr, DecidableEq

def assess (l : Option Ledger) (n : Option Bool) (r t : Bool) : Obligations :=
  ⟨true, reimbursement l n r t⟩

theorem prepayment_duty (l n r t) : (assess l n r t).principalMustPrepay = true := rfl

theorem missing_ledger (n r t) : reimbursement none n r t = .review := rfl

theorem inconsistent (l : Ledger) (n r t) (h : l.expense < l.prepaidApplied + l.agentOutlay) :
    reimbursement (some l) n r t = .review := by
  simp [reimbursement, h]

theorem no_gap_inference (e p n r t) (h : p ≤ e) :
    reimbursement (some ⟨e,p,0⟩) n r t = .noQualifyingAdvance := by
  simp [reimbursement, Nat.not_lt.mpr h]

theorem necessity_pending (l : Ledger) (r t) (h : 0 < l.agentOutlay) :
    reimbursement (some l) none r t = .review := by
  simp [reimbursement, Nat.ne_of_gt h]

theorem unnecessary (l : Ledger) (r t) (h : l.prepaidApplied + l.agentOutlay ≤ l.expense) :
    reimbursement (some l) (some false) r t = .noQualifyingAdvance := by
  simp [reimbursement, Nat.not_lt.mpr h]

theorem actual_outlay (l : Ledger) (r t)
    (h : l.prepaidApplied + l.agentOutlay ≤ l.expense) (a : 0 < l.agentOutlay) :
    reimbursement (some l) (some true) r t =
      .repayWithInterest l.agentOutlay (interestBasis r t) := by
  simp [reimbursement, Nat.not_lt.mpr h, Nat.ne_of_gt a]

theorem no_double_count (l : Ledger) (n r t principal basis)
    (h : reimbursement (some l) n r t = .repayWithInterest principal basis) :
    n = some true ∧ principal = l.agentOutlay ∧ 0 < principal ∧
      l.prepaidApplied + principal ≤ l.expense := by
  simp only [reimbursement] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · contradiction
  · contradiction
  · cases h
    exact ⟨rfl, rfl, by omega, by omega⟩

theorem missing_interest_basis (l : Ledger) (r t : Bool)
    (h : l.prepaidApplied + l.agentOutlay ≤ l.expense) (a : 0 < l.agentOutlay)
    (u : r = false ∨ t = false) :
    reimbursement (some l) (some true) r t =
      .repayWithInterest l.agentOutlay .basisPending := by
  rw [actual_outlay l r t h a]
  rcases u with rfl | rfl <;> simp [interestBasis]

theorem mandate_example :
    reimbursement (some ⟨100000,60000,40000⟩) (some true) false true =
      .repayWithInterest 40000 .basisPending ∧
    reimbursement (some ⟨100000,60000,40001⟩) (some true) true true = .review ∧
    reimbursement (some ⟨100000,60000,0⟩) (some true) true true = .noQualifyingAdvance ∧
    reimbursement (some ⟨1,0,1⟩) (some true) true true =
      .repayWithInterest 1 .basisEstablished := by
  decide

def demoOutput : IO Unit := do
  IO.println s!"第921条 垫付必要费用（分）：{repr (assess (some ⟨100000,60000,40000⟩) (some true) false true)}"

end CnLaw.Semantics.MandateAdvance
