import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part001
import CnLaw.Generated.CorpusDigests
import CnLaw.Kernel.TextPosition

/-! Civil Code, Articles 557(1)(4) and 575, in force since 2021-01-01.
The inputs describe one existing monetary debt and a communicated, otherwise
valid waiver with a definite scope. All amounts are in fen. -/

namespace CnLaw.Semantics.DebtWaiver

theorem sources_exist :
    (TextPosition.ofPath? Generated.corpusDigest?
      Generated.CivilCodeContracts.sec_557 [1, 4]).isSome = true ∧
    (TextPosition.ofPath? Generated.corpusDigest?
      Generated.CivilCodeContracts.sec_575 [1]).isSome = true := by decide

/-- A finding about the debtor's right to refuse. Pending or insufficient
evidence goes to `unresolved`. The reasonable period is established externally. -/
inductive Response where
  | timelyRefusal
  | noTimelyRefusal
  | unresolved
  deriving DecidableEq, Repr

structure Balance where
  remainingFen : Nat
  releasedFen : Nat
  deriving DecidableEq, Repr

/-- A final balance for this waiver alone. Out-of-range inputs and a pending
finding require review. The result does not date the legal extinction. -/
def settle (debtFen waiverFen : Nat) (response : Response) : Option Balance :=
  if 0 < waiverFen ∧ waiverFen ≤ debtFen then
    match response with
    | .timelyRefusal => some ⟨debtFen, 0⟩
    | .noTimelyRefusal => some ⟨debtFen - waiverFen, waiverFen⟩
    | .unresolved => none
  else none

theorem settle_none_iff (debt waiver : Nat) (response : Response) :
    settle debt waiver response = none ↔
      waiver = 0 ∨ debt < waiver ∨ response = .unresolved := by
  by_cases valid : 0 < waiver ∧ waiver ≤ debt
  · have positive := valid.1
    have bounded := valid.2
    cases response <;> simp [settle, valid, Nat.ne_of_gt positive, Nat.not_lt.mpr bounded]
  · have invalid : waiver = 0 ∨ debt < waiver := by omega
    simp [settle, valid]
    rcases invalid with zero | over
    · exact Or.inl zero
    · exact Or.inr (Or.inl over)

theorem timely_refusal (debt waiver : Nat) (positive : 0 < waiver) (bounded : waiver ≤ debt) :
    settle debt waiver .timelyRefusal = some ⟨debt, 0⟩ := by
  simp [settle, positive, bounded]

theorem no_timely_refusal (debt waiver : Nat) (positive : 0 < waiver)
    (bounded : waiver ≤ debt) :
    settle debt waiver .noTimelyRefusal = some ⟨debt - waiver, waiver⟩ := by
  simp [settle, positive, bounded]

theorem balance_conserved (debt waiver : Nat) (response : Response) (balance : Balance)
    (settled : settle debt waiver response = some balance) :
    balance.remainingFen + balance.releasedFen = debt := by
  by_cases valid : 0 < waiver ∧ waiver ≤ debt
  · cases response with
    | timelyRefusal =>
      rw [timely_refusal debt waiver valid.1 valid.2] at settled
      cases settled
      rfl
    | noTimelyRefusal =>
      rw [no_timely_refusal debt waiver valid.1 valid.2] at settled
      cases settled
      exact Nat.sub_add_cancel valid.2
    | unresolved => simp [settle, valid] at settled
  · simp [settle, valid] at settled

theorem full_release_iff (debt waiver : Nat) (response : Response) :
    settle debt waiver response = some ⟨0, debt⟩ ↔
      0 < debt ∧ waiver = debt ∧ response = .noTimelyRefusal := by
  constructor
  · intro settled
    by_cases valid : 0 < waiver ∧ waiver ≤ debt
    · cases response with
      | timelyRefusal =>
        rw [timely_refusal debt waiver valid.1 valid.2] at settled
        have zero := congrArg Balance.remainingFen (Option.some.inj settled)
        change debt = 0 at zero
        omega
      | noTimelyRefusal =>
        rw [no_timely_refusal debt waiver valid.1 valid.2] at settled
        exact ⟨by omega, congrArg Balance.releasedFen (Option.some.inj settled), rfl⟩
      | unresolved => simp [settle, valid] at settled
    · simp [settle, valid] at settled
  · rintro ⟨positive, equal, rfl⟩
    subst waiver
    simpa using no_timely_refusal debt debt positive (Nat.le_refl debt)

theorem one_fen_remains (waiver : Nat) (positive : 0 < waiver) :
    settle (waiver + 1) waiver .noTimelyRefusal = some ⟨1, waiver⟩ := by
  have remaining : waiver + 1 - waiver = 1 := by omega
  rw [no_timely_refusal (waiver + 1) waiver positive (by omega), remaining]

theorem acceptance_example :
    settle 1_000_000 400_000 .timelyRefusal = some ⟨1_000_000, 0⟩ ∧
    settle 1_000_000 400_000 .noTimelyRefusal = some ⟨600_000, 400_000⟩ ∧
    settle 1_000_000 400_000 .unresolved = none ∧
    settle 1_000_000 1_000_000 .noTimelyRefusal = some ⟨0, 1_000_000⟩ := by decide

end CnLaw.Semantics.DebtWaiver
