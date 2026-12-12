import Init

/-! 《民法典》第 955 条、第 510 条（2021-01-01 起），corpus/civil_code_contracts.md。
以同一笔交易、相同口径的指定价和实际价（分）为输入。特别指示优先核实。 -/
namespace CnLaw.Semantics.CommissionPrice

inductive Side where
  | sell | buy
  deriving DecidableEq, Repr

inductive Instruction where
  | absent | complied | violated
  deriving DecidableEq, Repr

inductive Bonus where
  | applyTerms | unresolvedAfter510
  deriving DecidableEq, Repr

structure Evidence where
  instruction : Option Instruction
  consent : Option Bool
  compensatedFen : Option Nat
  bonus : Option Bonus
  deriving Repr

inductive Outcome where
  | review
  | prohibitedByInstruction
  | atTarget
  | consentConfirmed
  | bindsByCompensation (gapFen : Nat)
  | shortfall (remainingFen : Nat)
  | applyBonusTerms (gainFen : Nat)
  | gainForPrincipal (gainFen : Nat)
  deriving DecidableEq, Repr

/-- A shortfall does not decide the transaction's validity. -/
private def adverse (gap : Nat) (e : Evidence) : Outcome :=
  match e.consent, e.compensatedFen with
  | some true, _ => .consentConfirmed
  | some false, some amount =>
    if gap ≤ amount then .bindsByCompensation gap else .shortfall (gap - amount)
  | _, _ => .review

private def comparePrices (base actual : Nat) (e : Evidence) : Outcome :=
  if actual < base then adverse (base - actual) e
  else if base < actual then
    match e.bonus with
    | some .applyTerms => .applyBonusTerms (actual - base)
    | some .unresolvedAfter510 => .gainForPrincipal (actual - base)
    | none => .review
  else .atTarget

def assess (side : Side) (target actual : Option Nat) (e : Evidence) : Outcome :=
  match e.instruction with
  | none => .review
  | some .violated => .prohibitedByInstruction
  | _ =>
    match target, actual with
    | some t, some a =>
      match side with
      | .sell => comparePrices t a e
      | .buy => comparePrices a t e
    | _, _ => .review

theorem trade_symmetry (t a e) : assess .sell t a e = assess .buy a t e := by
  obtain ⟨i,c,p,b⟩ := e
  cases i with
  | none => rfl
  | some i => cases i <;> cases t <;> cases a <;> rfl

theorem special_instruction (side t a c p b) :
    assess side t a ⟨some .violated,c,p,b⟩ = .prohibitedByInstruction := rfl

theorem missing_instruction (side t a c p b) :
    assess side t a ⟨none,c,p,b⟩ = .review := rfl

theorem missing_price (side t a c p b) (h : t = none ∨ a = none) :
    assess side t a ⟨some .absent,c,p,b⟩ = .review := by
  rcases h with rfl | rfl
  · rfl
  · cases t <;> rfl

theorem payment_threshold (t a p : Nat) (h : a < t) (b) :
    assess .sell (some t) (some a) ⟨some .absent,some false,some p,b⟩ =
      .bindsByCompensation (t - a) ↔ t - a ≤ p := by
  simp [assess, comparePrices, h, adverse]

theorem buy_payment_threshold (t a p : Nat) (h : t < a) (b) :
    assess .buy (some t) (some a) ⟨some .absent,some false,some p,b⟩ =
      .bindsByCompensation (a - t) ↔ a - t ≤ p := by
  rw [← trade_symmetry]
  exact payment_threshold a t p h b

theorem one_fen_short (a n : Nat) (b) :
    assess .sell (some (a + n + 1)) (some a)
      ⟨some .absent,some false,some n,b⟩ = .shortfall 1 := by
  have h : a < a + n + 1 := by omega
  have g : a + n + 1 - a = n + 1 := by omega
  simp [assess, comparePrices, h, adverse, g]

theorem consent_suffices (t a : Nat) (h : a < t) (p b) :
    assess .sell (some t) (some a) ⟨some .absent,some true,p,b⟩ =
      .consentConfirmed := by
  simp [assess, comparePrices, h, adverse]

theorem adverse_missing_evidence (t a : Nat) (h : a < t) (p b) :
    assess .sell (some t) (some a) ⟨some .absent,none,p,b⟩ = .review ∧
    assess .sell (some t) (some a) ⟨some .absent,some false,none,b⟩ = .review := by
  simp [assess, comparePrices, h, adverse]

theorem favorable_branches (t a : Nat) (h : t < a) (c p) :
    assess .sell (some t) (some a) ⟨some .absent,c,p,some .applyTerms⟩ =
      .applyBonusTerms (a - t) ∧
    assess .sell (some t) (some a) ⟨some .absent,c,p,some .unresolvedAfter510⟩ =
      .gainForPrincipal (a - t) ∧
    assess .sell (some t) (some a) ⟨some .absent,c,p,none⟩ = .review := by
  simp [assess, comparePrices, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

theorem price_examples :
    assess .sell (some 100000) (some 90000) ⟨some .absent,some true,none,none⟩ =
      .consentConfirmed ∧
    assess .sell (some 100000) (some 90000) ⟨some .absent,some false,some 10000,none⟩ =
      .bindsByCompensation 10000 ∧
    assess .buy (some 100000) (some 110000) ⟨some .absent,some false,some 9900,none⟩ =
      .shortfall 100 ∧
    assess .buy (some 100000) (some 90000) ⟨some .absent,none,none,some .unresolvedAfter510⟩ =
      .gainForPrincipal 10000 := by decide

def demoOutput : IO Unit := do
  for p in [9900, 10000] do
    let e : Evidence := ⟨some .absent, some false, some p, none⟩
    let r := assess .buy (some 100000) (some 110000) e
    IO.println s!"《民法典》第955条：买入补偿{p}分，{repr r}"

end CnLaw.Semantics.CommissionPrice
