import Init

/-!
《民法典》第 955 条、第 510 条（2021-01-01 起），corpus/civil_code_contracts.md。
以同一笔交易、相同口径的指定价、实际价与已补金额（分）为输入。
分别核验特别价格指示、价差及不利价差下买卖对委托人的效力。
-/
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

inductive Reason where
  | missing | conflicting | judgment
  deriving DecidableEq, Repr

inductive Fact (α : Type) where
  | known (value : α)
  | pending (why : Reason)
  deriving DecidableEq, Repr

structure Evidence where
  instruction : Fact Instruction
  consent : Fact Bool
  compensatedFen : Fact Nat
  bonus : Fact Bonus
  deriving Repr

inductive Gain where
  | applyBonusTerms | forPrincipal
  deriving DecidableEq, Repr

inductive PriceResult where
  | unverifiedPrices (base candidate : Fact Nat)
  | atTarget
  | adverse (gapFen : Nat) (consent : Fact Bool) (remainingFen : Fact Nat)
  | favorable (gainFen : Nat) (allocation : Fact Gain)
  deriving DecidableEq, Repr

/-- Effect on the principal under the adverse-price rule of Article 955(1). -/
inductive Effect where
  | outsideAdversePriceRule
  | consentConfirmed
  | bindsByCompensation
  | review
  deriving DecidableEq, Repr

structure Report where
  instruction : Fact Instruction
  price : PriceResult
  effect : Effect
  deriving DecidableEq, Repr

private def remaining (gap : Nat) : Fact Nat → Fact Nat
  | .known paid => .known (gap - paid)
  | .pending why => .pending why

private def allocateGain : Fact Bonus → Fact Gain
  | .known .applyTerms => .known .applyBonusTerms
  | .known .unresolvedAfter510 => .known .forPrincipal
  | .pending why => .pending why

/-- A higher candidate is favorable. For a buy, the actual price is the base. -/
private def comparePrices (base candidate : Fact Nat) (e : Evidence) : PriceResult :=
  match base, candidate with
  | .known b, .known a =>
    if a < b then .adverse (b - a) e.consent (remaining (b - a) e.compensatedFen)
    else if b < a then .favorable (a - b) (allocateGain e.bonus)
    else .atTarget
  | _, _ => .unverifiedPrices base candidate

/-- A violation, unresolved instruction or payment shortfall leaves effect for review. -/
private def assessEffect (instruction : Fact Instruction) (price : PriceResult) : Effect :=
  match instruction with
  | .pending _ | .known .violated => .review
  | .known .absent | .known .complied =>
    match price with
    | .unverifiedPrices .. => .review
    | .atTarget | .favorable .. => .outsideAdversePriceRule
    | .adverse _ (.known true) _ => .consentConfirmed
    | .adverse _ (.known false) (.known 0) => .bindsByCompensation
    | .adverse .. => .review

def assess (side : Side) (target actual : Fact Nat) (e : Evidence) : Report :=
  let price := match side with
    | .sell => comparePrices target actual e
    | .buy => comparePrices actual target e
  ⟨e.instruction, price, assessEffect e.instruction price⟩

theorem trade_symmetry (t a e) : assess .sell t a e = assess .buy a t e := rfl

theorem special_instruction (side t a c p b) :
    (assess side t a ⟨.known .violated,c,p,b⟩).instruction = .known .violated ∧
    (assess side t a ⟨.known .violated,c,p,b⟩).effect = .review := ⟨rfl,rfl⟩

theorem pending_instruction (side t a c p b why) :
    (assess side t a ⟨.pending why,c,p,b⟩).instruction = .pending why ∧
    (assess side t a ⟨.pending why,c,p,b⟩).effect = .review := ⟨rfl,rfl⟩

theorem instruction_independent_of_price (side t a i j c p b) :
    (assess side t a ⟨i,c,p,b⟩).price = (assess side t a ⟨j,c,p,b⟩).price := by
  cases side <;> rfl

theorem unverified_price (t a : Fact Nat) (why : Reason) (i c p b)
    (h : t = .pending why ∨ a = .pending why) :
    (assess .sell t a ⟨i,c,p,b⟩).price = .unverifiedPrices t a ∧
    (assess .sell t a ⟨i,c,p,b⟩).effect = .review := by
  have hp : comparePrices t a ⟨i,c,p,b⟩ = .unverifiedPrices t a := by
    rcases h with rfl | rfl
    · rfl
    · cases t <;> rfl
  simp only [assess, hp, true_and]
  cases i with
  | pending _ => rfl
  | known i => cases i <;> rfl

theorem adverse_calculation (t a p : Nat) (h : a < t) (i c b) :
    (assess .sell (.known t) (.known a) ⟨i,c,.known p,b⟩).price =
      .adverse (t - a) c (.known (t - a - p)) := by
  simp [assess, comparePrices, h, remaining]

theorem payment_threshold (t a p : Nat) (h : a < t) (i : Instruction)
    (hi : i ≠ .violated) (b) :
    (assess .sell (.known t) (.known a) ⟨.known i,.known false,.known p,b⟩).effect =
      .bindsByCompensation ↔ t - a ≤ p := by
  cases i with
  | absent | complied =>
    simp only [assess, comparePrices, h, ite_true, remaining]
    cases hg : t - a - p <;> simp [assessEffect] <;> omega
  | violated => exact False.elim (hi rfl)

theorem buy_payment_threshold (t a p : Nat) (h : t < a) (i : Instruction)
    (hi : i ≠ .violated) (b) :
    (assess .buy (.known t) (.known a) ⟨.known i,.known false,.known p,b⟩).effect =
      .bindsByCompensation ↔ a - t ≤ p := by
  rw [← trade_symmetry]
  exact payment_threshold a t p h i hi b

theorem one_fen_short (a n : Nat) (i c b) :
    (assess .sell (.known (a + n + 1)) (.known a) ⟨i,c,.known n,b⟩).price =
      .adverse (n + 1) c (.known 1) := by
  have h : a < a + n + 1 := by omega
  have g : a + n + 1 - a = n + 1 := by omega
  simp [adverse_calculation _ _ _ h, g]

/-- The measured shortfall leaves effect for review even with known absence of consent. -/
theorem shortfall_requires_review (t a p : Nat) (h : a < t) (hp : p < t - a) (i b) :
    (assess .sell (.known t) (.known a) ⟨i,.known false,.known p,b⟩).effect = .review := by
  have hn : t - a - p ≠ 0 := by omega
  simp only [assess, comparePrices, h, ite_true, remaining]
  cases i with
  | pending _ => rfl
  | known i =>
    cases i <;> cases hg : t - a - p <;> simp_all [assessEffect]

theorem consent_suffices (t a : Nat) (h : a < t) (i : Instruction)
    (hi : i ≠ .violated) (p b) :
    (assess .sell (.known t) (.known a) ⟨.known i,.known true,p,b⟩).effect =
      .consentConfirmed := by
  cases i with
  | absent | complied => simp [assess, comparePrices, h, assessEffect]
  | violated => exact False.elim (hi rfl)

theorem adverse_pending_evidence (t a : Nat) (h : a < t) (why another : Reason) (b) :
    assess .sell (.known t) (.known a)
      ⟨.known .absent,.pending why,.pending another,b⟩ =
      ⟨.known .absent,.adverse (t - a) (.pending why) (.pending another),.review⟩ ∧
    assess .sell (.known t) (.known a)
      ⟨.known .absent,.known false,.pending another,b⟩ =
      ⟨.known .absent,.adverse (t - a) (.known false) (.pending another),.review⟩ := by
  simp [assess, comparePrices, h, remaining, assessEffect]

theorem favorable_branches (t a : Nat) (h : t < a) (i c p) (why : Reason) :
    (assess .sell (.known t) (.known a) ⟨i,c,p,.known .applyTerms⟩).price =
      .favorable (a - t) (.known .applyBonusTerms) ∧
    (assess .sell (.known t) (.known a) ⟨i,c,p,.known .unresolvedAfter510⟩).price =
      .favorable (a - t) (.known .forPrincipal) ∧
    (assess .sell (.known t) (.known a) ⟨i,c,p,.pending why⟩).price =
      .favorable (a - t) (.pending why) := by
  simp [assess, comparePrices, h, Nat.not_lt_of_ge (Nat.le_of_lt h), allocateGain]

theorem at_target (side t c p b) :
    assess side (.known t) (.known t) ⟨.known .complied,c,p,b⟩ =
      ⟨.known .complied,.atTarget,.outsideAdversePriceRule⟩ := by
  cases side <;> simp [assess, comparePrices, assessEffect]

theorem price_examples :
    (assess .sell (.known 100000) (.known 90000)
      ⟨.known .absent,.known true,.pending .missing,.pending .missing⟩).effect =
      .consentConfirmed ∧
    (assess .sell (.known 100000) (.known 90000)
      ⟨.known .absent,.known false,.known 10000,.pending .missing⟩).effect =
      .bindsByCompensation ∧
    assess .buy (.known 100000) (.known 110000)
      ⟨.known .absent,.known false,.known 9900,.pending .missing⟩ =
      ⟨.known .absent,.adverse 10000 (.known false) (.known 100),.review⟩ ∧
    (assess .buy (.known 100000) (.known 90000)
      ⟨.known .absent,.pending .missing,.pending .missing,.known .unresolvedAfter510⟩).price =
      .favorable 10000 (.known .forPrincipal) := by decide

theorem simultaneous_findings_examples :
    assess .sell (.known 100000) (.known 90000)
      ⟨.known .violated,.known false,.known 9900,.pending .missing⟩ =
      ⟨.known .violated,.adverse 10000 (.known false) (.known 100),.review⟩ ∧
    assess .sell (.known 100000) (.known 90000)
      ⟨.known .violated,.known false,.known 10000,.pending .missing⟩ =
      ⟨.known .violated,.adverse 10000 (.known false) (.known 0),.review⟩ ∧
    assess .sell (.known 100000) (.known 90000)
      ⟨.pending .missing,.pending .conflicting,.pending .judgment,.pending .missing⟩ =
      ⟨.pending .missing,.adverse 10000 (.pending .conflicting) (.pending .judgment),.review⟩ := by
  decide

def demoOutput : IO Unit := do
  for p in [9900, 10000] do
    let e : Evidence := ⟨.known .absent, .known false, .known p, .pending .missing⟩
    let r := assess .buy (.known 100000) (.known 110000) e
    IO.println s!"《民法典》第955条：买入补偿{p}分，{repr r}"

end CnLaw.Semantics.CommissionPrice
