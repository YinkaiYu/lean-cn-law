import Init

/-!
《民法典》第 629 条（2021-01-01 起），corpus/civil_code_contracts.md。
已确认买卖、货物同质、数量口径一致。买受人就多交部分作整体选择。
仅计算新增价款，拒收时按外部认定的及时性核验通知。
-/
namespace CnLaw.Semantics.SaleExcess

inductive Choice where
  | accept | refuse | unknown
  deriving Repr, DecidableEq

inductive Result where
  | noExcess
  | unresolvedChoice
  | checkPrice
  | extraPrice (fen : Nat)
  | noticeDue (timely : Option Bool)
  deriving Repr, DecidableEq

def assess (agreed delivered : Nat) (unitFen : Option Nat)
    (choice : Choice) (timely : Option Bool) : Result :=
  if agreed < delivered then
    match choice with
    | .unknown => .unresolvedChoice
    | .refuse => .noticeDue timely
    | .accept =>
      match unitFen with
      | none => .checkPrice
      | some price => .extraPrice ((delivered - agreed) * price)
  else .noExcess

theorem no_excess_iff (a d u c t) :
    assess a d u c t = .noExcess ↔ d ≤ a := by
  by_cases h : a < d
  · cases c <;> cases u <;> simp [assess, h, Nat.not_le.mpr h]
  · simp [assess, h, Nat.le_of_not_gt h]

theorem accepted_price (a d price : Nat) (t) (h : a < d) :
    assess a d (some price) .accept t = .extraPrice ((d - a) * price) := by
  simp [assess, h]

theorem price_conservation (a d price : Nat) (h : a < d) :
    a * price + (d - a) * price = d * price := by
  rw [← Nat.add_mul, Nat.add_sub_of_le (Nat.le_of_lt h)]

theorem only_acceptance_charges (a d u c t amount)
    (h : assess a d u c t = .extraPrice amount) :
    a < d ∧ c = .accept ∧ ∃ price, u = some price ∧ amount = (d - a) * price := by
  by_cases hd : a < d
  · cases c <;> cases u <;> simp [assess, hd] at h ⊢
    exact h.symm
  · simp [assess, hd] at h

theorem refusal_notice_iff (a d u c t) :
    assess a d u c t = .noticeDue t ↔ a < d ∧ c = .refuse := by
  by_cases h : a < d
  · cases c <;> cases u <;> simp [assess, h]
  · simp [assess, h]

theorem unresolved_inputs (a d u t) (h : a < d) :
    assess a d u .unknown t = .unresolvedChoice ∧
    assess a d none .accept t = .checkPrice ∧
    assess a d u .refuse none = .noticeDue none := by
  simp [assess, h]

theorem excess_examples :
    assess 100 112 (some 2500) .accept none = .extraPrice 30000 ∧
    assess 100 112 (some 2500) .refuse (some false) = .noticeDue (some false) ∧
    assess 100 101 none .refuse (some true) = .noticeDue (some true) ∧
    assess 100 100 (some 2500) .accept none = .noExcess ∧
    assess 100 99 (some 2500) .accept none = .noExcess := by decide

def demoOutput : IO Unit := do
  for c in [Choice.accept, .refuse] do
    IO.println s!"《民法典》第629条：约定100件，交付112件，每件2500分，{repr c} → {repr (assess 100 112 (some 2500) c none)}"

end CnLaw.Semantics.SaleExcess
