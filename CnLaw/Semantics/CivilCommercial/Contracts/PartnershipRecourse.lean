import Init

/-!
《民法典》第 972、973 条（2021-01-01 起施行），见 corpus/civil_code_contracts.md。
适用民事合伙，先核实成员名册。每次按本项利润或亏损对应的口径选择权重。
只有另经确认的内部债务分担比例才能用于追偿，不能直接把利润比例代入。
-/
namespace CnLaw.Semantics.PartnershipRecourse

/-- One entry per verified partner in roster order, claimant first.
The second entry guarantees at least two partners. -/
structure Weights where
  own : Nat
  second : Nat
  rest : List Nat
  deriving Repr, DecidableEq

def Weights.total (w : Weights) := w.own + w.second + w.rest.sum

structure Shares where
  weights : Weights
  positive : 0 < weights.total
  deriving Repr

inductive Basis where
  | contract | consultation | paidIn | equal
  deriving Repr, DecidableEq

inductive Evidence where
  | agreed (w : Weights)
  | exhausted
  | missing
  deriving Repr

/-- For paid-in contributions, exhausted specifically means that the ratio
has been found impossible to establish. Missing evidence is a separate case. -/
def checked (others : Nat) (b : Basis) (w : Weights) : Option (Basis × Shares) :=
  if w.rest.length = others then
    if h : 0 < w.total then some (b, ⟨w,h⟩) else none
  else none

def equalWeights (others : Nat) : Weights := ⟨1,1,List.replicate others 1⟩

def allocate (others : Nat) (contract negotiated contributions : Evidence) :
    Option (Basis × Shares) :=
  match contract, negotiated, contributions with
  | .agreed w, _, _ => checked others .contract w
  | .exhausted, .agreed w, _ => checked others .consultation w
  | .exhausted, .exhausted, .agreed w => checked others .paidIn w
  | .exhausted, .exhausted, .exhausted =>
    some (.equal, ⟨equalWeights others, by simp [equalWeights, Weights.total]; omega⟩)
  | _, _, _ => none

theorem contract_first (n w a b) :
    allocate n (.agreed w) a b = checked n .contract w := rfl

theorem consultation_next (n w b) :
    allocate n .exhausted (.agreed w) b = checked n .consultation w := rfl

theorem paid_in_next (n w) :
    allocate n .exhausted .exhausted (.agreed w) = checked n .paidIn w := rfl

theorem equal_last (n) :
    (allocate n .exhausted .exhausted .exhausted).map
      (fun r => (r.1,r.2.weights)) = some (.equal, equalWeights n) := rfl

theorem missing_stops (n a b) :
    allocate n .missing a b = none ∧
    allocate n .exhausted .missing b = none ∧
    allocate n .exhausted .exhausted .missing = none := ⟨rfl,rfl,rfl⟩

theorem invalid_weights (n b w) (h : w.rest.length ≠ n ∨ w.total = 0) :
    checked n b w = none := by
  rcases h with h | h <;> simp [checked,h]

/-- Numerators in fen with the common denominator s.weights.total. -/
def parts (amount : Nat) (s : Shares) : List Nat :=
  (s.weights.own :: s.weights.second :: s.weights.rest).map (amount * ·)

private theorem sum_scaled (amount : Nat) (xs : List Nat) :
    (xs.map (amount * ·)).sum = amount * xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

theorem share_conservation (amount : Nat) (s : Shares) :
    (parts amount s).sum = amount * s.weights.total := by
  unfold parts
  rw [sum_scaled]
  simp [Weights.total, Nat.add_assoc]

/-- All inputs refer to one verified partnership debt. The amount is
principal paid by the claimant alone. No inference about other recoveries. -/
inductive Recourse where
  | review
  | withinShare
  | excess (numerator denominator : Nat)
  deriving DecidableEq, Repr

def recover (debt paid : Nat) (internal : Option Shares) : Recourse :=
  if paid > debt then .review else
  match internal with
  | none => .review
  | some s =>
    let d := s.weights.total
    let due := debt * s.weights.own
    if due < paid * d then .excess (paid * d - due) d else .withinShare

/-- External joint and several liability is independent of internal proof. -/
inductive DebtResult where
  | outsideScope
  | pendingScope
  | jointAndSeveral (internal : Recourse)
  deriving DecidableEq, Repr

def assessDebt (partnershipDebt : Option Bool) (debt paid : Nat)
    (internal : Option Shares) : DebtResult :=
  match partnershipDebt with
  | some true => .jointAndSeveral (recover debt paid internal)
  | some false => .outsideScope
  | none => .pendingScope

theorem external_independent (debt paid s) :
    assessDebt (some true) debt paid s = .jointAndSeveral (recover debt paid s) ∧
    assessDebt none debt paid s = .pendingScope ∧
    assessDebt (some false) debt paid s = .outsideScope := ⟨rfl,rfl,rfl⟩

theorem unknown_internal (debt paid) :
    recover debt paid none = .review := by simp [recover]

theorem inconsistent_payment (debt paid s) (h : debt < paid) :
    recover debt paid s = .review := by simp [recover,h]

theorem within_iff (debt paid : Nat) (s : Shares) (h : paid ≤ debt) :
    recover debt paid (some s) = .withinShare ↔
      paid * s.weights.total ≤ debt * s.weights.own := by
  simp [recover, Nat.not_lt.mpr h]

theorem exact_threshold (debt paid : Nat) (s : Shares) (h : paid ≤ debt)
    (eq : paid * s.weights.total = debt * s.weights.own) :
    recover debt paid (some s) = .withinShare :=
  (within_iff debt paid s h).2 (Nat.le_of_eq eq)

theorem excess_exact (debt paid : Nat) (s : Shares) (h : paid ≤ debt)
    (above : debt * s.weights.own < paid * s.weights.total) :
    ∃ delta, 0 < delta ∧ delta + debt * s.weights.own = paid * s.weights.total ∧
      recover debt paid (some s) = .excess delta s.weights.total := by
  refine ⟨paid * s.weights.total - debt * s.weights.own, by omega, by omega, ?_⟩
  simp [recover, Nat.not_lt.mpr h, above]

def threeTwo := allocate 0 .exhausted .exhausted (.agreed ⟨3,2,[]⟩)

theorem example_boundary :
    recover 1000000 600000 (threeTwo.map Prod.snd) = .withinShare ∧
    recover 1000000 600001 (threeTwo.map Prod.snd) = .excess 5 5 ∧
    recover 1000000 800000 (threeTwo.map Prod.snd) = .excess 1000000 5 ∧
    recover 1 1 (threeTwo.map Prod.snd) = .excess 2 5 := by decide

def demoOutput : IO Unit := do
  IO.println "《民法典》第972、973条：已核实内部按3:2分担，债务10000元（追偿额以分为单位，分子/分母）"
  for paid in [600000,600001,800000] do
    IO.println s!"    已清偿{paid}分 → {repr (recover 1000000 paid (threeTwo.map Prod.snd))}"

end CnLaw.Semantics.PartnershipRecourse
