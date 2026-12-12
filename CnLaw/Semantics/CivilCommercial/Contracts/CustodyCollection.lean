import Init

/-!
《民法典》第 899、900 条（2021-01-01 起），corpus/civil_code_contracts.md。
适用普通保管，限原物返还。排除仓储、第 901 条替代返还及保管过错判断。
第 896 条的保全、执行措施与第 903 条的留置权及另约须另核。
returnBoth 只列原物和孳息的未返数量，不判断能否立即交付。
-/
namespace CnLaw.Semantics.CustodyCollection

inductive Term where
  | noTerm | unclear | fixed | evidenceMissing
  deriving Repr, DecidableEq

inductive Request where
  | anytime | barredEarly | reviewSpecialReason | reviewEvidence
  deriving Repr, DecidableEq

/-- The second field concerns only an early request by the custodian.
A special reason removes the particular negative premise, without deciding
the enforceability of the request. -/
def collection (term : Term) (special : Option Bool) : Bool × Request :=
  (true, match term with
    | .noTerm | .unclear => .anytime
    | .fixed =>
      match special with
      | some false => .barredEarly
      | some true => .reviewSpecialReason
      | none => .reviewEvidence
    | .evidenceMissing => .reviewEvidence)

theorem depositor_anytime (term special) :
    (collection term special).1 = true := rfl

theorem unbounded_request (s) :
    collection .noTerm s = (true,.anytime) ∧
    collection .unclear s = (true,.anytime) := ⟨rfl,rfl⟩

theorem asymmetry_iff (term special) :
    collection term special = (true,.barredEarly) ↔
      term = .fixed ∧ special = some false := by
  cases term <;> cases special with
  | none => decide
  | some b => cases b <;> decide

theorem missing_term (s) :
    collection .evidenceMissing s = (true,.reviewEvidence) := rfl

theorem fixed_exceptions :
    collection .fixed (some true) = (true,.reviewSpecialReason) ∧
    collection .fixed none = (true,.reviewEvidence) := ⟨rfl,rfl⟩

def due (expired earlyCollection : Option Bool) : Option Bool :=
  if expired = some true ∨ earlyCollection = some true then some true
  else if expired = some false ∧ earlyCollection = some false then some false
  else none

theorem due_iff (e c) :
    due e c = some true ↔ e = some true ∨ c = some true := by
  simp [due]
  grind

theorem incomplete_trigger (e) (h : e ≠ some true) :
    due e none = none ∧ due none e = none := by simp [due,h]

structure Item where
  owed : Nat
  returned : Nat

/-- Count only verified returns of the same kind against that item's tally. -/
def outstanding (record : Option Item) : Option Nat := do
  let i ← record
  if i.returned ≤ i.owed then some (i.owed - i.returned) else none

inductive Restitution where
  | pendingTrigger | notYetDue | returnBoth (original fruits : Option Nat)
  deriving Repr, DecidableEq

def assess (e c : Option Bool) (goods fruits : Option Item) : Restitution :=
  match due e c with
  | some true => .returnBoth (outstanding goods) (outstanding fruits)
  | some false => .notYetDue
  | none => .pendingTrigger

theorem separate_accounts (e c g f) (h : e = some true ∨ c = some true) :
    assess e c g f = .returnBoth (outstanding g) (outstanding f) := by
  simp [assess,(due_iff e c).2 h]

theorem item_conservation (i : Item) (n) (h : outstanding (some i) = some n) :
    i.returned + n = i.owed := by
  simp [outstanding] at h
  omega

theorem invalid_count (i : Item) (h : i.owed < i.returned) :
    outstanding (some i) = none := by simp [outstanding,Nat.not_le.mpr h]

theorem return_examples :
    assess (some true) none (some ⟨10,0⟩) (some ⟨3,0⟩) = .returnBoth (some 10) (some 3) ∧
    assess (some false) (some true) (some ⟨10,8⟩) (some ⟨3,3⟩) = .returnBoth (some 2) (some 0) ∧
    assess (some true) none (some ⟨10,11⟩) (some ⟨3,1⟩) = .returnBoth none (some 2) ∧
    assess (some false) (some false) none none = .notYetDue ∧
    assess none none none none = .pendingTrigger := by decide

def demoOutput : IO Unit := do
  IO.println s!"第899条 定期无特别事由：{repr (collection .fixed (some false))}"
  IO.println s!"第900条 提前领取原物和孳息：{repr (assess none (some true) (some ⟨10,0⟩) (some ⟨3,0⟩))}"

end CnLaw.Semantics.CustodyCollection
