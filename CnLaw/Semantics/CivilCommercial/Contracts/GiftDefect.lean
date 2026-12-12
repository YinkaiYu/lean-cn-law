import Init

/-!
《民法典》第 662 条（2021-01-01 起），corpus/civil_code_contracts.md。
仅核验赠与物瑕疵引起的金钱责任，不处理撤销。附义务限度及出卖人责任的
货币折算、可赔损失和重合部分均由外部核定，按分计算。
-/
namespace CnLaw.Semantics.GiftDefect

inductive Gift where
  | ordinary
  | burdened (limit sellerAmount : Option Nat)
  deriving Repr, DecidableEq

structure Record where
  defective : Option Bool
  concealed : Option Bool
  guaranteed : Option Bool
  causal : Option Bool
  loss : Option Nat
  deriving Repr

/-- Only the seller-equivalent monetary component is capped by the burden. -/
def seller (defective : Option Bool) (gift : Option Gift) : Option Nat :=
  match defective, gift with
  | some false, _ | _, some .ordinary => some 0
  | some true, some (.burdened (some cap) (some amount)) => some (min cap amount)
  | _, _ => none

/-- Causation ties the verified loss to at least one established ground.
Two grounds for the same loss do not create two payments. -/
def damages (r : Record) : Option Nat :=
  if r.defective = some false ∨ r.causal = some false ∨ r.loss = some 0 ∨
      (r.concealed = some false ∧ r.guaranteed = some false) then some 0
  else if r.defective = some true ∧ r.causal = some true ∧
      (r.concealed = some true ∨ r.guaranteed = some true) then r.loss
  else none

/-- Overlap is needed only for two positive components. An inconsistent
overlap never reduces a verified component. -/
def combine (a b : Nat) (overlap : Option Nat) : Option Nat :=
  match overlap with
  | some n => if n ≤ a ∧ n ≤ b then some (a + b - n) else none
  | none => if a = 0 ∨ b = 0 then some (a+b) else none

structure Result where
  sellerAmount : Option Nat
  independentLoss : Option Nat
  total : Option Nat
  deriving Repr, DecidableEq

def assess (gift : Option Gift) (r : Record) (overlap : Option Nat) : Result :=
  let a := seller r.defective gift
  let b := damages r
  ⟨a, b, do combine (← a) (← b) overlap⟩

theorem ordinary_no_seller (d) : seller d (some .ordinary) = some 0 := by
  cases d with
  | none => rfl
  | some b => cases b <;> rfl

theorem burden_limit (cap amount) :
    seller (some true) (some (.burdened (some cap) (some amount))) = some (min cap amount) ∧
    min cap amount ≤ cap ∧ min cap amount ≤ amount := ⟨rfl, by omega, by omega⟩

theorem unknown_burden (cap) :
    seller (some true) (some (.burdened cap none)) = none := by cases cap <;> rfl

theorem damages_independent (g g' r o o') :
    (assess g r o).independentLoss = (assess g' r o').independentLoss := rfl

theorem ground_suffices (c g : Option Bool) (n : Nat)
    (h : c = some true ∨ g = some true) :
    damages ⟨some true,c,g,some true,some n⟩ = some n := by
  rcases h with rfl | rfl <;> simp [damages] <;> omega

theorem missing_link (c g : Option Bool) (n : Nat)
    (h : c = some true ∨ g = some true) :
    damages ⟨some true,c,g,none,some (n+1)⟩ = none := by
  rcases h with rfl | rfl <;> simp [damages]

theorem cause_excluded (d c g n) :
    damages ⟨d,c,g,some false,n⟩ = some 0 := by simp [damages]

theorem unknown_overlap (a b : Nat) :
    combine (a+1) (b+1) none = none := by simp [combine]

theorem invalid_overlap (a b n : Nat) (h : a < n ∨ b < n) :
    combine a b (some n) = none := by
  simp [combine]
  omega

theorem net_conservation (a b n : Nat) (ha : n ≤ a) (hb : n ≤ b) :
    ∃ t, combine a b (some n) = some t ∧ t + n = a + b ∧ a ≤ t ∧ b ≤ t := by
  exact ⟨a+b-n, by simp [combine,ha,hb], by omega, by omega, by omega⟩

theorem full_overlap (a b : Nat) :
    combine a b (some (min a b)) = some (max a b) := by
  simp [combine]
  omega

def sample : Record := ⟨some true,some true,some true,some true,some 50000⟩

theorem defect_examples :
    assess (some .ordinary) sample none = ⟨some 0,some 50000,some 50000⟩ ∧
    assess (some (.burdened (some 30000) (some 40000))) sample (some 30000) =
      ⟨some 30000,some 50000,some 50000⟩ ∧
    assess (some (.burdened (some 30000) (some 40000))) sample none =
      ⟨some 30000,some 50000,none⟩ ∧
    assess (some .ordinary) {sample with concealed := some false, guaranteed := some false} none =
      ⟨some 0,some 0,some 0⟩ := by decide

def demoOutput : IO Unit := do
  IO.println s!"第662条 普通赠与另有损害事由（分）{repr (assess (some .ordinary) sample none)}"
  let g := some (Gift.burdened (some 30000) (some 40000))
  IO.println s!"附义务部分完全重合（分）{repr (assess g sample (some 30000))}"
  IO.println s!"重合范围未知（分）{repr (assess g sample none)}"

end CnLaw.Semantics.GiftDefect
