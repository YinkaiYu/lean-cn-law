import Init

/-!
《民法典》第 812、813 条（2021-01-01 起），corpus/civil_code_contracts.md。
限单段货运，适用的是约定路线还是通常路线由外部核定。
仅核验因路线偏离增加的运费能否拒付，未覆盖部分的其他抗辩另查。
-/
namespace CnLaw.Semantics.RouteFreight

inductive Route where
  | agreed | usual
  deriving Repr, DecidableEq

structure Bill where
  baseFen : Nat
  extraFreightFen : Nat
  unrelatedFen : Nat
  deriving Repr, DecidableEq

structure Assessment where
  refusable : Nat
  outsideDefense : Nat
  deriving Repr, DecidableEq

/-- Compliance is evaluated only against the established route.
The verified causal increment must be part of the extra freight. -/
def assess (route : Option Route) (compliant : Option Bool)
    (b : Bill) (causalFen : Option Nat) : Option Assessment := do
  let _ ← route
  let ok ← compliant
  if ok then
    some ⟨0, b.baseFen + b.extraFreightFen + b.unrelatedFen⟩
  else
    let n ← if b.extraFreightFen = 0 ∧ causalFen = none then some 0 else causalFen
    if n ≤ b.extraFreightFen then
      some ⟨n, b.baseFen + (b.extraFreightFen - n) + b.unrelatedFen⟩
    else none

theorem compliant_route (r b n) :
    assess (some r) (some true) b n =
      some ⟨0, b.baseFen + b.extraFreightFen + b.unrelatedFen⟩ := rfl

theorem no_extra (r ok base other) :
    assess (some r) (some ok) ⟨base,0,other⟩ none =
      some ⟨0, base + other⟩ := by cases ok <;> simp [assess]

theorem missing_route (ok b n) : assess none ok b n = none := rfl

theorem missing_compliance (r b n) : assess (some r) none b n = none := rfl

theorem missing_causation (r b) (h : 0 < b.extraFreightFen) :
    assess (some r) (some false) b none = none := by
  simp [assess, Nat.ne_of_gt h]

theorem causal_split (r b n) (h : n ≤ b.extraFreightFen) :
    assess (some r) (some false) b (some n) =
      some ⟨n, b.baseFen + (b.extraFreightFen - n) + b.unrelatedFen⟩ := by
  simp [assess,h]

theorem inconsistent_increment (r b n)
    (h : b.extraFreightFen < n) :
    assess (some r) (some false) b (some n) = none := by
  simp [assess,Nat.not_le.mpr h]

theorem cap_and_conservation (r b n a) (h : n ≤ b.extraFreightFen)
    (ha : assess (some r) (some false) b (some n) = some a) :
    a.refusable ≤ n ∧ a.refusable + a.outsideDefense =
      b.baseFen + b.extraFreightFen + b.unrelatedFen := by
  rw [causal_split r b n h] at ha
  cases ha
  dsimp
  omega

theorem bill_examples :
    assess (some .agreed) (some false) ⟨120000,30000,10000⟩ (some 30000) =
      some ⟨30000,130000⟩ ∧
    assess (some .usual) (some false) ⟨120000,30000,10000⟩ (some 0) =
      some ⟨0,160000⟩ ∧
    assess (some .usual) (some false) ⟨120000,30000,10000⟩ none = none := by
  decide

def demoOutput : IO Unit := do
  IO.println s!"第813条 路线偏离拒付范围（分）：{repr (assess (some .agreed) (some false) ⟨120000,30000,10000⟩ (some 30000))}"

end CnLaw.Semantics.RouteFreight
