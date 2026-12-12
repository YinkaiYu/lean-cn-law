import Init

/-!
# Civil Code Art. 957: the commission agent's two deposit-qualification routes

Source: `corpus/civil_code_contracts.md`, Art. 957, effective 2021-01-01.
Official text: https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

第九百五十七条 行纪人按照约定买入委托物，委托人应当及时受领。经行纪人催告，委托人无正当理由拒绝受领的，行纪人依法可以提存委托物。

委托物不能卖出或者委托人撤回出卖，经行纪人催告，委托人不取回或者不处分该物的，行纪人依法可以提存委托物。

The caller establishes the commission relationship, applicable edition, same item
and assessment time. Facts are external findings, not raw allegations. A disputed
finding is `conflicting`; missing evidence and unresolved legal assessment have
different constructors. No default days or monetary threshold is introduced.

In paragraph 2, retrieval and proper disposition are alternative ways of dealing
with the item. Either completed alternative blocks this continuing qualification.
The original disjunction is quoted unchanged above; the two negative predicates
below describe the current *unhandled* item, not two cumulative performance duties.
See the bilingual mapping for the interpretive scope and nonbinding corroboration.

Only Art. 957 qualification is evaluated. Establishment, delivery, discharge,
fees, notice to creditors and the lawful deposit procedure remain separate.
-/
namespace CnLaw.Semantics.CommissionDeposit

/-- `reserved` means the evidence is available but its legal evaluation is open.
`conflicting` concerns incompatible evidence about the same proposition and time. -/
inductive Finding where
  | confirmed | refuted | missing | conflicting | reserved
  deriving DecidableEq, BEq, Repr

def negate : Finding → Finding
  | .confirmed => .refuted
  | .refuted => .confirmed
  | .missing => .missing
  | .conflicting => .conflicting
  | .reserved => .reserved

/-- An established blocker decides a conjunction. Otherwise retain the relevant
conflict, evidential gap or open evaluation, in that reporting order. -/
def both : Finding → Finding → Finding
  | .refuted, _ | _, .refuted => .refuted
  | .confirmed, b => b
  | a, .confirmed => a
  | .conflicting, _ | _, .conflicting => .conflicting
  | .missing, _ | _, .missing => .missing
  | .reserved, .reserved => .reserved

/-- A separately established alternative suffices even if the other is unknown.
The original input remains available; this is a decision, not an evidence ledger. -/
def either : Finding → Finding → Finding
  | .confirmed, _ | _, .confirmed => .confirmed
  | .refuted, b => b
  | a, .refuted => a
  | .conflicting, _ | _, .conflicting => .conflicting
  | .missing, _ | _, .missing => .missing
  | .reserved, .reserved => .reserved

structure PurchaseFacts where
  boughtAsAgreed : Finding
  /-- Effective demand by this agent for receipt of this item, antecedent to the
  assessed continuing refusal. Mere dispatch, an unrelated notice, a refusal only
  before demand, or an opportunity not yet mature is not `confirmed`. Missing
  chronology is `missing`; unresolved adequacy is `reserved`. -/
  qualifyingDemand : Finding
  /-- Current refusal, rather than a historical refusal followed by receipt. -/
  refusedReceipt : Finding
  /-- A justification must be affirmatively refuted; absence of material is not
  proof of absence. Evaluating a justification is external to this function. -/
  justifiedRefusal : Finding
  deriving DecidableEq, Repr

structure SaleFacts where
  cannotSell : Finding
  saleWithdrawn : Finding
  /-- Effective demand by this agent to take back or deal with this item, before
  the assessed continued nonperformance. Same temporal convention as above. -/
  qualifyingDemand : Finding
  takenBack : Finding
  /-- Proper disposition that actually resolves this item's handling obligation;
  a bare promise, ineffective instruction or disputed disposition is not enough. -/
  properlyDisposed : Finding
  deriving DecidableEq, Repr

def purchaseFinding (p : PurchaseFacts) : Finding :=
  both p.boughtAsAgreed (both p.qualifyingDemand
    (both p.refusedReceipt (negate p.justifiedRefusal)))

def saleFinding (s : SaleFacts) : Finding :=
  both (either s.cannotSell s.saleWithdrawn) (both s.qualifyingDemand
    (both (negate s.takenBack) (negate s.properlyDisposed)))

/-- The two statutory routes have different inputs: paragraph 2 does not acquire
paragraph 1's separate unjustified-refusal requirement. -/
inductive Case where
  | purchase (facts : PurchaseFacts)
  | sale (facts : SaleFacts)
  deriving DecidableEq, Repr

inductive Qualification where
  | mayDepositLawfully
  | conditionsNotMet
  | evidenceMissing
  | factsConflicting
  | assessmentReserved
  deriving DecidableEq, BEq, Repr

def qualification : Finding → Qualification
  | .confirmed => .mayDepositLawfully
  | .refuted => .conditionsNotMet
  | .missing => .evidenceMissing
  | .conflicting => .factsConflicting
  | .reserved => .assessmentReserved

structure Assessment where
  qualification : Qualification
  /-- `none` is unassessed, not a finding that a deposit has not occurred. -/
  depositEstablished : Option Bool
  /-- `none` is unassessed, not a finding that an obligation is still outstanding. -/
  obligationDischarged : Option Bool
  deriving DecidableEq, Repr

def assess (c : Case) : Assessment :=
  let finding := match c with
    | .purchase p => purchaseFinding p
    | .sale s => saleFinding s
  ⟨qualification finding, none, none⟩

theorem both_confirmed_iff (a b : Finding) :
    both a b = .confirmed ↔ a = .confirmed ∧ b = .confirmed := by
  cases a <;> cases b <;> decide

theorem both_refuted_iff (a b : Finding) :
    both a b = .refuted ↔ a = .refuted ∨ b = .refuted := by
  cases a <;> cases b <;> decide

theorem either_confirmed_iff (a b : Finding) :
    either a b = .confirmed ↔ a = .confirmed ∨ b = .confirmed := by
  cases a <;> cases b <;> decide

theorem negate_confirmed_iff (a : Finding) :
    negate a = .confirmed ↔ a = .refuted := by cases a <;> decide

theorem negate_refuted_iff (a : Finding) :
    negate a = .refuted ↔ a = .confirmed := by cases a <;> decide

theorem qualification_permitted_iff (a : Finding) :
    qualification a = .mayDepositLawfully ↔ a = .confirmed := by cases a <;> decide

theorem purchase_eligible_iff (p : PurchaseFacts) :
    (assess (.purchase p)).qualification = .mayDepositLawfully ↔
      p.boughtAsAgreed = .confirmed ∧ p.qualifyingDemand = .confirmed ∧
      p.refusedReceipt = .confirmed ∧ p.justifiedRefusal = .refuted := by
  simp only [assess, qualification_permitted_iff, purchaseFinding,
    both_confirmed_iff, negate_confirmed_iff]

theorem sale_eligible_iff (s : SaleFacts) :
    (assess (.sale s)).qualification = .mayDepositLawfully ↔
      (s.cannotSell = .confirmed ∨ s.saleWithdrawn = .confirmed) ∧
      s.qualifyingDemand = .confirmed ∧ s.takenBack = .refuted ∧
      s.properlyDisposed = .refuted := by
  simp only [assess, qualification_permitted_iff, saleFinding,
    both_confirmed_iff, either_confirmed_iff, negate_confirmed_iff]

theorem purchase_nonconforming (p : PurchaseFacts) :
    purchaseFinding { p with boughtAsAgreed := .refuted } = .refuted := rfl

theorem purchase_without_demand (p : PurchaseFacts) :
    purchaseFinding { p with qualifyingDemand := .refuted } = .refuted := by
  cases p.boughtAsAgreed <;> rfl

theorem purchase_no_current_refusal (p : PurchaseFacts) :
    purchaseFinding { p with refusedReceipt := .refuted } = .refuted := by
  cases p.boughtAsAgreed <;> cases p.qualifyingDemand <;> rfl

theorem purchase_justified (p : PurchaseFacts) :
    purchaseFinding { p with justifiedRefusal := .confirmed } = .refuted := by
  cases p.boughtAsAgreed <;> cases p.qualifyingDemand <;>
    cases p.refusedReceipt <;> rfl

/-- All five reason states, including legal evaluation reserved, are preserved. -/
theorem purchase_reason_status (reason : Finding) :
    purchaseFinding ⟨.confirmed, .confirmed, .confirmed, reason⟩ = negate reason := by
  cases reason <;> rfl

theorem purchase_demand_status (demand : Finding) :
    purchaseFinding ⟨.confirmed, demand, .confirmed, .refuted⟩ = demand := by
  cases demand <;> rfl

theorem sale_without_demand (s : SaleFacts) :
    saleFinding { s with qualifyingDemand := .refuted } = .refuted := by
  simp [saleFinding, both_refuted_iff]

theorem sale_taken_back (s : SaleFacts) :
    saleFinding { s with takenBack := .confirmed } = .refuted := by
  simp [saleFinding, both_refuted_iff, negate_refuted_iff]

theorem sale_properly_disposed (s : SaleFacts) :
    saleFinding { s with properlyDisposed := .confirmed } = .refuted := by
  simp [saleFinding, both_refuted_iff, negate_refuted_iff]

theorem sale_no_ground (s : SaleFacts) :
    saleFinding { s with cannotSell := .refuted, saleWithdrawn := .refuted } = .refuted := rfl

/-- Either proved sale ground suffices; both may coexist. -/
theorem sale_either_ground_suffices (other : Finding) :
    saleFinding ⟨.confirmed, other, .confirmed, .refuted, .refuted⟩ = .confirmed ∧
    saleFinding ⟨other, .confirmed, .confirmed, .refuted, .refuted⟩ = .confirmed := by
  cases other <;> decide

theorem sale_demand_status (demand : Finding) :
    saleFinding ⟨.confirmed, .refuted, demand, .refuted, .refuted⟩ = demand := by
  cases demand <;> rfl

theorem sale_unsettled_ground (ground : Finding) :
    saleFinding ⟨ground, .refuted, .confirmed, .refuted, .refuted⟩ = ground := by
  cases ground <;> rfl

theorem sale_handling_status (handled : Finding) :
    saleFinding ⟨.confirmed, .refuted, .confirmed, handled, .refuted⟩ = negate handled ∧
    saleFinding ⟨.confirmed, .refuted, .confirmed, .refuted, handled⟩ = negate handled := by
  cases handled <;> decide

theorem effects_remain_unassessed (c : Case) :
    (assess c).depositEstablished = none ∧ (assess c).obligationDischarged = none := by
  cases c <;> exact ⟨rfl, rfl⟩

def purchaseWitness : PurchaseFacts := ⟨.confirmed, .confirmed, .confirmed, .refuted⟩
def cannotSellWitness : SaleFacts := ⟨.confirmed, .refuted, .confirmed, .refuted, .refuted⟩
def withdrawnWitness : SaleFacts := ⟨.refuted, .confirmed, .confirmed, .refuted, .refuted⟩

/-- Separate inhabitants show that the eligibility and exclusion theorems are
not justified by an evaluator that rejects every input. -/
theorem all_routes_inhabited :
    (∃ p : PurchaseFacts, (assess (.purchase p)).qualification = .mayDepositLawfully) ∧
    (∃ s : SaleFacts, s.cannotSell = .confirmed ∧ s.saleWithdrawn = .refuted ∧
      (assess (.sale s)).qualification = .mayDepositLawfully) ∧
    (∃ s : SaleFacts, s.cannotSell = .refuted ∧ s.saleWithdrawn = .confirmed ∧
      (assess (.sale s)).qualification = .mayDepositLawfully) := by
  exact ⟨⟨purchaseWitness, rfl⟩, ⟨cannotSellWitness, rfl, rfl, rfl⟩,
    ⟨withdrawnWitness, rfl, rfl, rfl⟩⟩

theorem eligibility_without_effect_findings :
    ∃ c : Case, (assess c).qualification = .mayDepositLawfully ∧
      (assess c).depositEstablished = none ∧ (assess c).obligationDischarged = none := by
  exact ⟨.purchase purchaseWitness, rfl, rfl, rfl⟩

def demoOutput : IO Unit := do
  IO.println s!"《民法典》第957条 依约买入、不能卖出、撤回出卖：{repr (assess (.purchase purchaseWitness))} / {repr (assess (.sale cannotSellWitness))} / {repr (assess (.sale withdrawnWitness))}；仅核验本条资格，提存成立及债务消灭未作认定。"

end CnLaw.Semantics.CommissionDeposit
