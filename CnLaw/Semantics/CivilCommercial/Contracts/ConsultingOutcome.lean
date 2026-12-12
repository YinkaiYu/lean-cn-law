import Init

/-!
《民法典》第 885、886 条（2021-01-01 起），corpus/civil_code_contracts.md。
技术咨询或技术服务履行期间的新技术成果与正常工作费用分别核验。
合同类别、有效另约、资料来源及正常工作所需费用由外部核实。
-/
namespace CnLaw.Semantics.ConsultingOutcome

inductive Creator where
  | provider | client | joint | unknown
  deriving Repr, DecidableEq

structure Inputs where
  creator : Creator
  clientTechnicalData : Option Bool
  clientWorkingConditions : Option Bool
  providerWorkProduct : Option Bool

inductive Owner where
  | provider | client | applyTerms | jointReview | review
  deriving Repr, DecidableEq

def ownership (x : Inputs) (overrideTerms : Option Bool) : Owner :=
  match overrideTerms with
  | none => .review
  | some true => .applyTerms
  | some false =>
    match x.creator with
    | .provider =>
      if x.clientTechnicalData = some true ∧ x.clientWorkingConditions = some true then
        .provider else .review
    | .client => if x.providerWorkProduct = some true then .client else .review
    | .joint => .jointReview
    | .unknown => .review

inductive CostTerms where
  | specified | absent | unclear | unknown
  deriving Repr, DecidableEq

inductive Costs where
  | providerBears (fen : Option Nat)
  | applyTerms | outsideNormalWork | review
  deriving Repr, DecidableEq

def costs (normal : Option Bool) (terms : CostTerms) (fen : Option Nat) : Costs :=
  match normal with
  | none => .review
  | some false => .outsideNormalWork
  | some true =>
    match terms with
    | .specified => .applyTerms
    | .unknown => .review
    | .absent | .unclear => .providerBears fen

def assess (x : Inputs) (overrideTerms normal : Option Bool)
    (terms : CostTerms) (fen : Option Nat) : Owner × Costs :=
  (ownership x overrideTerms, costs normal terms fen)

theorem terms_priority (x) : ownership x (some true) = .applyTerms := rfl

theorem provider_iff (d c p) :
    ownership ⟨.provider,d,c,p⟩ (some false) = .provider ↔
      d = some true ∧ c = some true := by simp [ownership]

theorem client_iff (d c p) :
    ownership ⟨.client,d,c,p⟩ (some false) = .client ↔
      p = some true := by simp [ownership]

theorem joint_separate (d c p) :
    ownership ⟨.joint,d,c,p⟩ (some false) = .jointReview := rfl

theorem missing_evidence (d c p x) :
    ownership ⟨.provider,none,c,p⟩ (some false) = .review ∧
    ownership ⟨.provider,d,none,p⟩ (some false) = .review ∧
    ownership ⟨.client,d,c,none⟩ (some false) = .review ∧
    ownership x none = .review := by simp [ownership]

theorem cost_terms_independent (x a n t u f) :
    (assess x a n t f).1 = (assess x a n u f).1 := rfl

theorem creator_independent (x y a b n t f) :
    (assess x a n t f).2 = (assess y b n t f).2 := rfl

theorem normal_costs (f) :
    costs (some true) .absent f = .providerBears f ∧
    costs (some true) .unclear f = .providerBears f ∧
    costs (some true) .specified f = .applyTerms ∧
    costs (some true) .unknown f = .review := ⟨rfl,rfl,rfl,rfl⟩

theorem normality_boundary (t f) :
    costs none t f = .review ∧ costs (some false) t f = .outsideNormalWork := ⟨rfl,rfl⟩

theorem consulting_example :
    assess ⟨.provider,some true,some true,none⟩ (some false) (some true) .unclear
      (some 60000) = (.provider,.providerBears (some 60000)) ∧
    assess ⟨.client,none,none,some true⟩ (some false) (some true) .absent
      (some 60000) = (.client,.providerBears (some 60000)) ∧
    costs (some true) .absent none = .providerBears none ∧
    costs (some true) .absent (some 0) = .providerBears (some 0) := by decide

def demoOutput : IO Unit := do
  let r := assess ⟨.client,none,none,some true⟩ (some false) (some true) .absent (some 60000)
  IO.println s!"第885、886条 委托人利用受托人成果，正常支出600元（分）：{repr r}"

end CnLaw.Semantics.ConsultingOutcome
