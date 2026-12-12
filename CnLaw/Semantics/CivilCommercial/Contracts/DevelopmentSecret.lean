import Init

/-!
《民法典》第 861、510 条（2021-01-01 起），corpus/civil_code_contracts.md。
限定已完成的技术秘密成果。约定与补充确定的内容按具体行为分别输入。
仅核验使用与向第三人转让，不分配收益，不裁判后续专利效力。
-/
namespace CnLaw.Semantics.DevelopmentSecret

inductive Actor where
  | commissionedDeveloper | commissioningClient | collaborator
  deriving Repr, DecidableEq

inductive Action where
  | useResult | transferToThirdParty
  deriving Repr, DecidableEq

inductive Basis where
  | agreed | resolved510 | unresolved510 | missing
  deriving Repr, DecidableEq

inductive Outcome where
  | applyTerms | apply510 | permittedByDefault | blockedBeforeDelivery
  | outsidePatentWindow | review
  deriving Repr, DecidableEq

/-- An independent delivery screen. None means delivery evidence is missing.
Grant status concerns the same technical solution at the time of the act. -/
def deliveryBar (who : Actor) (act : Action) (delivered : Option Bool) : Option Bool :=
  match who, act with
  | .commissionedDeveloper, .transferToThirdParty => delivered.map (!·)
  | _, _ => some false

def assess (who : Actor) (act : Action) (basis : Basis)
    (patented delivered : Option Bool) : Outcome :=
  match deliveryBar who act delivered with
  | some true => .blockedBeforeDelivery
  | none => .review
  | some false =>
    match basis with
    | .agreed => .applyTerms
    | .resolved510 => .apply510
    | .missing => .review
    | .unresolved510 =>
      match patented with
      | some false => .permittedByDefault
      | some true => .outsidePatentWindow
      | none => .review

theorem default_iff (w a b p d) : assess w a b p d = .permittedByDefault ↔
    deliveryBar w a d = some false ∧ b = .unresolved510 ∧ p = some false := by
  unfold assess
  split <;> simp_all
  cases b <;> simp
  cases p with
  | none => decide
  | some p => cases p <;> decide

theorem prior_delivery_bar (b p) :
    assess .commissionedDeveloper .transferToThirdParty b p (some false) =
      .blockedBeforeDelivery := rfl

theorem delivery_pending (b p) :
    assess .commissionedDeveloper .transferToThirdParty b p none = .review := rfl

theorem use_independent (w b p d d') :
    assess w .useResult b p d = assess w .useResult b p d' := by
  cases w <;> rfl

theorem other_actors (w : Actor) (h : w ≠ .commissionedDeveloper) (a d) :
    deliveryBar w a d = some false := by
  cases w <;> first | contradiction | rfl

theorem terms_priority (w a p d) (h : deliveryBar w a d = some false) :
    assess w a .agreed p d = .applyTerms ∧
    assess w a .resolved510 p d = .apply510 ∧
    assess w a .missing p d = .review := by simp [assess,h]

theorem patent_boundary (w a d) (h : deliveryBar w a d = some false) :
    assess w a .unresolved510 (some true) d = .outsidePatentWindow ∧
    assess w a .unresolved510 none d = .review ∧
    assess w a .unresolved510 (some false) d = .permittedByDefault := by
  simp [assess,h]

theorem transfer_example :
    assess .commissionedDeveloper .transferToThirdParty .unresolved510
      (some false) (some true) = .permittedByDefault ∧
    assess .commissionedDeveloper .transferToThirdParty .unresolved510
      (some false) (some false) = .blockedBeforeDelivery ∧
    assess .commissionedDeveloper .useResult .unresolved510
      (some false) (some false) = .permittedByDefault ∧
    assess .collaborator .transferToThirdParty .unresolved510
      (some false) none = .permittedByDefault ∧
    assess .commissioningClient .useResult .unresolved510
      (some true) none = .outsidePatentWindow := by decide

def demoOutput : IO Unit := do
  for d in [some false, some true] do
    let r := assess .commissionedDeveloper .transferToThirdParty .unresolved510 (some false) d
    IO.println s!"第861条 委托开发研究开发人向第三人转让，已交付={repr d}：{repr r}"

end CnLaw.Semantics.DevelopmentSecret
