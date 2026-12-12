import Init

/-!
《民法典》第 829 条（2021-01-01 起），corpus/civil_code_contracts.md。
限托运人向承运人发出本条列举的指令。时间比较针对承运人交付收货人，
不得用运抵目的地的日期替代交付事实。损失金额以分计。
-/
namespace CnLaw.Semantics.ConsignorInstructions

inductive Instruction where
  | suspend | returnGoods | redirect | changeRecipient
  deriving Repr, DecidableEq

inductive Timing where
  | beforeDelivery | delivered | unresolved
  deriving Repr, DecidableEq

inductive Result where
  | reviewTiming
  | outsideArticle
  | allowed (instruction : Instruction) (compensationFen : Option Nat)
  deriving Repr, DecidableEq

structure Loss where
  amountFen : Nat
  causedByInstruction : Option Bool
  deriving Repr, DecidableEq

/-- A complete non-overlapping list of loss items. Missing evidence of
causation on a positive item leaves the exact total open. -/
def compensation : List Loss → Option Nat
  | [] => some 0
  | x :: xs => do
    let tail ← compensation xs
    if x.amountFen = 0 then some tail
    else
      let caused ← x.causedByInstruction
      some (if caused then x.amountFen + tail else tail)

def assess (t : Timing) (i : Instruction) (ledger : Option (List Loss)) : Result :=
  match t with
  | .beforeDelivery => .allowed i (ledger.bind compensation)
  | .delivered => .outsideArticle
  | .unresolved => .reviewTiming

theorem before_all_instructions (i xs) :
    assess .beforeDelivery i xs = .allowed i (xs.bind compensation) := rfl

theorem permission_iff (t i xs) :
    (∃ n, assess t i xs = .allowed i n) ↔ t = .beforeDelivery := by
  cases t <;> simp [assess]

theorem delivery_cutoff (i xs) :
    assess .delivered i xs = .outsideArticle ∧
    assess .unresolved i xs = .reviewTiming := ⟨rfl,rfl⟩

theorem missing_ledger (i) :
    assess .beforeDelivery i none = .allowed i none := rfl

theorem unrelated_excluded (n xs) :
    compensation (⟨n,some false⟩ :: xs) = compensation xs := by
  cases h : compensation xs <;> simp [compensation,h]

theorem causal_addition (n xs total) (h : compensation xs = some total) :
    compensation (⟨n,some true⟩ :: xs) = some (n + total) := by
  cases n <;> simp [compensation,h]

theorem unknown_positive_loss (n xs) :
    compensation (⟨n+1,none⟩ :: xs) = none := by
  cases h : compensation xs <;> simp [compensation,h]

theorem zero_neutral (xs) :
    compensation (⟨0,none⟩ :: xs) = compensation xs := by
  cases h : compensation xs <;> simp [compensation,h]

theorem redirect_example :
    assess .beforeDelivery .redirect (some [⟨50000,some true⟩,⟨20000,some false⟩]) =
      .allowed .redirect (some 50000) ∧
    assess .beforeDelivery .suspend (some []) = .allowed .suspend (some 0) ∧
    assess .unresolved .returnGoods none = .reviewTiming ∧
    assess .delivered .changeRecipient (some []) = .outsideArticle := by
  decide

def demoOutput : IO Unit := do
  let losses : List Loss := [⟨50000,some true⟩,⟨20000,some false⟩]
  IO.println s!"第829条 交付前改运与损失（分）：{repr (assess .beforeDelivery .redirect (some losses))}"

end CnLaw.Semantics.ConsignorInstructions
