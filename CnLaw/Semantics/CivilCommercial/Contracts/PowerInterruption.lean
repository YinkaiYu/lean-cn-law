import Init

/-!
《民法典》第 652、653 条（2021-01-01 起），corpus/civil_code_contracts.md。
限定已实际中断供电的计划检修和自然灾害断电。外部核定通知、抢修
是否符合适用国家规定，以及损失是否由本项义务违反所致。
-/
namespace CnLaw.Semantics.PowerInterruption

inductive Event where
  | maintenance | disaster
  deriving Repr, DecidableEq

inductive Duty where
  | priorNotice | timelyRepair
  deriving Repr, DecidableEq

structure Record where
  priorNotice : Option Bool
  timelyRepair : Option Bool
  lossFen : Option Nat
  causedByBreach : Option Bool

inductive Finding where
  | noBreach | noLoss | unrelated | liable
  | checkPerformance | checkLoss | checkCause
  deriving Repr, DecidableEq

def duty : Event → Duty
  | .maintenance => .priorNotice
  | .disaster => .timelyRepair

def performed (e : Event) (r : Record) : Option Bool :=
  match duty e with
  | .priorNotice => r.priorNotice
  | .timelyRepair => r.timelyRepair

/-- Screen for the statutory basis only. No damages amount is awarded. -/
def assess (e : Event) (r : Record) : Finding :=
  match performed e r with
  | none => .checkPerformance
  | some true => .noBreach
  | some false =>
    match r.lossFen with
    | none => .checkLoss
    | some 0 => .noLoss
    | some (_ + 1) =>
      match r.causedByBreach with
      | none => .checkCause
      | some false => .unrelated
      | some true => .liable

theorem maintenance_route (n r s l c) :
    duty .maintenance = .priorNotice ∧
    assess .maintenance ⟨n,r,l,c⟩ = assess .maintenance ⟨n,s,l,c⟩ := by
  simp [duty, assess, performed]

theorem disaster_route (n m r l c) :
    duty .disaster = .timelyRepair ∧
    assess .disaster ⟨n,r,l,c⟩ = assess .disaster ⟨m,r,l,c⟩ := by
  simp [duty, assess, performed]

theorem liability_iff (e r) :
    assess e r = .liable ↔
      performed e r = some false ∧
      (∃ n, r.lossFen = some (n + 1)) ∧ r.causedByBreach = some true := by
  cases h : performed e r with
  | none => simp [assess, h]
  | some b =>
    cases b
    · cases l : r.lossFen with
      | none => simp [assess, h, l]
      | some n =>
        cases n
        · simp [assess, h, l]
        · cases c : r.causedByBreach with
          | none => simp [assess, h, l, c]
          | some v => cases v <;> simp [assess, h, l, c]
    · simp [assess, h]

theorem same_loss_switch (e : Event) (n : Nat) :
    assess e ⟨some false, some false, some (n + 1), some true⟩ = .liable ∧
    assess e ⟨some false, some false, some (n + 1), some false⟩ = .unrelated ∧
    assess e ⟨some false, some false, some (n + 1), none⟩ = .checkCause := by
  cases e <;> exact ⟨rfl,rfl,rfl⟩

theorem unknown_performance (e r) (h : performed e r = none) :
    assess e r = .checkPerformance := by simp [assess, h]

theorem loss_boundaries (e r) (h : performed e r = some false) :
    (r.lossFen = none → assess e r = .checkLoss) ∧
    (r.lossFen = some 0 → assess e r = .noLoss) := by
  constructor <;> intro l <;> simp [assess, h, l]

theorem interruption_examples :
    assess .maintenance ⟨some false,some true,some 10000,some true⟩ = .liable ∧
    assess .disaster ⟨some false,some true,some 10000,some true⟩ = .noBreach ∧
    assess .disaster ⟨some true,some false,some 10000,some false⟩ = .unrelated ∧
    assess .disaster ⟨none,some false,some 1,some true⟩ = .liable ∧
    assess .disaster ⟨none,none,some 1,some true⟩ = .checkPerformance := by decide

def demoOutput : IO Unit := do
  for e in [Event.maintenance, .disaster] do
    for cause in [true,false] do
      let f := assess e ⟨some false,some false,some 10000,some cause⟩
      IO.println s!"《民法典》第652、653条：{repr (duty e)}，损失100元，因果关系={cause} → {repr f}"

end CnLaw.Semantics.PowerInterruption
