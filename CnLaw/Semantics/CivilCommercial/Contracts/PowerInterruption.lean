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

inductive Reason where
  | missing | conflicting | judgment
  deriving Repr, DecidableEq

inductive Evidence (α : Type) where
  | known (value : α)
  | pending (why : Reason)
  deriving Repr, DecidableEq

structure Record where
  priorNotice : Evidence Bool
  timelyRepair : Evidence Bool
  lossFen : Evidence Nat
  causedByBreach : Evidence Bool

inductive Finding where
  | noBreach | noLoss | unrelated | liable
  | inconsistent | review
  deriving Repr, DecidableEq

/-- Each field retains its own review reason even when another fact is decisive. -/
structure Report where
  performance : Evidence Bool
  lossFen : Evidence Nat
  causedByBreach : Evidence Bool
  finding : Finding
  deriving Repr, DecidableEq

def duty : Event → Duty
  | .maintenance => .priorNotice
  | .disaster => .timelyRepair

def performed (e : Event) (r : Record) : Evidence Bool :=
  match duty e with
  | .priorNotice => r.priorNotice
  | .timelyRepair => r.timelyRepair

/-- Causation means that this particular breach caused a positive loss.
Keep conflicting facts for review instead of reporting a definitive negative. -/
def screen (p : Evidence Bool) (l : Evidence Nat) (c : Evidence Bool) : Finding :=
  if c = .known true ∧ (p = .known true ∨ l = .known 0) then .inconsistent
  else match p with
  | .pending _ => .review
  | .known true => .noBreach
  | .known false =>
    match l with
    | .pending _ => .review
    | .known 0 => .noLoss
    | .known (_ + 1) =>
      match c with
      | .pending _ => .review
      | .known false => .unrelated
      | .known true => .liable

/-- Screen for the statutory basis only. No damages amount is awarded. -/
def assess (e : Event) (r : Record) : Report :=
  let p := performed e r
  ⟨p, r.lossFen, r.causedByBreach, screen p r.lossFen r.causedByBreach⟩

theorem maintenance_route (n r s l c) :
    duty .maintenance = .priorNotice ∧
    assess .maintenance ⟨n,r,l,c⟩ = assess .maintenance ⟨n,s,l,c⟩ := ⟨rfl,rfl⟩

theorem disaster_route (n m r l c) :
    duty .disaster = .timelyRepair ∧
    assess .disaster ⟨n,r,l,c⟩ = assess .disaster ⟨m,r,l,c⟩ := ⟨rfl,rfl⟩

theorem liability_iff (e r) :
    (assess e r).finding = .liable ↔
      performed e r = .known false ∧
      (∃ n, r.lossFen = .known (n + 1)) ∧ r.causedByBreach = .known true := by
  simp only [assess, screen]
  grind

theorem inconsistent_iff (e r) :
    (assess e r).finding = .inconsistent ↔
      r.causedByBreach = .known true ∧
      (performed e r = .known true ∨ r.lossFen = .known 0) := by
  simp only [assess, screen]
  grind

theorem evidence_preserved (e r) :
    (assess e r).performance = performed e r ∧
    (assess e r).lossFen = r.lossFen ∧
    (assess e r).causedByBreach = r.causedByBreach := ⟨rfl,rfl,rfl⟩

theorem same_loss_switch (e : Event) (n : Nat) :
    (assess e ⟨.known false,.known false,.known (n + 1),.known true⟩).finding = .liable ∧
    (assess e ⟨.known false,.known false,.known (n + 1),.known false⟩).finding = .unrelated ∧
    (assess e ⟨.known false,.known false,.known (n + 1),.pending .missing⟩).finding = .review := by
  cases e <;> exact ⟨rfl,rfl,rfl⟩

theorem simultaneous_review (e r a b c) (h : performed e r = .pending a)
    (hl : r.lossFen = .pending b) (hc : r.causedByBreach = .pending c) :
    assess e r = ⟨.pending a,.pending b,.pending c,.review⟩ := by
  simp [assess, h, hl, hc, screen]

theorem loss_boundaries (e r) (h : performed e r = .known false) :
    (∀ a, r.lossFen = .pending a → (assess e r).finding = .review) ∧
    (r.lossFen = .known 0 → r.causedByBreach ≠ .known true →
      (assess e r).finding = .noLoss) := by
  constructor
  · intro a l; simp [assess, screen, h, l]
  · intro l c; simp [assess, screen, h, l, c]

theorem interruption_examples :
    (assess .maintenance ⟨.known false,.known true,.known 10000,.known true⟩).finding = .liable ∧
    assess .disaster ⟨.known false,.known true,.known 10000,.known true⟩ =
      ⟨.known true,.known 10000,.known true,.inconsistent⟩ ∧
    (assess .disaster ⟨.known true,.known false,.known 10000,.known false⟩).finding = .unrelated ∧
    (assess .maintenance ⟨.known false,.known false,.known 0,.known true⟩).finding = .inconsistent ∧
    assess .disaster ⟨.known false,.pending .judgment,.pending .missing,.pending .conflicting⟩ =
      ⟨.pending .judgment,.pending .missing,.pending .conflicting,.review⟩ ∧
    assess .disaster ⟨.known true,.pending .missing,.pending .missing,.known true⟩ =
      ⟨.pending .missing,.pending .missing,.known true,.review⟩ := by decide

def demoOutput : IO Unit := do
  for e in [Event.maintenance, .disaster] do
    for cause in [true,false] do
      let f := assess e ⟨.known false,.known false,.known 10000,.known cause⟩
      IO.println s!"《民法典》第652、653条：{repr (duty e)}，损失100元，因果关系={cause} → {repr f.finding}"

end CnLaw.Semantics.PowerInterruption
