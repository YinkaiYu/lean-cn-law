import Init

/-!
《民法典》第 778 条（2021-01-01 起），corpus/civil_code_contracts.md。
核定承揽关系后，先判断最初未协助是否导致工作不能完成，再观察有效催告后的进展。
顺延与催告输出表示最初具备资格，不判定后续顺延天数或重复催告权。
-/
namespace CnLaw.Semantics.WorkAssistance

/-- External assessment of a demand allowing a reasonable period.
Overdue means that the period has expired and nonperformance continues. -/
inductive Stage where
  | beforeDemand | withinPeriod | timelyCure | overdue
  deriving Repr, DecidableEq

structure Facts where
  needed : Option Bool
  failed : Option Bool
  blockedByFailure : Option Bool
  stage : Option Stage
  deriving Repr

structure Result where
  assistanceDuty : Option Bool
  mayDemand : Option Bool
  mayExtend : Option Bool
  mayTerminate : Option Bool
  deriving Repr, DecidableEq

/-- A known negative defeats the conjunction even if other evidence is missing. -/
def both (a b : Option Bool) : Option Bool :=
  if a = some false ∨ b = some false then some false
  else if a = some true ∧ b = some true then some true
  else none

def assess (f : Facts) : Result :=
  let ready := both f.needed (both f.failed f.blockedByFailure)
  let overdue := f.stage.map (· == .overdue)
  ⟨f.needed, ready, ready, both ready overdue⟩

theorem both_true (a b) :
    both a b = some true ↔ a = some true ∧ b = some true := by
  simp [both]
  grind

theorem duty_tracks_need (f : Facts) :
    (assess f).assistanceDuty = f.needed := rfl

theorem demand_iff (f : Facts) :
    (assess f).mayDemand = some true ↔
      f.needed = some true ∧ f.failed = some true ∧ f.blockedByFailure = some true := by
  simp [assess, both_true]

theorem extension_matches_demand (f : Facts) :
    (assess f).mayExtend = (assess f).mayDemand := rfl

theorem termination_iff (f : Facts) :
    (assess f).mayTerminate = some true ↔
      (assess f).mayDemand = some true ∧ f.stage = some .overdue := by
  simp [assess, both_true]

theorem mere_delay (n f s) :
    assess ⟨n,f,some false,s⟩ = ⟨n,some false,some false,some false⟩ := by
  simp [assess, both]

theorem early_or_cured (n f b s)
    (h : s = Stage.beforeDemand ∨ s = .withinPeriod ∨ s = .timelyCure) :
    (assess ⟨n,f,b,some s⟩).mayTerminate = some false := by
  rcases h with rfl | rfl | rfl <;> simp [assess, both]

theorem incomplete_record (s) :
    (assess ⟨some true,some true,none,s⟩).mayDemand = none ∧
    (assess ⟨some true,some true,some true,none⟩).mayTerminate = none ∧
    (assess ⟨none,some true,some true,s⟩).assistanceDuty = none := by
  exact ⟨rfl,rfl,rfl⟩

theorem assistance_examples :
    assess ⟨some true,some true,some true,some .beforeDemand⟩ =
      ⟨some true,some true,some true,some false⟩ ∧
    assess ⟨some true,some true,some true,some .overdue⟩ =
      ⟨some true,some true,some true,some true⟩ ∧
    assess ⟨some true,some true,some true,some .timelyCure⟩ =
      ⟨some true,some true,some true,some false⟩ ∧
    assess ⟨some false,some true,some true,some .overdue⟩ =
      ⟨some false,some false,some false,some false⟩ := by decide

def demoOutput : IO Unit := do
  for s in [Stage.beforeDemand,.withinPeriod,.timelyCure,.overdue] do
    let r := assess ⟨some true,some true,some true,some s⟩
    IO.println s!"《民法典》第778条：{repr s}，催告={r.mayDemand}，顺延={r.mayExtend}，解除={r.mayTerminate}"

end CnLaw.Semantics.WorkAssistance
