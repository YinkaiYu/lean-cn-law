import Init

/-!
# 定作人中途变更要求与损失归因 / Mid-performance changes and attributable loss

《中华人民共和国民法典》第 777 条（2021 年 1 月 1 日起施行）：
“定作人中途变更承揽工作的要求，造成承揽人损失的，应当赔偿损失。”
官方原文：
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html
逐字对照 `corpus/civil_code_contracts.md` 第 1107 行；认领 #1561。

限定同一承揽关系、同一要求变动及同一待核返工损失项目，且上述版本适用。
主体、承揽关系、变动是否发生在履行中、因果与金额均由外部查明。
`qualifyingChange = known false` 表示该变动不符合“定作人中途变更承揽工作的要求”
（例如开工前调整）；`causation` 始终指同一变动与该返工损失的因果关系，
不把“时间上不属中途”误当作“根本没有变动”，两字段可独立切换。

`known` 是已经核定的结论；缺证、冲突、待评价保留为不同输入状态。
先核验三项输入完整性，任一待核时不输出确定金额，并同时保留全部待核类别。
零金额仅来自核定零损失或在完整事实下本条要件不成立；不否定其他请求权。
金额为非负整数分。`unrelatedExpenseFen` 已经外部核定与本项无关，
既不加入责任额，也不能把任意争议支出自行归入这一字段。
80000 与 20000 分仅为验收例，不是法定定额、上限或比例。
不计算解除、协助义务、报酬到期、其他损失项目或一般损害赔偿规则的调整。
这是一项规则核验；个案事实、估值和裁量留在模型外，不认定立法缺陷。
-/

namespace CnLaw.Semantics.WorkChangeLoss

/-- 已核定、缺证、事实冲突、待外部评价。`awaitingAssessment` 不授予任意减赔权。 -/
inductive Finding (α : Type) where
  | known (value : α)
  | missing
  | conflicting
  | awaitingAssessment
  deriving Repr, DecidableEq

/-- 可以同时出现的待核类别；不以一种类别覆盖另一种。 -/
structure ReviewFlags where
  missing : Bool
  conflicting : Bool
  awaitingAssessment : Bool
  deriving Repr, DecidableEq

def Finding.flags {α : Type} : Finding α → ReviewFlags
  | .known _ => ⟨false, false, false⟩
  | .missing => ⟨true, false, false⟩
  | .conflicting => ⟨false, true, false⟩
  | .awaitingAssessment => ⟨false, false, true⟩

def ReviewFlags.merge (a b : ReviewFlags) : ReviewFlags :=
  ⟨a.missing || b.missing, a.conflicting || b.conflicting,
    a.awaitingAssessment || b.awaitingAssessment⟩

structure Facts where
  qualifyingChange : Finding Bool
  causation : Finding Bool
  reworkLossFen : Finding Nat
  unrelatedExpenseFen : Nat
  deriving Repr, DecidableEq

def reviewFlags (f : Facts) : ReviewFlags :=
  (f.qualifyingChange.flags.merge f.causation.flags).merge f.reworkLossFen.flags

/-- 完整核定值；任一待核状态均不强制补成 `false` 或 `0`。 -/
def knownValues (f : Facts) : Option (Bool × Bool × Nat) :=
  match f.qualifyingChange, f.causation, f.reworkLossFen with
  | .known change, .known caused, .known loss => some (change, caused, loss)
  | _, _, _ => none

inductive Outcome where
  | noQualifyingChange
  | noCausation
  | assessedZeroLoss
  | compensation (fen : Nat)
  | needsReview (flags : ReviewFlags)
  deriving Repr, DecidableEq

def resolveKnown (change caused : Bool) (loss : Nat) : Outcome :=
  if !change then .noQualifyingChange
  else if !caused then .noCausation
  else if loss = 0 then .assessedZeroLoss
  else .compensation loss

def resolve (f : Facts) : Outcome :=
  match knownValues f with
  | some (change, caused, loss) => resolveKnown change caused loss
  | none => .needsReview (reviewFlags f)

/-- 仅第 777 条本项目的核定额；`none` 保留待核，不是已核定的零。 -/
def Outcome.amountFen : Outcome → Option Nat
  | .noQualifyingChange | .noCausation | .assessedZeroLoss => some 0
  | .compensation fen => some fen
  | .needsReview _ => none

def compensationFen (f : Facts) : Option Nat := (resolve f).amountFen

/-- 核定值提取的完整规格，既不补证，也不丢失核定金额。 -/
theorem known_values_iff (f : Facts) (change caused : Bool) (loss : Nat) :
    knownValues f = some (change, caused, loss) ↔
      f.qualifyingChange = .known change ∧ f.causation = .known caused ∧
        f.reworkLossFen = .known loss := by
  rcases f with ⟨c, k, l, u⟩
  cases c <;> cases k <;> cases l <;> simp [knownValues]

/-- 无论无关支出如何变化，完整结果（包括待核类别）不变。 -/
theorem unrelated_expense_invariant (f : Facts) (u v : Nat) :
    resolve { f with unrelatedExpenseFen := u } =
      resolve { f with unrelatedExpenseFen := v } ∧
    compensationFen { f with unrelatedExpenseFen := u } =
      compensationFen { f with unrelatedExpenseFen := v } := by
  exact ⟨rfl, rfl⟩

/-- 只要中途变更及因果已核定成立，责任额就是核定损失；包括零和任意分值。 -/
theorem assessed_amount (loss unrelated : Nat) :
    compensationFen ⟨.known true, .known true, .known loss, unrelated⟩ = some loss := by
  by_cases h : loss = 0 <;>
    simp [compensationFen, resolve, knownValues, resolveKnown, Outcome.amountFen, h]

/-- 正损失赔偿结论的充要条件，不以无关支出代替任何法定要件。 -/
theorem compensation_iff (f : Facts) (loss : Nat) :
    resolve f = .compensation loss ↔
      knownValues f = some (true, true, loss) ∧ 0 < loss := by
  cases h : knownValues f with
  | none => simp [resolve, h]
  | some values =>
    rcases values with ⟨change, caused, amount⟩
    cases change <;> cases caused <;> by_cases hz : amount = 0 <;>
      simp [resolve, h, resolveKnown, hz] <;> omega

/-- 精确金额不超过同项目核定损失（完整事实下）。 -/
theorem amount_bounded_by_loss (change caused : Bool) (loss unrelated amount : Nat)
    (h : compensationFen ⟨.known change, .known caused, .known loss, unrelated⟩ =
      some amount) : amount ≤ loss := by
  cases change <;> cases caused <;> by_cases hz : loss = 0 <;>
    simp [compensationFen, resolve, knownValues, resolveKnown, Outcome.amountFen, hz] at h <;>
    omega

/-- 时间或主体等不符合中途变更要件；即使有归因及支出也不触发本条。 -/
theorem no_qualifying_change (caused : Bool) (loss unrelated : Nat) :
    resolve ⟨.known false, .known caused, .known loss, unrelated⟩ = .noQualifyingChange ∧
    compensationFen ⟨.known false, .known caused, .known loss, unrelated⟩ = some 0 := by
  simp [resolve, knownValues, resolveKnown, compensationFen, Outcome.amountFen]

/-- 已核定中途变更，但该项损失不由其造成，不触发本项赔偿。 -/
theorem no_causation (loss unrelated : Nat) :
    resolve ⟨.known true, .known false, .known loss, unrelated⟩ = .noCausation ∧
    compensationFen ⟨.known true, .known false, .known loss, unrelated⟩ = some 0 := by
  simp [resolve, knownValues, resolveKnown, compensationFen, Outcome.amountFen]

/-- 零损失是核定值，与缺证严格区分。 -/
theorem assessed_zero (unrelated : Nat) :
    resolve ⟨.known true, .known true, .known 0, unrelated⟩ = .assessedZeroLoss ∧
    compensationFen ⟨.known true, .known true, .known 0, unrelated⟩ = some 0 := by
  exact ⟨rfl, rfl⟩

/-- 金额待核当且仅当三项核定值尚不完整。 -/
theorem amount_none_iff (f : Facts) :
    compensationFen f = none ↔ knownValues f = none := by
  cases h : knownValues f with
  | none => simp [compensationFen, resolve, h, Outcome.amountFen]
  | some values =>
    rcases values with ⟨change, caused, loss⟩
    cases change <;> cases caused <;> by_cases hz : loss = 0 <;>
      simp [compensationFen, resolve, h, resolveKnown, Outcome.amountFen, hz]

/-- 变更缺证保留；因果、金额的其他状态不抹去缺证标记。 -/
theorem missing_change (cause : Finding Bool) (loss : Finding Nat) (u : Nat) :
    compensationFen ⟨.missing, cause, loss, u⟩ = none ∧
    (reviewFlags ⟨.missing, cause, loss, u⟩).missing = true := by
  cases cause <;> cases loss <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem missing_causation (change : Finding Bool) (loss : Finding Nat) (u : Nat) :
    compensationFen ⟨change, .missing, loss, u⟩ = none ∧
    (reviewFlags ⟨change, .missing, loss, u⟩).missing = true := by
  cases change <;> cases loss <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem missing_loss (change cause : Finding Bool) (u : Nat) :
    compensationFen ⟨change, cause, .missing, u⟩ = none ∧
    (reviewFlags ⟨change, cause, .missing, u⟩).missing = true := by
  cases change <;> cases cause <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem conflicting_change (cause : Finding Bool) (loss : Finding Nat) (u : Nat) :
    compensationFen ⟨.conflicting, cause, loss, u⟩ = none ∧
    (reviewFlags ⟨.conflicting, cause, loss, u⟩).conflicting = true := by
  cases cause <;> cases loss <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem conflicting_causation (change : Finding Bool) (loss : Finding Nat) (u : Nat) :
    compensationFen ⟨change, .conflicting, loss, u⟩ = none ∧
    (reviewFlags ⟨change, .conflicting, loss, u⟩).conflicting = true := by
  cases change <;> cases loss <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem conflicting_loss (change cause : Finding Bool) (u : Nat) :
    compensationFen ⟨change, cause, .conflicting, u⟩ = none ∧
    (reviewFlags ⟨change, cause, .conflicting, u⟩).conflicting = true := by
  cases change <;> cases cause <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem assessment_change (cause : Finding Bool) (loss : Finding Nat) (u : Nat) :
    compensationFen ⟨.awaitingAssessment, cause, loss, u⟩ = none ∧
    (reviewFlags ⟨.awaitingAssessment, cause, loss, u⟩).awaitingAssessment = true := by
  cases cause <;> cases loss <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem assessment_causation (change : Finding Bool) (loss : Finding Nat) (u : Nat) :
    compensationFen ⟨change, .awaitingAssessment, loss, u⟩ = none ∧
    (reviewFlags ⟨change, .awaitingAssessment, loss, u⟩).awaitingAssessment = true := by
  cases change <;> cases loss <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

theorem assessment_loss (change cause : Finding Bool) (u : Nat) :
    compensationFen ⟨change, cause, .awaitingAssessment, u⟩ = none ∧
    (reviewFlags ⟨change, cause, .awaitingAssessment, u⟩).awaitingAssessment = true := by
  cases change <;> cases cause <;>
    simp [compensationFen, resolve, knownValues, Outcome.amountFen,
      reviewFlags, Finding.flags, ReviewFlags.merge]

/-- 所有待核输出至少保留一个真实待核类别；没有“空的待核结果”。 -/
theorem review_nonempty (f : Facts) (h : knownValues f = none) :
    (reviewFlags f).missing = true ∨ (reviewFlags f).conflicting = true ∨
      (reviewFlags f).awaitingAssessment = true := by
  rcases f with ⟨c, k, l, u⟩
  cases c <;> cases k <;> cases l <;>
    simp_all [knownValues, reviewFlags, Finding.flags, ReviewFlags.merge]

/-- 正值、零值与未核定金额可分别辨认，不以无关支出消除差异。 -/
theorem missing_differs_from_zero (u : Nat) :
    compensationFen ⟨.known true, .known true, .missing, u⟩ ≠
      compensationFen ⟨.known true, .known true, .known 0, u⟩ := by
  simp [compensationFen, resolve, knownValues, resolveKnown, Outcome.amountFen]

/-- 对任意整数分，核定损失增加一分恰使本项责任增加一分。 -/
theorem one_fen_exact (loss unrelated : Nat) :
    compensationFen ⟨.known true, .known true, .known (loss + 1), unrelated⟩ =
      (compensationFen ⟨.known true, .known true, .known loss, unrelated⟩).map
        (fun amount => amount + 1) := by
  simp [assessed_amount]

def acceptanceFacts : Facts := ⟨.known true, .known true, .known 80000, 20000⟩

/-- 同一800元损失和200元无关支出，独立切换中途变更与因果条件。 -/
theorem acceptance_switches :
    resolve acceptanceFacts = .compensation 80000 ∧
    compensationFen acceptanceFacts = some 80000 ∧
    resolve { acceptanceFacts with qualifyingChange := .known false } = .noQualifyingChange ∧
    compensationFen { acceptanceFacts with qualifyingChange := .known false } = some 0 ∧
    resolve { acceptanceFacts with causation := .known false } = .noCausation ∧
    compensationFen { acceptanceFacts with causation := .known false } = some 0 ∧
    compensationFen { acceptanceFacts with
      qualifyingChange := .known false, causation := .known false } = some 0 ∧
    compensationFen { acceptanceFacts with unrelatedExpenseFen := 0 } = some 80000 ∧
    compensationFen { acceptanceFacts with unrelatedExpenseFen := 999999 } = some 80000 := by
  decide

theorem acceptance_boundaries :
    resolve { acceptanceFacts with reworkLossFen := .known 0 } = .assessedZeroLoss ∧
    resolve { acceptanceFacts with reworkLossFen := .known 1 } = .compensation 1 ∧
    resolve { acceptanceFacts with reworkLossFen := .missing } =
      .needsReview ⟨true, false, false⟩ ∧
    resolve { acceptanceFacts with reworkLossFen := .conflicting } =
      .needsReview ⟨false, true, false⟩ ∧
    resolve { acceptanceFacts with reworkLossFen := .awaitingAssessment } =
      .needsReview ⟨false, false, true⟩ ∧
    resolve ⟨.conflicting, .missing, .awaitingAssessment, 20000⟩ =
      .needsReview ⟨true, true, true⟩ := by
  decide

/-- 正向与待核全称定理的前提都有具体见证，排除空真。 -/
theorem nonvacuous_witnesses :
    (∃ f : Facts, knownValues f = some (true, true, 80000) ∧
      resolve f = .compensation 80000) ∧
    (∃ f : Facts, knownValues f = none ∧ compensationFen f = none) := by
  exact ⟨⟨acceptanceFacts, rfl, rfl⟩,
    ⟨⟨.known true, .known true, .missing, 20000⟩, rfl, rfl⟩⟩

def demoOutput : IO Unit := do
  IO.println s!"[民法典777] 返工800元、无关200元：本项赔偿（分）={repr (compensationFen acceptanceFacts)}"
  IO.println s!"[民法典777] 非中途变更={repr (resolve { acceptanceFacts with qualifyingChange := .known false })}；无因果={repr (resolve { acceptanceFacts with causation := .known false })}"
  IO.println s!"[民法典777] 零损失={repr (resolve { acceptanceFacts with reworkLossFen := .known 0 })}；缺证={repr (resolve { acceptanceFacts with reworkLossFen := .missing })}"
  IO.println s!"[民法典777] 事实冲突={repr (resolve { acceptanceFacts with reworkLossFen := .conflicting })}；待评价={repr (resolve { acceptanceFacts with reworkLossFen := .awaitingAssessment })}"

end CnLaw.Semantics.WorkChangeLoss
