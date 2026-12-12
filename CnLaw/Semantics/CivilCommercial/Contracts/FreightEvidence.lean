import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004

/-! 《民法典》第831、833条。
检验期限、异议的初步证据效果与货损赔偿额依据。
不判断第832条责任，不将初步证据视为终局认定。
-/

namespace CnLaw.Semantics.FreightEvidence

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_831.live "" = true ∧ sec_833.live "" = true := by
  decide

/-- 已确定、确认不能确定、缺证、证据冲突。
unavailable 不等于 missing。
-/
inductive Finding (α : Type) where
  | known (value : α)
  | unavailable
  | missing
  | conflict
  deriving DecidableEq, Repr

inductive Basis where
  | agreement
  | supplementary
  | reasonable
  | destinationMarket
  | specialRule
  deriving DecidableEq, Repr

inductive Selection where
  | selected (basis : Basis) (value : Nat)
  | missing
  | conflict
  deriving DecidableEq, Repr

/-- 对已经选定的后备依据读取核定值。 -/
def resolve (basis : Basis) : Finding Nat → Selection
  | .known n => .selected basis n
  | .unavailable => .missing
  | .missing => .missing
  | .conflict => .conflict

/-- 仅确认前一层不能确定时进入后一层。 -/
def prefer (basis : Basis) (fact : Finding Nat)
    (fallback : Selection) : Selection :=
  match fact with
  | .known n => .selected basis n
  | .unavailable => fallback
  | .missing => .missing
  | .conflict => .conflict

/-- 第831条第一、二句。
期限使用外部依法核定的统一时间坐标。
不预设合理期限的具体长度。
-/
def inspectionDeadline
    (agreed supplemented reasonable : Finding Nat) : Selection :=
  prefer .agreement agreed
    (prefer .supplementary supplemented
      (resolve .reasonable reasonable))

inductive Objection where
  | raisedAt (time : Nat)
  | noneRaised
  | missing
  | conflict
  deriving DecidableEq, Repr

inductive DeliveryEvidence where
  | outside831
  | pendingDeadline
  | timelyObjection
  | primaFacie
  | missing
  | conflict
  deriving DecidableEq, Repr

/-- 第831条第三句。
假定运输单证及异议对象已经核实。
raisedAt 表示首次合格异议时间。
noneRaised 表示截至观察时点确认没有异议。
pickup 表示是否已经实际提货。
-/
def deliveryEvidence (pickup : Bool) (deadline : Selection)
    (now : Nat) (objection : Objection) : DeliveryEvidence :=
  if !pickup then .outside831
  else
    match objection with
    | .conflict => .conflict
    | .raisedAt t =>
      if now < t then .conflict
      else
        match deadline with
        | .conflict => .conflict
        | .missing => .missing
        | .selected _ d =>
          if t ≤ d then .timelyObjection else .primaFacie
    | .missing =>
      match deadline with
      | .conflict => .conflict
      | _ => .missing
    | .noneRaised =>
      match deadline with
      | .conflict => .conflict
      | .missing => .missing
      | .selected _ d =>
        if d < now then .primaFacie else .pendingDeadline

/-- 第833条第一句。
金额均为已核定的整数分。
市场价金额依据交付或应当交付时、
货物到达地的市场价格及已核定货损计算。
不是任意时点的市场报价。
-/
def ordinaryAmount
    (agreed supplemented market : Finding Nat) : Selection :=
  prefer .agreement agreed
    (prefer .supplementary supplemented
      (resolve .destinationMarket market))

/-- 特别计算方法与特别限额分别核定。
unavailable 表示确认无适用的特别规定；
known 表示该特别规则及其金额已经核定。
-/
def amountBasis (special agreed supplemented market : Finding Nat) :
    Selection :=
  prefer .specialRule special
    (ordinaryAmount agreed supplemented market)

structure AmountAssessment where
  basis : Selection
  specialLimit : Finding Nat
  deriving DecidableEq, Repr

/-- 第833条第二句。
保留计算依据与特别限额，不用限额覆盖计算路径。
-/
def assessAmount
    (special agreed supplemented market limit : Finding Nat) :
    AmountAssessment :=
  ⟨amountBasis special agreed supplemented market, limit⟩

/-- 仅限已核定为普通数值上限的特别限额。
没有适用限额时保留原金额；
缺证或冲突时不输出确定金额。
该值不是第832条意义上的最终应赔额。
-/
def boundedAmount (a : AmountAssessment) : Finding Nat :=
  match a.basis, a.specialLimit with
  | .conflict, _ => .conflict
  | _, .conflict => .conflict
  | .selected _ n, .known cap => .known (min n cap)
  | .selected _ n, .unavailable => .known n
  | _, _ => .missing

structure Assessment where
  evidence : DeliveryEvidence
  amount : AmountAssessment
  deriving DecidableEq, Repr

/-- 两条规则分别评价，不以异议状态筛除赔偿额路径。 -/
def assess (pickup : Bool) (deadline : Selection)
    (now : Nat) (objection : Objection)
    (special agreed supplemented market limit : Finding Nat) :
    Assessment :=
  ⟨deliveryEvidence pickup deadline now objection,
    assessAmount special agreed supplemented market limit⟩

-- 第831条：期限选择

theorem agreed_deadline (d : Nat)
    (s r : Finding Nat) :
    inspectionDeadline (.known d) s r =
      .selected .agreement d := rfl

theorem supplementary_deadline (d : Nat)
    (r : Finding Nat) :
    inspectionDeadline .unavailable (.known d) r =
      .selected .supplementary d := rfl

theorem reasonable_deadline (d : Nat) :
    inspectionDeadline .unavailable .unavailable (.known d) =
      .selected .reasonable d := rfl

theorem deadline_missing_blocks (s r : Finding Nat) :
    inspectionDeadline .missing s r = .missing ∧
    inspectionDeadline .unavailable .missing r = .missing := by
  constructor <;> rfl

theorem deadline_conflict_blocks (s r : Finding Nat) :
    inspectionDeadline .conflict s r = .conflict ∧
    inspectionDeadline .unavailable .conflict r = .conflict := by
  constructor <;> rfl

-- 第831条：异议与初步证据

theorem no_pickup (d : Selection) (now : Nat)
    (o : Objection) :
    deliveryEvidence false d now o = .outside831 := rfl

theorem timely_objection (b : Basis) (d t now : Nat)
    (observed : t ≤ now) (timely : t ≤ d) :
    deliveryEvidence true (.selected b d) now (.raisedAt t) =
      .timelyObjection := by
  simp [deliveryEvidence, Nat.not_lt.mpr observed, timely]

theorem late_objection (b : Basis) (d t now : Nat)
    (observed : t ≤ now) (late : d < t) :
    deliveryEvidence true (.selected b d) now (.raisedAt t) =
      .primaFacie := by
  simp [deliveryEvidence, Nat.not_lt.mpr observed,
    Nat.not_le.mpr late]

theorem silence_before_expiry (b : Basis) (d now : Nat)
    (within : now ≤ d) :
    deliveryEvidence true (.selected b d) now .noneRaised =
      .pendingDeadline := by
  simp [deliveryEvidence, Nat.not_lt.mpr within]

theorem silence_after_expiry (b : Basis) (d now : Nat)
    (expired : d < now) :
    deliveryEvidence true (.selected b d) now .noneRaised =
      .primaFacie := by
  simp [deliveryEvidence, expired]

theorem silence_prima_facie_iff (b : Basis) (d now : Nat) :
    deliveryEvidence true (.selected b d) now .noneRaised =
      .primaFacie ↔ d < now := by
  by_cases h : d < now <;> simp [deliveryEvidence, h]

theorem missing_objection_not_silence (b : Basis) (d now : Nat) :
    deliveryEvidence true (.selected b d) now .missing =
      .missing := rfl

theorem future_objection_conflicts (d : Selection) (t now : Nat)
    (future : now < t) :
    deliveryEvidence true d now (.raisedAt t) = .conflict := by
  simp [deliveryEvidence, future]

-- 第833条：计算依据

theorem special_method_controls (n : Nat)
    (a s m : Finding Nat) :
    amountBasis (.known n) a s m =
      .selected .specialRule n := rfl

theorem agreed_amount (n : Nat) (s m : Finding Nat) :
    amountBasis .unavailable (.known n) s m =
      .selected .agreement n := rfl

theorem supplementary_amount (n : Nat) (m : Finding Nat) :
    amountBasis .unavailable .unavailable (.known n) m =
      .selected .supplementary n := rfl

theorem destination_market_amount (n : Nat) :
    amountBasis .unavailable .unavailable .unavailable (.known n) =
      .selected .destinationMarket n := rfl

theorem amount_missing_blocks (a s m : Finding Nat) :
    amountBasis .missing a s m = .missing ∧
    amountBasis .unavailable .missing s m = .missing ∧
    amountBasis .unavailable .unavailable .missing m = .missing := by
  exact ⟨rfl, rfl, rfl⟩

theorem amount_conflict_blocks (a s m : Finding Nat) :
    amountBasis .conflict a s m = .conflict ∧
    amountBasis .unavailable .conflict s m = .conflict ∧
    amountBasis .unavailable .unavailable .conflict m = .conflict := by
  exact ⟨rfl, rfl, rfl⟩

-- 第833条：特别限额与计算依据并存

theorem limit_preserves_basis (sp a s m l₁ l₂ : Finding Nat) :
    (assessAmount sp a s m l₁).basis =
      (assessAmount sp a s m l₂).basis := rfl

theorem basis_preserves_limit
    (sp a s m limit : Finding Nat) :
    (assessAmount sp a s m limit).specialLimit = limit := rfl

theorem limit_coexists_with_agreement (n cap : Nat)
    (s m : Finding Nat) :
    assessAmount .unavailable (.known n) s m (.known cap) =
      ⟨.selected .agreement n, .known cap⟩ := rfl

theorem limit_coexists_with_market (n cap : Nat) :
    assessAmount .unavailable .unavailable .unavailable
      (.known n) (.known cap) =
      ⟨.selected .destinationMarket n, .known cap⟩ := rfl

theorem limit_coexists_with_special_method (n cap : Nat)
    (a s m : Finding Nat) :
    assessAmount (.known n) a s m (.known cap) =
      ⟨.selected .specialRule n, .known cap⟩ := rfl

theorem bounded_by_limit (b : Basis) (n cap : Nat) :
    boundedAmount ⟨.selected b n, .known cap⟩ =
      .known (min n cap) ∧
    min n cap ≤ cap ∧ min n cap ≤ n := by
  exact ⟨rfl, Nat.min_le_right n cap, Nat.min_le_left n cap⟩

theorem no_limit_preserves_amount (b : Basis) (n : Nat) :
    boundedAmount ⟨.selected b n, .unavailable⟩ =
      .known n := rfl

theorem missing_limit_blocks_amount (b : Basis) (n : Nat) :
    boundedAmount ⟨.selected b n, .missing⟩ = .missing := rfl

theorem conflicting_limit_blocks_amount (b : Basis) (n : Nat) :
    boundedAmount ⟨.selected b n, .conflict⟩ = .conflict := rfl

-- 第831条与第833条：双向独立性

theorem evidence_independent_of_amount
    (pickup : Bool) (d : Selection) (now : Nat) (o : Objection)
    (sp₁ a₁ s₁ m₁ l₁ sp₂ a₂ s₂ m₂ l₂ : Finding Nat) :
    (assess pickup d now o sp₁ a₁ s₁ m₁ l₁).evidence =
      (assess pickup d now o sp₂ a₂ s₂ m₂ l₂).evidence := rfl

theorem amount_independent_of_evidence
    (p₁ p₂ : Bool) (d₁ d₂ : Selection)
    (now₁ now₂ : Nat) (o₁ o₂ : Objection)
    (sp a s m l : Finding Nat) :
    (assess p₁ d₁ now₁ o₁ sp a s m l).amount =
      (assess p₂ d₂ now₂ o₂ sp a s m l).amount := rfl

theorem prima_facie_preserves_amount
    (b : Basis) (d now : Nat) (expired : d < now)
    (sp a s m l : Finding Nat) :
    assess true (.selected b d) now .noneRaised sp a s m l =
      ⟨.primaFacie, assessAmount sp a s m l⟩ := by
  simp [assess, deliveryEvidence, expired]

-- 可执行正反例及边界例

example :
    inspectionDeadline (.known 3) (.known 5) (.known 7) =
      .selected .agreement 3 := by decide

example :
    inspectionDeadline .unavailable (.known 5) (.known 7) =
      .selected .supplementary 5 := by decide

example :
    inspectionDeadline .unavailable .unavailable (.known 7) =
      .selected .reasonable 7 := by decide

example :
    inspectionDeadline .missing (.known 5) (.known 7) =
      .missing := by decide

example :
    inspectionDeadline .unavailable .conflict (.known 7) =
      .conflict := by decide

example :
    deliveryEvidence true (.selected .agreement 5) 4 .noneRaised =
      .pendingDeadline := by decide

example :
    deliveryEvidence true (.selected .agreement 5) 5 .noneRaised =
      .pendingDeadline := by decide

example :
    deliveryEvidence true (.selected .agreement 5) 6 .noneRaised =
      .primaFacie := by decide

example :
    deliveryEvidence true (.selected .supplementary 5) 8
      (.raisedAt 5) = .timelyObjection := by decide

example :
    deliveryEvidence true (.selected .reasonable 5) 8
      (.raisedAt 6) = .primaFacie := by decide

example :
    deliveryEvidence true (.selected .reasonable 5) 8 .missing =
      .missing := by decide

example :
    deliveryEvidence true (.selected .agreement 5) 4
      (.raisedAt 5) = .conflict := by decide

example :
    deliveryEvidence false (.selected .agreement 5) 8 .noneRaised =
      .outside831 := by decide

example :
    amountBasis (.known 60000) (.known 80000)
      (.known 90000) (.known 100000) =
      .selected .specialRule 60000 := by decide

example :
    amountBasis .unavailable (.known 80000)
      (.known 90000) (.known 100000) =
      .selected .agreement 80000 := by decide

example :
    amountBasis .unavailable .unavailable
      (.known 90000) (.known 100000) =
      .selected .supplementary 90000 := by decide

example :
    amountBasis .unavailable .unavailable
      .unavailable (.known 100000) =
      .selected .destinationMarket 100000 := by decide

example :
    amountBasis .unavailable .missing
      (.known 90000) (.known 100000) =
      .missing := by decide

example :
    amountBasis .missing (.known 80000)
      (.known 90000) (.known 100000) =
      .missing := by decide

example :
    amountBasis .unavailable (.known 0)
      (.known 90000) (.known 100000) =
      .selected .agreement 0 := by decide

example :
    boundedAmount
      (assessAmount .unavailable (.known 80000)
        .unavailable .unavailable (.known 50000)) =
      .known 50000 := by decide

example :
    boundedAmount
      (assessAmount (.known 60000) .unavailable
        .unavailable .unavailable (.known 70000)) =
      .known 60000 := by decide

example :
    boundedAmount ⟨.selected .agreement 80000, .known 0⟩ =
      .known 0 := by decide

example :
    boundedAmount ⟨.selected .agreement 80000, .missing⟩ =
      .missing := by decide

example :
    assess true (.selected .agreement 5) 6 .noneRaised
      .unavailable (.known 80000) .unavailable
      .unavailable (.known 50000) =
      ⟨.primaFacie, ⟨.selected .agreement 80000, .known 50000⟩⟩ :=
  by decide

example :
    assess true (.selected .agreement 5) 6 (.raisedAt 5)
      .unavailable (.known 80000) .unavailable
      .unavailable (.known 50000) =
      ⟨.timelyObjection,
        ⟨.selected .agreement 80000, .known 50000⟩⟩ :=
  by decide

def demoOutput : IO Unit := do
  let deadline :=
    inspectionDeadline .unavailable (.known 5) (.known 7)
  let run := fun o =>
    assess true deadline 6 o .unavailable
      (.known 80000) .unavailable .unavailable (.known 50000)
  let silent := run .noneRaised
  let timely := run (.raisedAt 5)
  IO.println s!"未及时异议：{repr silent}"
  IO.println s!"期限内异议：{repr timely}"
  IO.println s!"限额调整后的计算金额（分）：{repr (boundedAmount silent.amount)}"

end CnLaw.Semantics.FreightEvidence
