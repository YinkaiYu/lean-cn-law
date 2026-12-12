import Init

/-!
# 《民法典》第894条：保管物转交第三人的许可、损失与因果

法源：`corpus/civil_code_contracts.md` 第894条两款，与广东省通信管理局公布的
2020年5月28日通过、2021年1月1日起施行文本逐字核对（Issue #1530）。

“保管人不得将保管物转交第三人保管，但是当事人另有约定的除外。”
“保管人违反前款规定，将保管物转交第三人保管，造成保管物损失的，应当承担赔偿责任。”

适用该版本的保管关系由外部核定。许可必须有效并覆盖本次第三人、方式和条件；
不把“有一份合同”当作许可。金额为已核定的保管物损失，单位为整数分，
不是保管物价值、估价或任意主张。`causedLoss = known true` 表示本次转交确已造成
所列全部正损失；部分因果及赔偿范围、酌减等须先由外部核定，不能由布尔开关估算。

第1款行为判断与第2款赔偿判断分开。缺证、事实冲突、待法律评价分别保留。
显式冲突或“未转交/零损失却已转交致损”组合先拦截；其余按转交、许可、
零损失、因果、数额顺序核验；转交或许可待核时，已确定零损失或无因果仍可否定
第2款依据，同时保留第1款的待核结论。
`noArticle894Basis` 及金额投影 `some 0` 仅表示本条依据不成立，不是一般免责。
第897条一般保管过错、有偿/无偿标准、第三人过错与其他请求权均不在本模块内。
本专题为既有规则核验，不登记立法瑕疵、解释空白或修法建议。
-/

namespace CnLaw.Semantics.CustodyTransfer

/-- 个案材料的三种待核原因；待评价不是缺证，也不是已经认定事实冲突。 -/
inductive ReviewReason where
  | missingEvidence
  | factConflict
  | needsAssessment
  deriving DecidableEq, Repr

/-- 已认定值与待核原因分离；`known false` 不等于证据缺失。 -/
inductive Evidence (α : Type) where
  | known (value : α)
  | unresolved (reason : ReviewReason)
  deriving DecidableEq, Repr

/-- 对本次转交的已核定约定状态；另约未覆盖本次转交仍不构成许可。 -/
inductive Agreement where
  | absent
  | permitsThisTransfer
  | doesNotPermitThisTransfer
  deriving DecidableEq, Repr

/-- 同一保管物、同一次转交与同一笔损失的输入；版本与保管关系适用已外部核定。 -/
structure Facts where
  transferred : Evidence Bool
  agreement : Evidence Agreement
  causedLoss : Evidence Bool
  lossFen : Evidence Nat
  deriving DecidableEq, Repr

/-- 第1款的行为结论；未转交不等同于获得许可。 -/
inductive TransferDecision where
  | notTransferred
  | permitted
  | unauthorized
  deriving DecidableEq, Repr

/-- 第2款不产生本条赔偿依据的具体原因，保留其他责任依据。 -/
inductive NoBasisReason where
  | notTransferred
  | permittedTransfer
  | noLoss
  | noCausation
  deriving DecidableEq, Repr

/-- `liable` 仅指已核定范围内的第894条第2款赔偿，不是全部民事责任裁判。 -/
inductive Compensation where
  | noArticle894Basis (reason : NoBasisReason)
  | liable (amountFen : Nat)
  | needsReview (reason : ReviewReason)
  deriving DecidableEq, Repr

/-- 行为判断只使用本次转交和许可资料，独立于损失数额与因果。 -/
def transferDecision (f : Facts) : Evidence TransferDecision :=
  match f.transferred with
  | .unresolved reason => .unresolved reason
  | .known false => .known .notTransferred
  | .known true =>
    match f.agreement with
    | .unresolved reason => .unresolved reason
    | .known .permitsThisTransfer => .known .permitted
    | .known .absent | .known .doesNotPermitThisTransfer => .known .unauthorized

/-- 单字段的显式冲突标记。 -/
def Evidence.isConflict (e : Evidence α) : Bool :=
  match e with
  | .unresolved .factConflict => true
  | _ => false

/-- 审核输入的冲突；肯定的“造成正损失”与未转交或零损失不相容。 -/
def factsConflict (f : Facts) : Bool :=
  f.transferred.isConflict || f.agreement.isConflict ||
    f.causedLoss.isConflict || f.lossFen.isConflict ||
    (f.causedLoss == .known true &&
      (f.transferred == .known false || f.lossFen == .known 0))

/-- 本条赔偿入口。先拦截冲突，其他未知只在所走的审查分支中传播。 -/
def compensation (f : Facts) : Compensation :=
  if factsConflict f then .needsReview .factConflict
  else
    match transferDecision f with
    | .unresolved reason =>
      if f.lossFen == .known 0 then .noArticle894Basis .noLoss
      else if f.causedLoss == .known false then .noArticle894Basis .noCausation
      else .needsReview reason
    | .known .notTransferred => .noArticle894Basis .notTransferred
    | .known .permitted => .noArticle894Basis .permittedTransfer
    | .known .unauthorized =>
      if f.lossFen == .known 0 then .noArticle894Basis .noLoss
      else
        match f.causedLoss with
        | .known false => .noArticle894Basis .noCausation
        | .unresolved reason => .needsReview reason
        | .known true =>
          match f.lossFen with
          | .unresolved reason => .needsReview reason
          | .known n => .liable n

/-- 用于数值消费者的投影；待核为 `none`，仅本条无依据为 `some 0`。 -/
def article894Amount? (f : Facts) : Option Nat :=
  match compensation f with
  | .noArticle894Basis _ => some 0
  | .liable n => some n
  | .needsReview _ => none

/-- 已核定输入的构造器；仍由 `factsConflict` 拦截不相容的已核定字段。 -/
def knownFacts (transferred : Bool) (agreement : Agreement) (caused : Bool)
    (lossFen : Nat) : Facts :=
  ⟨.known transferred, .known agreement, .known caused, .known lossFen⟩

/-- 第1款认定擅自转交的充要条件，不从损失或因果反推转交和许可。 -/
theorem unauthorized_iff (f : Facts) :
    transferDecision f = .known .unauthorized ↔
      f.transferred = .known true ∧
      (f.agreement = .known .absent ∨ f.agreement = .known .doesNotPermitThisTransfer) := by
  rcases f with ⟨t, a, c, l⟩
  cases t with
  | unresolved r => simp [transferDecision]
  | known t =>
    cases t with
    | false => simp [transferDecision]
    | true => cases a with
      | unresolved r => simp [transferDecision]
      | known a => cases a <;> simp [transferDecision]

/-- 未转交时，第1款行为判断不依赖约定资料是否缺失。 -/
theorem no_transfer_decision (a : Evidence Agreement) (c : Evidence Bool) (l : Evidence Nat) :
    transferDecision ⟨.known false, a, c, l⟩ = .known .notTransferred := rfl

/-- 第1款行为判断不随因果和数额切换，避免赔偿结论倒灌行为判断。 -/
theorem transfer_decision_independent_of_loss (f : Facts) (c : Evidence Bool) (l : Evidence Nat) :
    transferDecision { f with causedLoss := c, lossFen := l } = transferDecision f := rfl

/-- 缺失、冲突与待评价的转交资料原样保留于第1款判断。 -/
theorem transfer_unresolved (r : ReviewReason) (a : Evidence Agreement)
    (c : Evidence Bool) (l : Evidence Nat) :
    transferDecision ⟨.unresolved r, a, c, l⟩ = .unresolved r := rfl

/-- 有转交事实但约定待核，不得当成已确认无约定。 -/
theorem agreement_unresolved (r : ReviewReason) (c : Evidence Bool) (l : Evidence Nat) :
    transferDecision ⟨.known true, .unresolved r, c, l⟩ = .unresolved r := rfl

/-- 任意已检出的冲突都阻止确定赔偿额；冲突不是金额0。 -/
theorem conflict_blocks_amount (f : Facts) (h : factsConflict f = true) :
    compensation f = .needsReview .factConflict ∧ article894Amount? f = none := by
  simp [compensation, article894Amount?, h]

/-- 无论其他字段如何，每个显式冲突输入均被全局审查捕获。 -/
theorem explicit_conflict_detected (f : Facts)
    (h : f.transferred.isConflict = true ∨ f.agreement.isConflict = true ∨
      f.causedLoss.isConflict = true ∨ f.lossFen.isConflict = true) :
    factsConflict f = true := by
  rcases h with h | h | h | h <;> simp [factsConflict, h]

/-- “未转交却由本次转交致损”即使金额和许可不同，仍是冲突。 -/
theorem impossible_transfer_causation (a : Agreement) (n : Nat) :
    compensation (knownFacts false a true n) = .needsReview .factConflict := by
  simp [compensation, factsConflict, knownFacts, Evidence.isConflict]

/-- “造成正损失”与核定零损失冲突，不能输出零元或正额赔偿。 -/
theorem positive_causation_with_zero_loss (t : Bool) (a : Agreement) :
    compensation (knownFacts t a true 0) = .needsReview .factConflict := by
  simp [compensation, factsConflict, knownFacts, Evidence.isConflict]

/-- 完整输入的第2款充要条件：转交、无覆盖许可、因果、已核定正损失缺一不可。 -/
theorem liable_iff (f : Facts) (n : Nat) :
    compensation f = .liable n ↔
      f.transferred = .known true ∧
      (f.agreement = .known .absent ∨ f.agreement = .known .doesNotPermitThisTransfer) ∧
      f.causedLoss = .known true ∧ f.lossFen = .known n ∧ 0 < n := by
  rcases f with ⟨t, a, c, l⟩
  cases t with
  | unresolved r =>
    simp [compensation, transferDecision] <;>
        split <;> (try simp_all) <;> split <;> (try simp_all) <;> split <;> simp_all
  | known t =>
    cases t with
    | false => simp [compensation, transferDecision] <;>
        split <;> (try simp_all) <;> split <;> (try simp_all) <;> split <;> simp_all
    | true =>
      cases a with
      | unresolved r => simp [compensation, transferDecision] <;>
        split <;> (try simp_all) <;> split <;> (try simp_all) <;> split <;> simp_all
      | known a =>
        cases a <;> cases c with
        | unresolved r =>
          cases r <;> cases l <;>
            simp [compensation, transferDecision, factsConflict, Evidence.isConflict] <;>
            split <;> simp_all
        | known c =>
          cases c <;> cases l with
          | unresolved r =>
            cases r <;> simp [compensation, transferDecision, factsConflict, Evidence.isConflict]
          | known l =>
            cases l <;> simp [compensation, transferDecision, factsConflict, Evidence.isConflict] <;> omega

/-- 任意正损失都可形成非空的成立见证；金额完全按分保留。 -/
theorem causal_loss_payable (n : Nat) (h : 0 < n) :
    compensation (knownFacts true .absent true n) = .liable n := by
  apply (liable_iff _ _).2
  simp [knownFacts, h]

/-- 已有约定但不许可本次转交，与没有许可约定同样需要核验因果。 -/
theorem outside_permission_payable (n : Nat) (h : 0 < n) :
    compensation (knownFacts true .doesNotPermitThisTransfer true n) = .liable n := by
  apply (liable_iff _ _).2
  simp [knownFacts, h]

/-- 保持正损失与擅自转交不变，因果被排除即不产生本条赔偿依据。 -/
theorem unauthorized_without_causation (n : Nat) (h : 0 < n) :
    transferDecision (knownFacts true .absent false n) = .known .unauthorized ∧
    compensation (knownFacts true .absent false n) = .noArticle894Basis .noCausation := by
  simp [transferDecision, compensation, factsConflict, knownFacts, Evidence.isConflict, Nat.ne_of_gt h]

/-- 本条赔偿结论的因果开关：任意正损失下第1款判断不变，第2款结果改变。 -/
theorem causation_switch (n : Nat) (h : 0 < n) :
    transferDecision (knownFacts true .absent true n) =
      transferDecision (knownFacts true .absent false n) ∧
    compensation (knownFacts true .absent true n) = .liable n ∧
    compensation (knownFacts true .absent false n) = .noArticle894Basis .noCausation :=
  ⟨rfl, causal_loss_payable n h, (unauthorized_without_causation n h).2⟩

/-- 许可覆盖本次转交时，即便造成已核定正损失，本条特殊依据仍不成立。 -/
theorem permitted_transfer_no_article894_basis (c : Bool) (n : Nat) (h : 0 < n) :
    compensation (knownFacts true .permitsThisTransfer c n) =
      .noArticle894Basis .permittedTransfer := by
  cases c <;>
    simp [compensation, transferDecision, factsConflict, knownFacts, Evidence.isConflict, Nat.ne_of_gt h]

/-- 未转交且不存在转交因果时，任意已核定损失都不构成本条转交致损赔偿。 -/
theorem not_transferred_no_article894_basis (a : Agreement) (n : Nat) :
    compensation (knownFacts false a false n) = .noArticle894Basis .notTransferred := by
  simp [compensation, transferDecision, factsConflict, knownFacts, Evidence.isConflict]

/-- 已核定零损失且因果被排除时，擅自转交仍违反第1款但无本条正额赔偿。 -/
theorem zero_loss_boundary :
    transferDecision (knownFacts true .absent false 0) = .known .unauthorized ∧
    compensation (knownFacts true .absent false 0) = .noArticle894Basis .noLoss := by
  decide

/-- 正损失下三种转交待核原因均原样保留，不强行认定已转交或未转交。 -/
theorem unresolved_transfer_amount (r : ReviewReason) (n : Nat) (h : 0 < n) :
    compensation ⟨.unresolved r, .known .absent, .known true, .known n⟩ = .needsReview r := by
  cases r <;>
    simp [compensation, transferDecision, factsConflict, Evidence.isConflict, Nat.ne_of_gt h]

/-- 许可缺证、许可事实冲突、许可范围待评价分别保留，均不自动触发赔偿。 -/
theorem unresolved_agreement_amount (r : ReviewReason) (n : Nat) (h : 0 < n) :
    compensation ⟨.known true, .unresolved r, .known true, .known n⟩ = .needsReview r := by
  cases r <;>
    simp [compensation, transferDecision, factsConflict, Evidence.isConflict, Nat.ne_of_gt h]

/-- 任意正损失下，因果待核不等于因果已被排除；保留三种待核原因。 -/
theorem unresolved_causation_amount (r : ReviewReason) (n : Nat) (h : 0 < n) :
    compensation ⟨.known true, .known .absent, .unresolved r, .known n⟩ = .needsReview r := by
  cases r <;>
    simp [compensation, transferDecision, factsConflict, Evidence.isConflict, Nat.ne_of_gt h]

/-- 因果成立但数额待核时，数额缺证、冲突、待评价不以零替代。 -/
theorem unresolved_loss_amount (r : ReviewReason) :
    compensation ⟨.known true, .known .absent, .known true, .unresolved r⟩ = .needsReview r := by
  cases r <;> simp [compensation, transferDecision, factsConflict, Evidence.isConflict]

/-- 任意待核输出的数额投影均为空，不是已经确定的零元。 -/
theorem review_amount_none (f : Facts) (r : ReviewReason)
    (h : compensation f = .needsReview r) : article894Amount? f = none := by
  simp [article894Amount?, h]

/-- 任意正额责任均对应同额已核定损失，且无零额“责任成立”输出。 -/
theorem liable_exact_loss (f : Facts) (n : Nat) (h : compensation f = .liable n) :
    f.lossFen = .known n ∧ 0 < n := by
  exact (liable_iff f n).1 h |>.2.2.2

/-- 所有核定零损失输入都不可能输出本条正额责任，包括缺证与冲突组合。 -/
theorem zero_loss_never_liable (f : Facts) (h : f.lossFen = .known 0) (n : Nat) :
    compensation f ≠ .liable n := by
  intro hp
  have hl := liable_exact_loss f n hp
  rw [h] at hl
  simp at hl
  omega

/-- 数额投影为空的充要条件是明确待核，不混同本条无依据的零额。 -/
theorem amount_none_iff_review (f : Facts) :
    article894Amount? f = none ↔ ∃ r, compensation f = .needsReview r := by
  unfold article894Amount?
  cases h : compensation f <;> simp

/-- 没有转交且全局无冲突时，许可或金额的非冲突缺证不阻塞本条否定结论。 -/
theorem no_transfer_with_irrelevant_unknowns (f : Facts)
    (ht : f.transferred = .known false) (hc : factsConflict f = false) :
    compensation f = .noArticle894Basis .notTransferred := by
  simp [compensation, transferDecision, ht, hc]

/-- 零损失且不存在肯定致损或显式冲突时，不需填补无关的因果缺证。 -/
theorem zero_loss_with_unresolved_causation (r : ReviewReason) (h : r ≠ .factConflict) :
    compensation ⟨.known true, .known .absent, .unresolved r, .known 0⟩ =
      .noArticle894Basis .noLoss := by
  cases r <;> simp_all [compensation, transferDecision, factsConflict, Evidence.isConflict]

/-- 许可仍待核但因果已被排除时，行为判断待核，本条赔偿依据可以确定否定。 -/
theorem unresolved_permission_no_causation (r : ReviewReason) (hr : r ≠ .factConflict)
    (n : Nat) (hn : 0 < n) :
    transferDecision ⟨.known true, .unresolved r, .known false, .known n⟩ = .unresolved r ∧
    compensation ⟨.known true, .unresolved r, .known false, .known n⟩ =
      .noArticle894Basis .noCausation := by
  cases r <;>
    simp_all [compensation, transferDecision, factsConflict, Evidence.isConflict, Nat.ne_of_gt hn]

/-- 转交或许可未知但核定零损失时，不把尚待核验行为误作正额赔偿前提。 -/
theorem unresolved_transfer_zero_loss (r : ReviewReason) (hr : r ≠ .factConflict) :
    compensation ⟨.unresolved r, .unresolved .missingEvidence,
      .unresolved .needsAssessment, .known 0⟩ = .noArticle894Basis .noLoss := by
  cases r <;> simp_all [compensation, transferDecision, factsConflict, Evidence.isConflict]

/-- 已排除因果时，损失数额缺证不妨碍否定本条依据。 -/
theorem no_causation_with_missing_loss :
    compensation ⟨.known true, .known .absent, .known false,
      .unresolved .missingEvidence⟩ = .noArticle894Basis .noCausation := by
  decide

/-- 800元验收：无约定时只切换因果；有许可或许可未覆盖另列。 -/
theorem acceptance_800_fen :
    compensation (knownFacts true .absent true 80000) = .liable 80000 ∧
    compensation (knownFacts true .absent false 80000) = .noArticle894Basis .noCausation ∧
    compensation (knownFacts true .permitsThisTransfer true 80000) =
      .noArticle894Basis .permittedTransfer ∧
    compensation (knownFacts true .doesNotPermitThisTransfer true 80000) = .liable 80000 := by
  decide

/-- 不空真：确有擅自转交且保管物损失800元，但本条赔偿依据不成立。 -/
theorem unauthorized_alone_insufficient :
    ∃ f : Facts, transferDecision f = .known .unauthorized ∧
      f.lossFen = .known 80000 ∧ compensation f = .noArticle894Basis .noCausation := by
  exact ⟨knownFacts true .absent false 80000, by decide⟩

/-- 缺证、冲突、待评价三类800元回归，不混同为无约定或零元。 -/
theorem distinct_review_reasons_800 :
    compensation ⟨.known true, .unresolved .missingEvidence, .known true, .known 80000⟩ =
      .needsReview .missingEvidence ∧
    compensation ⟨.known true, .known .absent, .unresolved .factConflict, .known 80000⟩ =
      .needsReview .factConflict ∧
    compensation ⟨.known true, .known .absent, .unresolved .needsAssessment, .known 80000⟩ =
      .needsReview .needsAssessment := by
  decide

/-- 一分钱不被丢弃；零分与800元相邻一分边界均以精确整数处理。 -/
theorem exact_cent_boundaries :
    article894Amount? (knownFacts true .absent false 0) = some 0 ∧
    article894Amount? (knownFacts true .absent true 1) = some 1 ∧
    article894Amount? (knownFacts true .absent true 79999) = some 79999 ∧
    article894Amount? (knownFacts true .absent true 80001) = some 80001 := by
  decide

/-- 主审计入口展示与内核验收相同的800元因果开关。 -/
def demoOutput : IO Unit := do
  IO.println "民法典第894条 / Article 894 (fen; other liability reserved)"
  for (label, f) in [
      ("无约定、因果成立 / no agreement, causal", knownFacts true .absent true 80000),
      ("无约定、因果排除 / no agreement, no causation", knownFacts true .absent false 80000),
      ("许可覆盖本次 / permission covers this transfer", knownFacts true .permitsThisTransfer true 80000),
      ("许可缺证 / permission evidence missing",
        ⟨.known true, .unresolved .missingEvidence, .known true, .known 80000⟩),
      ("因果待评价 / causation assessment pending",
        ⟨.known true, .known .absent, .unresolved .needsAssessment, .known 80000⟩)] do
    IO.println s!"{label}: {repr (transferDecision f)}; {repr (compensation f)}; {repr (article894Amount? f)}"

end CnLaw.Semantics.CustodyTransfer
