import Init.Omega

/-!
# 《民法典》第 628 条：买卖价款支付时点与实际收取

官方文本（2021-01-01 起施行），对照 `corpus/civil_code_contracts.md`：
“买受人应当按照约定的时间支付价款。对支付时间没有约定或者约定不明确，依据本法第五百一十条的规定仍不能确定的，买受人应当在收到标的物或者提取标的物单证的同时支付。”

仅核验已经确认适用本条的一笔价款的付款时点。`Nat` 时间是外部统一、精确排序的
时点编号，不把同一天内的不同时刻合并，也不设置法定宽限日数。
`known none` 表示已经查明本层不能确定时间；不是缺少证据。
第 510 条结果须经过补充协议、不能达成补充协议后的相关条款或交易习惯核查。
约定效力、收取主体、单证是否确属提取标的物单证及需裁量的事实定性均由外部认定。

收取记录中的 `known none` 表示已查明截至评估时点该途径尚未收取；`known (some t)`
是实际收取时间，可用于回看早于 t 的评估时点。两种收取途径是“或”关系：任一
无矛盾的已确认收取足以证明时点已到达，另一途径未决不否定这个充分依据。
没有这种充分依据时，依次保留事实冲突、待外部评价、缺证、已确认未到达。
发出信息单列但不代替实际收取。金额证据原样保留为整数分，不据时点判断生成欠款、
已付款、违约或利息结论；不建模第 627 条付款地点、分期及履行抗辩。
本模块是现行规则核验，不登记立法缺陷。
-/

namespace CnLaw.Semantics.SalePaymentTime

/-- 已核事实、缺证、相互冲突的材料和待外部评价分别编码。 -/
inductive Evidence (α : Type) where
  | known (value : α)
  | missing
  | conflict
  | needsAssessment
  deriving Repr, DecidableEq

/-- 核验停止的层级，不表示未知约定已被认定存在。 -/
inductive Stage where
  | agreement
  | article510
  | receipt
  deriving Repr, DecidableEq

inductive Status where
  | reached
  | notReached
  | missingEvidence
  | conflictingEvidence
  | needsAssessment
  deriving Repr, DecidableEq

structure Decision where
  stage : Stage
  status : Status
  deriving Repr, DecidableEq

structure Facts where
  agreedTime : Evidence (Option Nat)
  article510Time : Evidence (Option Nat)
  goodsReceived : Evidence (Option Nat)
  documentsReceived : Evidence (Option Nat)
  goodsDispatched : Bool
  documentsDispatched : Bool
  priceFen : Evidence Nat
  deriving Repr, DecidableEq

/-- 仅比较已经核定的时点，等号包含在“已达时点”内。 -/
def atTime (now due : Nat) : Status :=
  if due ≤ now then .reached else .notReached

def receiptStatus (now : Nat) : Evidence (Option Nat) → Status
  | .known (some t) => atTime now t
  | .known none => .notReached
  | .missing => .missingEvidence
  | .conflict => .conflictingEvidence
  | .needsAssessment => .needsAssessment

/-- 充分收取证据采用析取；不足以证明收取时才保留必要的未决事实。 -/
def eitherReceipt : Status → Status → Status
  | .reached, _ | _, .reached => .reached
  | .conflictingEvidence, _ | _, .conflictingEvidence => .conflictingEvidence
  | .needsAssessment, _ | _, .needsAssessment => .needsAssessment
  | .missingEvidence, _ | _, .missingEvidence => .missingEvidence
  | .notReached, .notReached => .notReached

def defaultReceipt (now : Nat) (f : Facts) : Decision :=
  ⟨.receipt, eitherReceipt (receiptStatus now f.goodsReceived)
    (receiptStatus now f.documentsReceived)⟩

/-- 严格依约定、第 510 条、实际收取的顺序核对，不越过未决的高位证据。 -/
def resolveTime (now : Nat) (f : Facts) : Decision :=
  match f.agreedTime with
  | .known (some t) => ⟨.agreement, atTime now t⟩
  | .missing => ⟨.agreement, .missingEvidence⟩
  | .conflict => ⟨.agreement, .conflictingEvidence⟩
  | .needsAssessment => ⟨.agreement, .needsAssessment⟩
  | .known none =>
    match f.article510Time with
    | .known (some t) => ⟨.article510, atTime now t⟩
    | .missing => ⟨.article510, .missingEvidence⟩
    | .conflict => ⟨.article510, .conflictingEvidence⟩
    | .needsAssessment => ⟨.article510, .needsAssessment⟩
    | .known none => defaultReceipt now f

/-- 金额事实与付款时点分开报告：到达时点不补造金额，也不证明未付款。 -/
structure Assessment where
  timing : Decision
  priceFen : Evidence Nat
  deriving Repr, DecidableEq

def assess (now : Nat) (f : Facts) : Assessment :=
  ⟨resolveTime now f, f.priceFen⟩

theorem atTime_reached_iff (now due : Nat) :
    atTime now due = .reached ↔ due ≤ now := by
  simp [atTime]

theorem atTime_notReached_iff (now due : Nat) :
    atTime now due = .notReached ↔ now < due := by
  simp [atTime, Nat.not_le]

theorem receiptStatus_reached_iff (now : Nat) (e : Evidence (Option Nat)) :
    receiptStatus now e = .reached ↔
      ∃ t, e = .known (some t) ∧ t ≤ now := by
  cases e with
  | known value => cases value <;> simp [receiptStatus, atTime]
  | missing => simp [receiptStatus]
  | conflict => simp [receiptStatus]
  | needsAssessment => simp [receiptStatus]

theorem eitherReceipt_reached_iff (goods documents : Status) :
    eitherReceipt goods documents = .reached ↔
      goods = .reached ∨ documents = .reached := by
  cases goods <;> cases documents <;> decide

theorem eitherReceipt_notReached_iff (goods documents : Status) :
    eitherReceipt goods documents = .notReached ↔
      goods = .notReached ∧ documents = .notReached := by
  cases goods <;> cases documents <;> decide

/-- 缺证、冲突、待评价之间的优先报告只在没有充分收取证据时发生。 -/
theorem eitherReceipt_unresolved_states (other : Status) (h : other ≠ .reached) :
    eitherReceipt .conflictingEvidence other = .conflictingEvidence ∧
    eitherReceipt .needsAssessment .notReached = .needsAssessment ∧
    eitherReceipt .missingEvidence .notReached = .missingEvidence := by
  cases other <;> simp_all [eitherReceipt]

theorem art628_agreement_priority (now t : Nat) (f : Facts)
    (h : f.agreedTime = .known (some t)) :
    resolveTime now f = ⟨.agreement, atTime now t⟩ := by
  simp [resolveTime, h]

theorem art628_article510_priority (now t : Nat) (f : Facts)
    (ha : f.agreedTime = .known none)
    (hs : f.article510Time = .known (some t)) :
    resolveTime now f = ⟨.article510, atTime now t⟩ := by
  simp [resolveTime, ha, hs]

theorem art628_default_requires_both_checks (now : Nat) (f : Facts) :
    (resolveTime now f).stage = .receipt ↔
      f.agreedTime = .known none ∧ f.article510Time = .known none := by
  cases ha : f.agreedTime with
  | known value =>
    cases value with
    | some t => simp [resolveTime, ha]
    | none =>
      cases hs : f.article510Time with
      | known value => cases value <;> simp [resolveTime, ha, hs, defaultReceipt]
      | missing => simp [resolveTime, ha, hs]
      | conflict => simp [resolveTime, ha, hs]
      | needsAssessment => simp [resolveTime, ha, hs]
  | missing => simp [resolveTime, ha]
  | conflict => simp [resolveTime, ha]
  | needsAssessment => simp [resolveTime, ha]

theorem art628_agreement_unresolved_stops (now : Nat) (f : Facts) :
    resolveTime now {f with agreedTime := .missing} =
      ⟨.agreement, .missingEvidence⟩ ∧
    resolveTime now {f with agreedTime := .conflict} =
      ⟨.agreement, .conflictingEvidence⟩ ∧
    resolveTime now {f with agreedTime := .needsAssessment} =
      ⟨.agreement, .needsAssessment⟩ := by
  exact ⟨rfl, rfl, rfl⟩

theorem art628_article510_unresolved_stops (now : Nat) (f : Facts)
    (ha : f.agreedTime = .known none) :
    resolveTime now {f with article510Time := .missing} =
      ⟨.article510, .missingEvidence⟩ ∧
    resolveTime now {f with article510Time := .conflict} =
      ⟨.article510, .conflictingEvidence⟩ ∧
    resolveTime now {f with article510Time := .needsAssessment} =
      ⟨.article510, .needsAssessment⟩ := by
  simp [resolveTime, ha]

/-- 三条付款时点路径的完整充要条件，不以缺证推出时点到达。 -/
theorem art628_reached_iff (now : Nat) (f : Facts) :
    (resolveTime now f).status = .reached ↔
      (∃ t, f.agreedTime = .known (some t) ∧ t ≤ now) ∨
      (f.agreedTime = .known none ∧
        ∃ t, f.article510Time = .known (some t) ∧ t ≤ now) ∨
      (f.agreedTime = .known none ∧ f.article510Time = .known none ∧
        ((∃ t, f.goodsReceived = .known (some t) ∧ t ≤ now) ∨
         (∃ t, f.documentsReceived = .known (some t) ∧ t ≤ now))) := by
  cases ha : f.agreedTime with
  | known value =>
    cases value with
    | some t => simp [resolveTime, ha, atTime]
    | none =>
      cases hs : f.article510Time with
      | known value =>
        cases value <;>
          simp [resolveTime, ha, hs, atTime, defaultReceipt,
            eitherReceipt_reached_iff, receiptStatus_reached_iff]
      | missing => simp [resolveTime, ha, hs]
      | conflict => simp [resolveTime, ha, hs]
      | needsAssessment => simp [resolveTime, ha, hs]
  | missing => simp [resolveTime, ha]
  | conflict => simp [resolveTime, ha]
  | needsAssessment => simp [resolveTime, ha]

theorem art628_either_actual_receipt_suffices (now t : Nat) (f : Facts)
    (ha : f.agreedTime = .known none) (hs : f.article510Time = .known none)
    (hr : f.goodsReceived = .known (some t) ∨
      f.documentsReceived = .known (some t)) (ht : t ≤ now) :
    resolveTime now f = ⟨.receipt, .reached⟩ := by
  have h : eitherReceipt (receiptStatus now f.goodsReceived)
      (receiptStatus now f.documentsReceived) = .reached := by
    apply (eitherReceipt_reached_iff _ _).mpr
    rcases hr with hg | hd
    · exact Or.inl ((receiptStatus_reached_iff _ _).mpr ⟨t, hg, ht⟩)
    · exact Or.inr ((receiptStatus_reached_iff _ _).mpr ⟨t, hd, ht⟩)
  simp [resolveTime, ha, hs, defaultReceipt, h]

theorem art628_receipt_absence_and_unresolved (now : Nat) (f : Facts)
    (ha : f.agreedTime = .known none) (hs : f.article510Time = .known none) :
    resolveTime now {f with goodsReceived := .known none, documentsReceived := .known none} =
      ⟨.receipt, .notReached⟩ ∧
    resolveTime now {f with goodsReceived := .missing, documentsReceived := .known none} =
      ⟨.receipt, .missingEvidence⟩ ∧
    resolveTime now {f with goodsReceived := .conflict, documentsReceived := .missing} =
      ⟨.receipt, .conflictingEvidence⟩ ∧
    resolveTime now {f with goodsReceived := .needsAssessment, documentsReceived := .missing} =
      ⟨.receipt, .needsAssessment⟩ := by
  simp [resolveTime, ha, hs, defaultReceipt, receiptStatus, eitherReceipt]

theorem art628_dispatch_is_not_receipt (now : Nat) (f : Facts) (goods documents : Bool) :
    resolveTime now {f with goodsDispatched := goods, documentsDispatched := documents} =
      resolveTime now f := by
  rfl

/-- 在约定及证据保持不变的同一模型中，已达时点随评估时点前进而保持。 -/
theorem art628_reached_persists (now later : Nat) (f : Facts) (h : now ≤ later)
    (hr : (resolveTime now f).status = .reached) :
    (resolveTime later f).status = .reached := by
  rw [art628_reached_iff] at hr ⊢
  rcases hr with ⟨t, ha, ht⟩ | ⟨ha, t, hs, ht⟩ | ⟨ha, hs, hreceipt⟩
  · exact Or.inl ⟨t, ha, Nat.le_trans ht h⟩
  · exact Or.inr (Or.inl ⟨ha, t, hs, Nat.le_trans ht h⟩)
  · refine Or.inr (Or.inr ⟨ha, hs, ?_⟩)
    rcases hreceipt with ⟨t, hg, ht⟩ | ⟨t, hd, ht⟩
    · exact Or.inl ⟨t, hg, Nat.le_trans ht h⟩
    · exact Or.inr ⟨t, hd, Nat.le_trans ht h⟩

theorem art628_price_evidence_preserved (now : Nat) (f : Facts) :
    (assess now f).priceFen = f.priceFen := by
  rfl

theorem art628_price_does_not_determine_time (now : Nat) (f : Facts) (price : Evidence Nat) :
    (assess now {f with priceFen := price}).timing = (assess now f).timing := by
  rfl

theorem art628_zero_one_and_unknown_price (now : Nat) (f : Facts) :
    (assess now {f with priceFen := .known 0}).priceFen = .known 0 ∧
    (assess now {f with priceFen := .known 1}).priceFen = .known 1 ∧
    (assess now {f with priceFen := .missing}).priceFen = .missing ∧
    (assess now {f with priceFen := .conflict}).priceFen = .conflict ∧
    (assess now {f with priceFen := .needsAssessment}).priceFen = .needsAssessment := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- 参数化正常输入：两层均已核查，标的物在 t 实际收到，单证尚未收到。 -/
def receivedGoods (t price : Nat) : Facts :=
  ⟨.known none, .known none, .known (some t), .known none, true, false, .known price⟩

/-- 任意非负整数时点与分值都有真正满足兜底前提的实例。 -/
theorem art628_nonempty_default (t price : Nat) :
    ∃ f : Facts, f.agreedTime = .known none ∧ f.article510Time = .known none ∧
      f.goodsReceived = .known (some t) ∧
      assess t f = ⟨⟨.receipt, .reached⟩, .known price⟩ := by
  refine ⟨receivedGoods t price, rfl, rfl, rfl, ?_⟩
  simp [assess, resolveTime, receivedGoods, defaultReceipt, receiptStatus, atTime, eitherReceipt]

/-- 三个正常分支均有可满足见证；不把全称命题建在空域上。 -/
theorem art628_nonempty_priority_paths (t price : Nat) :
    (∃ f : Facts, f.agreedTime = .known (some t) ∧
      assess t f = ⟨⟨.agreement, .reached⟩, .known price⟩) ∧
    (∃ f : Facts, f.agreedTime = .known none ∧ f.article510Time = .known (some t) ∧
      assess t f = ⟨⟨.article510, .reached⟩, .known price⟩) := by
  constructor
  · refine ⟨{receivedGoods t price with agreedTime := .known (some t)}, rfl, ?_⟩
    simp [assess, resolveTime, receivedGoods, atTime]
  · refine ⟨{receivedGoods t price with article510Time := .known (some t)}, rfl, rfl, ?_⟩
    simp [assess, resolveTime, receivedGoods, atTime]

theorem art628_exact_boundary (t price : Nat) :
    resolveTime t (receivedGoods (t + 1) price) = ⟨.receipt, .notReached⟩ ∧
    resolveTime (t + 1) (receivedGoods (t + 1) price) = ⟨.receipt, .reached⟩ ∧
    resolveTime (t + 2) (receivedGoods (t + 1) price) = ⟨.receipt, .reached⟩ := by
  have hbefore : ¬ t + 1 ≤ t := by omega
  have hafter : t + 1 ≤ t + 2 := by omega
  simp [resolveTime, receivedGoods, defaultReceipt, receiptStatus, atTime,
    eitherReceipt, hbefore, hafter]

/-- 正常、提前收取不能提前约定、510 优先、单证替代及“或”关系的具体回归。 -/
theorem art628_acceptance_priority_and_receipt :
    resolveTime 19 (receivedGoods 20 80000) = ⟨.receipt, .notReached⟩ ∧
    resolveTime 20 (receivedGoods 20 80000) = ⟨.receipt, .reached⟩ ∧
    resolveTime 21 (receivedGoods 20 80000) = ⟨.receipt, .reached⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with
      agreedTime := .known (some 30)
      article510Time := .known (some 25)} = ⟨.agreement, .notReached⟩ ∧
    resolveTime 30 {receivedGoods 40 80000 with agreedTime := .known (some 30)} =
      ⟨.agreement, .reached⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with article510Time := .known (some 25)} =
      ⟨.article510, .notReached⟩ ∧
    resolveTime 25 {receivedGoods 40 80000 with article510Time := .known (some 25)} =
      ⟨.article510, .reached⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with
      goodsReceived := .known none
      documentsReceived := .known (some 20)} = ⟨.receipt, .reached⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with documentsReceived := .missing} =
      ⟨.receipt, .reached⟩ ∧
    resolveTime 19 {receivedGoods 20 80000 with documentsReceived := .missing} =
      ⟨.receipt, .missingEvidence⟩ := by
  decide

/-- 仅发出、尚未收取、缺证、冲突、待评价的不同输出，不把缺证归零或当作已到期。 -/
theorem art628_acceptance_unresolved :
    resolveTime 20 {receivedGoods 20 80000 with
      goodsReceived := .missing
      documentsReceived := .missing
      documentsDispatched := true} =
      ⟨.receipt, .missingEvidence⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with
      goodsReceived := .known none
      documentsDispatched := true} = ⟨.receipt, .notReached⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with agreedTime := .missing} =
      ⟨.agreement, .missingEvidence⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with article510Time := .missing} =
      ⟨.article510, .missingEvidence⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with agreedTime := .conflict} =
      ⟨.agreement, .conflictingEvidence⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with goodsReceived := .conflict} =
      ⟨.receipt, .conflictingEvidence⟩ ∧
    resolveTime 20 {receivedGoods 20 80000 with goodsReceived := .needsAssessment} =
      ⟨.receipt, .needsAssessment⟩ ∧
    assess 20 {receivedGoods 20 80000 with priceFen := .missing} =
      ⟨⟨.receipt, .reached⟩, .missing⟩ := by
  decide

def demoOutput : IO Unit := do
  IO.println "民法典第628条 / Article 628: payment time; price evidence in fen"
  for now in [19, 20, 21] do
    IO.println s!"goods received at 20, evaluate {now}: {repr (assess now (receivedGoods 20 80000))}"
  IO.println s!"agreed time 30: {repr (assess 20 {receivedGoods 20 80000 with agreedTime := .known (some 30)})}"
  IO.println s!"Article 510 time 25: {repr (assess 20 {receivedGoods 20 80000 with article510Time := .known (some 25)})}"
  IO.println s!"documents received: {repr (assess 20 {receivedGoods 20 80000 with goodsReceived := .known none, documentsReceived := .known (some 20)})}"
  IO.println s!"dispatch only: {repr (assess 20 {receivedGoods 20 80000 with goodsReceived := .missing, documentsReceived := .missing, documentsDispatched := true})}"

end CnLaw.Semantics.SalePaymentTime
