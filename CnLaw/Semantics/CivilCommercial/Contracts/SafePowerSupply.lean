import Init

/-!
# 《民法典》第 651 条：安全供电与致损因果 / Safe power supply and causal loss

法源：`corpus/civil_code_contracts.md` 第 707 行；2020 年 5 月 28 日通过，
2021 年 1 月 1 日起施行。官方核对文本：
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

第六百五十一条 供电人应当按照国家规定的供电质量标准和约定安全供电。供电人未按照国家规定的供电质量标准和约定安全供电，造成用电人损失的，应当承担赔偿责任。

本模块仅作第 651 条规则核验（#1557）。国家标准的适用版本、技术阈值、
测量事实、合同约定的效力和适用范围均由外部核定；不虚构电压或停电时长阈值。
`QualityFinding` 是在这些前提下对安全供电要求的履行认定，不是原始测量值。
双方要求须同时满足；一项已明确违反、另一项缺证时，仍能确认至少一项违反。
任何明示事实冲突优先交回复核，不用缺证代替合规，也不自动解决证据矛盾。

`CausationFinding.linked` 专指已认定的违反行为造成了本次用电人损失，
并非仅有停电、损失或时间先后。金额用整数分：800 元 = 80000 分。
因果已核定且违反成立时，即使损失金额缺证或待裁量，赔偿责任仍可成立，
但金额保持各自未决状态。`assessed` 是外部核定的本次损失，不是本条自动
裁定的最终赔偿额；可预见性、减损、过失相抵、其他抗辩和实际履行不在范围内。
合规与违反致损同时成立、零金钱损失与该项致损同时成立，均属于输入冲突。
零值边界限于本模块所核的金钱损失，不评价其他非金钱损害。

`notTriggered` 仅表示本条赔偿触发条件未成立，不表示全面免责或义务消灭。
第 652、653 条中断通知与抢修（#1386）不属于输入、证明或输出。
No legislative defect is alleged; fact finding and judicial assessment remain external.
-/

namespace CnLaw.Semantics.SafePowerSupply

/-- 对一项已确定适用的安全供电要求的四态认定。 -/
inductive QualityFinding where
  | compliant
  | violated
  | missingEvidence
  | conflictingEvidence
  deriving Repr, DecidableEq

/-- 已核实没有额外适用约定，与约定内容或履行事实缺证不同。 -/
inductive AgreementFinding where
  | noAdditionalTerms
  | assessed (finding : QualityFinding)
  deriving Repr, DecidableEq

/-- 违反安全供电要求与本次用电人金钱损失的因果事实；不由损失额推定。 -/
inductive CausationFinding where
  | linked
  | unrelated
  | missingEvidence
  | conflictingEvidence
  deriving Repr, DecidableEq

/-- 本次损失金额（分）；区分证据不足、待外部裁量核定和相互矛盾。 -/
inductive LossFinding where
  | assessed (amountFen : Nat)
  | missingEvidence
  | awaitingAssessment
  | conflictingEvidence
  deriving Repr, DecidableEq

/-- 第 651 条的局部结论；责任已成立时仍保留损失金额未决状态。 -/
inductive LiabilityOutcome where
  | compensationDuty (loss : LossFinding)
  | notTriggered
  | missingEvidence
  | conflictingEvidence
  deriving Repr, DecidableEq

/-- 所有现实定性均由外部证据评价或核定输入。 -/
structure SupplyFacts where
  nationalQuality : QualityFinding
  agreementQuality : AgreementFinding
  causation : CausationFinding
  loss : LossFinding
  deriving Repr, DecidableEq

/-- 无额外约定仅满足约定侧，不豁免国家质量要求。 -/
def agreementQuality : AgreementFinding → QualityFinding
  | .noAdditionalTerms => .compliant
  | .assessed q => q

/-- 两项要求并行适用：冲突优先，其次明确违反，再次合规，其余为缺证。 -/
def combineQuality : QualityFinding → QualityFinding → QualityFinding
  | .conflictingEvidence, _ | _, .conflictingEvidence => .conflictingEvidence
  | .violated, _ | _, .violated => .violated
  | .compliant, .compliant => .compliant
  | _, _ => .missingEvidence

/-- 义务履行状态独立于有无损失和因果关系。 -/
def supplyStatus (f : SupplyFacts) : QualityFinding :=
  combineQuality f.nationalQuality (agreementQuality f.agreementQuality)

/-- 局部责任规则：冲突阻断；明确否定要件不触发；必需要件缺证保持未决。
`linked` 已包含本次损失发生的外部认定，因此金额未决不否定责任成立。 -/
def evalLiability : QualityFinding → CausationFinding → LossFinding → LiabilityOutcome
  | .conflictingEvidence, _, _ | _, .conflictingEvidence, _ |
      _, _, .conflictingEvidence => .conflictingEvidence
  | .compliant, .linked, _ | _, .linked, .assessed 0 => .conflictingEvidence
  | .compliant, _, _ | _, .unrelated, _ | _, _, .assessed 0 => .notTriggered
  | .missingEvidence, _, _ | _, .missingEvidence, _ => .missingEvidence
  | .violated, .linked, loss => .compensationDuty loss

/-- 完整可执行入口，不从因果输入反推缺失的违反事实。 -/
def evaluate (f : SupplyFacts) : LiabilityOutcome :=
  evalLiability (supplyStatus f) f.causation f.loss

/-- 只提取责任成立分支中已核定的损失；不是最终裁判额或自动支付额。
其余分支返回 `none`，须与 `LiabilityOutcome` 一并读取，不得视为零元。 -/
def assessedLossFen : LiabilityOutcome → Option Nat
  | .compensationDuty (.assessed amount) => some amount
  | _ => none

/-- 两项合规是总体合规的充要条件。 -/
theorem quality_compliant_iff (n a : QualityFinding) :
    combineQuality n a = .compliant ↔ n = .compliant ∧ a = .compliant := by
  cases n <;> cases a <;> decide

/-- 违反要求至少一项明确违反且两项均没有明示冲突。 -/
theorem quality_violated_iff (n a : QualityFinding) :
    combineQuality n a = .violated ↔
      n ≠ .conflictingEvidence ∧ a ≠ .conflictingEvidence ∧
        (n = .violated ∨ a = .violated) := by
  cases n <;> cases a <;> decide

/-- 任一要求有相互矛盾的认定即保留冲突。 -/
theorem quality_conflict_iff (n a : QualityFinding) :
    combineQuality n a = .conflictingEvidence ↔
      n = .conflictingEvidence ∨ a = .conflictingEvidence := by
  cases n <;> cases a <;> decide

/-- 缺证并不等于合规；明确违反不因另一项缺证而消失。 -/
theorem quality_missing_iff (n a : QualityFinding) :
    combineQuality n a = .missingEvidence ↔
      (n = .missingEvidence ∧ (a = .compliant ∨ a = .missingEvidence)) ∨
      (n = .compliant ∧ a = .missingEvidence) := by
  cases n <;> cases a <;> decide

/-- 外部核实无额外约定时，仍须完整适用国家要求的四态判断。 -/
theorem no_agreement_preserves_national (n : QualityFinding) :
    combineQuality n (agreementQuality .noAdditionalTerms) = n := by
  cases n <;> rfl

/-- 两项要求无覆盖顺序，约定合规不能排除国家要求的违反。 -/
theorem quality_symmetric (n a : QualityFinding) :
    combineQuality n a = combineQuality a n := by
  cases n <;> cases a <;> rfl

/-- 一项明确违反时，另一项缺证不抹除违反；明示冲突仍优先。 -/
theorem established_breach_survives_other_missing (q : QualityFinding) :
    combineQuality .violated q =
      if q = .conflictingEvidence then .conflictingEvidence else .violated := by
  cases q <;> rfl

/-- 义务履行状态与因果、损失字段无关；损失为零不将违反变为合规。 -/
theorem supply_status_independent_of_damage (f : SupplyFacts)
    (c : CausationFinding) (l : LossFinding) :
    supplyStatus { f with causation := c, loss := l } = supplyStatus f := by
  rfl

/-- 已知正额损失下责任成立的完整充要条件。 -/
theorem assessed_duty_iff (q : QualityFinding) (c : CausationFinding)
    (l : LossFinding) (amount : Nat) :
    evalLiability q c l = .compensationDuty (.assessed amount) ↔
      q = .violated ∧ c = .linked ∧ l = .assessed amount ∧ 0 < amount := by
  cases q <;> cases c <;> cases l with
  | assessed n => cases n <;> simp [evalLiability] <;> omega
  | missingEvidence => simp [evalLiability]
  | awaitingAssessment => simp [evalLiability]
  | conflictingEvidence => simp [evalLiability]

/-- 完整入口中任何已核定责任结论都需要独立的违反与因果输入。 -/
theorem evaluate_assessed_duty_iff (f : SupplyFacts) (amount : Nat) :
    evaluate f = .compensationDuty (.assessed amount) ↔
      supplyStatus f = .violated ∧ f.causation = .linked ∧
        f.loss = .assessed amount ∧ 0 < amount := by
  exact assessed_duty_iff _ _ _ _

/-- 任意正额的因果切换：保持违反和金额不变，只切换因果。 -/
theorem causation_switch_all_positive (n : Nat) :
    evalLiability .violated .linked (.assessed (n + 1)) =
      .compensationDuty (.assessed (n + 1)) ∧
    evalLiability .violated .unrelated (.assessed (n + 1)) = .notTriggered := by
  constructor <;> rfl

/-- 无因果关系且没有明示冲突时，不触发本条责任，损失大小不改变该结论。 -/
theorem unrelated_not_triggered (q : QualityFinding) (l : LossFinding)
    (hq : q ≠ .conflictingEvidence) (hl : l ≠ .conflictingEvidence) :
    evalLiability q .unrelated l = .notTriggered := by
  cases q <;> cases l <;> simp_all [evalLiability]

/-- 缺失因果证据不能由任意正额损失代替。 -/
theorem missing_causation_pending (n : Nat) :
    evalLiability .violated .missingEvidence (.assessed (n + 1)) = .missingEvidence := by
  rfl

/-- 因果输入不能自动补齐缺失的供电违反认定。 -/
theorem missing_quality_pending (n : Nat) :
    evalLiability .missingEvidence .linked (.assessed (n + 1)) = .missingEvidence := by
  rfl

/-- 金额缺证与待裁量时，分别保留责任已成立但金额未决的两种状态。 -/
theorem unresolved_loss_preserved :
    evalLiability .violated .linked .missingEvidence =
      .compensationDuty .missingEvidence ∧
    evalLiability .violated .linked .awaitingAssessment =
      .compensationDuty .awaitingAssessment := by
  decide

/-- 所有输入均适用的缺证金额责任分支充要条件。 -/
theorem missing_loss_duty_iff (q : QualityFinding) (c : CausationFinding) :
    evalLiability q c .missingEvidence = .compensationDuty .missingEvidence ↔
      q = .violated ∧ c = .linked := by
  cases q <;> cases c <;> decide

/-- 所有输入均适用的待裁量金额责任分支充要条件。 -/
theorem awaiting_assessment_duty_iff (q : QualityFinding) (c : CausationFinding) :
    evalLiability q c .awaitingAssessment = .compensationDuty .awaitingAssessment ↔
      q = .violated ∧ c = .linked := by
  cases q <;> cases c <;> decide

/-- 任一要件明示冲突均阻断自动责任结论，包括其他要件已有否定认定时。 -/
theorem explicit_conflict_preserved (q : QualityFinding) (c : CausationFinding)
    (l : LossFinding)
    (h : q = .conflictingEvidence ∨ c = .conflictingEvidence ∨ l = .conflictingEvidence) :
    evalLiability q c l = .conflictingEvidence := by
  cases q <;> cases c <;> cases l <;> simp_all [evalLiability]

/-- 全面合规与该违反行为致损的肯定认定属于输入冲突，不自动作免责结论。 -/
theorem compliant_causal_claim_conflicts (l : LossFinding) :
    evalLiability .compliant .linked l = .conflictingEvidence := by
  cases l <;> rfl

/-- 认定造成了本次金钱损失而其核定金额为零，属于输入冲突。 -/
theorem zero_causal_loss_conflicts (q : QualityFinding) :
    evalLiability q .linked (.assessed 0) = .conflictingEvidence := by
  cases q <;> rfl

/-- 已知零损失、没有肯定致损或相反证据时，本条赔偿不触发。 -/
theorem zero_loss_not_triggered (q : QualityFinding) (c : CausationFinding)
    (hq : q ≠ .conflictingEvidence)
    (hc : c = .unrelated ∨ c = .missingEvidence) :
    evalLiability q c (.assessed 0) = .notTriggered := by
  cases q <;> cases c <;> simp_all [evalLiability]

/-- 提取到确定损失额的充要条件；金额不取整到元，也不从缺证默认为零。 -/
theorem assessed_loss_projection_iff (q : QualityFinding) (c : CausationFinding)
    (l : LossFinding) (amount : Nat) :
    assessedLossFen (evalLiability q c l) = some amount ↔
      q = .violated ∧ c = .linked ∧ l = .assessed amount ∧ 0 < amount := by
  cases q <;> cases c <;> cases l with
  | assessed n => cases n <;> simp [evalLiability, assessedLossFen] <;> omega
  | missingEvidence => simp [evalLiability, assessedLossFen]
  | awaitingAssessment => simp [evalLiability, assessedLossFen]
  | conflictingEvidence => simp [evalLiability, assessedLossFen]

/-- 责任已成立但金额未决时，不能提取任何确定金额。 -/
theorem unresolved_amount_not_defaulted (q : QualityFinding) (c : CausationFinding) :
    assessedLossFen (evalLiability q c .missingEvidence) = none ∧
    assessedLossFen (evalLiability q c .awaitingAssessment) = none := by
  cases q <;> cases c <;> decide

/-- 两种未决金额状态不是同一事实，也都不同于已核定零元。 -/
theorem evidence_assessment_and_zero_distinct :
    LossFinding.missingEvidence ≠ .awaitingAssessment ∧
    LossFinding.missingEvidence ≠ .assessed 0 ∧
    LossFinding.awaitingAssessment ≠ .assessed 0 := by
  decide

/-- 固定 800 元算例；输入只改变因果，保持国家要求违反、约定合规和损失额不变。 -/
def fixedLossCase (c : CausationFinding) : SupplyFacts :=
  ⟨.violated, .assessed .compliant, c, .assessed 80000⟩

/-- #1557 验收：固定 800 元的四态因果切换。 -/
theorem fixed_800_causation_cases :
    evaluate (fixedLossCase .linked) = .compensationDuty (.assessed 80000) ∧
    evaluate (fixedLossCase .unrelated) = .notTriggered ∧
    evaluate (fixedLossCase .missingEvidence) = .missingEvidence ∧
    evaluate (fixedLossCase .conflictingEvidence) = .conflictingEvidence := by
  decide

/-- 合规、仅约定违反、国家侧缺证、证据冲突以及无额外约定的不同结果。 -/
theorem quality_acceptance_cases :
    evaluate ⟨.compliant, .assessed .compliant, .unrelated, .assessed 80000⟩ = .notTriggered ∧
    evaluate ⟨.compliant, .assessed .violated, .linked, .assessed 80000⟩ =
      .compensationDuty (.assessed 80000) ∧
    evaluate ⟨.missingEvidence, .assessed .compliant, .linked, .assessed 80000⟩ = .missingEvidence ∧
    evaluate ⟨.conflictingEvidence, .assessed .compliant, .unrelated, .assessed 80000⟩ =
      .conflictingEvidence ∧
    supplyStatus ⟨.compliant, .noAdditionalTerms, .unrelated, .assessed 80000⟩ = .compliant ∧
    supplyStatus ⟨.compliant, .assessed .missingEvidence, .unrelated, .assessed 80000⟩ =
      .missingEvidence := by
  decide

/-- 两项要求没有相互覆盖：单侧违反、双侧违反与一侧缺证均可区分。 -/
theorem independent_requirements_cases :
    combineQuality .violated .compliant = .violated ∧
    combineQuality .compliant .violated = .violated ∧
    combineQuality .violated .violated = .violated ∧
    combineQuality .violated .missingEvidence = .violated ∧
    combineQuality .missingEvidence .violated = .violated ∧
    combineQuality .violated .conflictingEvidence = .conflictingEvidence := by
  decide

/-- 零分与一分边界、金额未决及跨字段矛盾均有可执行见证。 -/
theorem zero_one_and_unresolved_cases :
    evalLiability .violated .unrelated (.assessed 0) = .notTriggered ∧
    evalLiability .violated .linked (.assessed 0) = .conflictingEvidence ∧
    evalLiability .violated .linked (.assessed 1) = .compensationDuty (.assessed 1) ∧
    evalLiability .compliant .linked (.assessed 80000) = .conflictingEvidence ∧
    assessedLossFen (evalLiability .violated .linked .missingEvidence) = none ∧
    assessedLossFen (evalLiability .violated .linked .awaitingAssessment) = none := by
  decide

/-- 非空性：四种责任状态各有事实见证；正额分支不存在空真前提。 -/
theorem all_outcomes_inhabited :
    (∃ f, evaluate f = .compensationDuty (.assessed 80000)) ∧
    (∃ f, evaluate f = .notTriggered) ∧
    (∃ f, evaluate f = .missingEvidence) ∧
    (∃ f, evaluate f = .conflictingEvidence) := by
  exact ⟨⟨fixedLossCase .linked, rfl⟩,
    ⟨fixedLossCase .unrelated, rfl⟩,
    ⟨fixedLossCase .missingEvidence, rfl⟩,
    ⟨fixedLossCase .conflictingEvidence, rfl⟩⟩

/-- 每一个正整数分值均可实现，尤其包含一分钱；不是有限枚举代替全称证明。 -/
theorem every_positive_amount_inhabited (n : Nat) :
    ∃ f, evaluate f = .compensationDuty (.assessed (n + 1)) := by
  exact ⟨⟨.violated, .noAdditionalTerms, .linked, .assessed (n + 1)⟩, rfl⟩

/-- 审计程序入口：义务状态与责任状态分别展示。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第651条安全供电：固定损失800元（80000分），仅切换因果"
  for c in [CausationFinding.linked, .unrelated, .missingEvidence, .conflictingEvidence] do
    IO.println s!"    - 因果={repr c}; 供电状态={repr (supplyStatus (fixedLossCase c))}; 本条责任={repr (evaluate (fixedLossCase c))}"
  IO.println "    已核定损失不是自动裁判额；金额缺证与待裁量分别保留；不处理中断通知和抢修。"

end CnLaw.Semantics.SafePowerSupply
