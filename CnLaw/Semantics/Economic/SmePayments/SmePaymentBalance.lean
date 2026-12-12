import Init

/-!
# 中小企业采购款的无争议余额与迟延理由

《保障中小企业款项支付条例》（国务院令第802号修订，2025-06-01施行）第14、15条。
适用主体、版本与普通境内采购范围均由外部核定，军队采购及另有特别规定的情形除外。
到期日及顺延由外部核定。各金额以整数分计，核对时点及逐项付款归属由外部确认。
-/

namespace CnLaw.SmeBalance

inductive LineStatus where
  /-- `due` 为核对时点已到期与否，`attributedPaidFen` 为经核实可冲抵本项的实付合计。
  `none` 表示相应事实待核，`some 0` 表示确认无可冲抵的实付金额。 -/
  | undisputed (due : Option Bool) (attributedPaidFen : Option Nat)
  /-- 按第15条核实该争议是否不影响其他部分的履行。 -/
  | disputed (doesNotAffectOtherPerformance : Option Bool)
  deriving Repr

structure Line where
  amountFen : Nat
  status : LineStatus
  deriving Repr

inductive BalanceIssue where
  | dueUnverified
  | attributionUnverified
  | overpayment
  | disputeEffectUnverified
  | disputeAffectsOtherPerformance
  deriving Repr, DecidableEq

/-- 核对单项计入的余额。单项超付交复核，跨项冲抵须先由外部确认付款归属。 -/
def assessLine (line : Line) : Except BalanceIssue Nat :=
  match line.status with
  | .undisputed none _ => .error .dueUnverified
  | .undisputed (some false) _ => .ok 0
  | .undisputed (some true) none => .error .attributionUnverified
  | .undisputed (some true) (some paid) =>
    if paid ≤ line.amountFen then .ok (line.amountFen - paid) else .error .overpayment
  | .disputed none => .error .disputeEffectUnverified
  | .disputed (some false) => .error .disputeAffectsOtherPerformance
  | .disputed (some true) => .ok 0

/-- 汇总已到期、无争议的余额。需要复核时返回明细顺序中的首个问题。 -/
def assessBalance : List Line → Except BalanceIssue Nat
  | [] => .ok 0
  | line :: rest => do
    let balance ← assessLine line
    let remaining ← assessBalance rest
    pure (balance + remaining)

theorem undisputed_due_balance_iff (amount paid balance : Nat) :
    assessLine ⟨amount, .undisputed (some true) (some paid)⟩ = .ok balance ↔
      paid + balance = amount := by
  by_cases h : paid ≤ amount <;> simp [assessLine, h] <;> omega

theorem overpayment_iff (amount paid : Nat) :
    assessLine ⟨amount, .undisputed (some true) (some paid)⟩ = .error .overpayment ↔
      amount < paid := by
  by_cases h : paid ≤ amount <;> simp [assessLine, h] <;> omega

theorem due_and_attribution_boundaries (amount : Nat) (paid : Option Nat) :
    assessLine ⟨amount, .undisputed none paid⟩ = .error .dueUnverified ∧
    assessLine ⟨amount, .undisputed (some false) paid⟩ = .ok 0 ∧
    assessLine ⟨amount, .undisputed (some true) none⟩ = .error .attributionUnverified :=
  ⟨rfl, rfl, rfl⟩

theorem dispute_effect_boundaries (amount : Nat) :
    assessLine ⟨amount, .disputed none⟩ = .error .disputeEffectUnverified ∧
    assessLine ⟨amount, .disputed (some false)⟩ = .error .disputeAffectsOtherPerformance ∧
    assessLine ⟨amount, .disputed (some true)⟩ = .ok 0 :=
  ⟨rfl, rfl, rfl⟩

theorem balance_cons_ok_iff (line : Line) (rest : List Line) (total : Nat) :
    assessBalance (line :: rest) = .ok total ↔
      ∃ headBalance tailBalance, assessLine line = .ok headBalance ∧
        assessBalance rest = .ok tailBalance ∧ headBalance + tailBalance = total := by
  cases h : assessLine line <;> cases t : assessBalance rest <;>
    simp [assessBalance, h, t, bind, Except.bind, pure, Except.pure]

theorem balance_exists_iff (lines : List Line) :
    (∃ total, assessBalance lines = .ok total) ↔
      ∀ line ∈ lines, ∃ balance, assessLine line = .ok balance := by
  induction lines with
  | nil => simp [assessBalance]
  | cons line rest ih =>
    constructor
    · rintro ⟨total, ht⟩ item hi
      obtain ⟨headBalance, tailBalance, hh, hr, _⟩ := (balance_cons_ok_iff line rest total).mp ht
      rcases List.mem_cons.mp hi with rfl | hm
      · exact ⟨headBalance, hh⟩
      · exact ih.mp ⟨tailBalance, hr⟩ item hm
    · intro h
      obtain ⟨headBalance, hh⟩ := h line (List.mem_cons_self ..)
      obtain ⟨tailBalance, hr⟩ := ih.mpr fun item hi => h item (List.mem_cons_of_mem _ hi)
      exact ⟨headBalance + tailBalance, (balance_cons_ok_iff _ _ _).mpr
        ⟨headBalance, tailBalance, hh, hr, rfl⟩⟩

/-- 在任意位置改变独立争议项金额，汇总结果保持一致。 -/
theorem independent_dispute_amount_irrelevant (before after : List Line) (amount other : Nat) :
    assessBalance (before ++ (⟨amount, .disputed (some true)⟩ :: after)) =
    assessBalance (before ++ (⟨other, .disputed (some true)⟩ :: after)) := by
  induction before with
  | nil => rfl
  | cons line rest ih => simp only [List.cons_append, assessBalance, ih]

inductive DelayReason where
  | legalRepresentativeChange
  | principalPersonChange
  | internalPaymentProcess
  | awaitCompletionAcceptanceFiling (contractAgreed : Option Bool)
  | awaitFinalAccountsAudit (contractAgreed : Option Bool)
  deriving Repr, DecidableEq

inductive DelayAssessment where
  | barredByArticle14
  | agreementUnverified
  /-- 已核实合同中存在相应约定，约定效力和适用仍须核定。 -/
  | agreementRequiresReview
  deriving Repr, DecidableEq

/-- 第14条对所列拒付或迟延理由的单项核验。 -/
def assessDelayReason : DelayReason → DelayAssessment
  | .legalRepresentativeChange | .principalPersonChange | .internalPaymentProcess =>
    .barredByArticle14
  | .awaitCompletionAcceptanceFiling (some false) | .awaitFinalAccountsAudit (some false) =>
    .barredByArticle14
  | .awaitCompletionAcceptanceFiling none | .awaitFinalAccountsAudit none =>
    .agreementUnverified
  | .awaitCompletionAcceptanceFiling (some true) | .awaitFinalAccountsAudit (some true) =>
    .agreementRequiresReview

theorem delay_reason_barred_iff (reason : DelayReason) :
    assessDelayReason reason = .barredByArticle14 ↔
      reason = .legalRepresentativeChange ∨ reason = .principalPersonChange ∨
      reason = .internalPaymentProcess ∨
      reason = .awaitCompletionAcceptanceFiling (some false) ∨
      reason = .awaitFinalAccountsAudit (some false) := by
  cases reason with
  | awaitCompletionAcceptanceFiling agreed | awaitFinalAccountsAudit agreed =>
    cases agreed with
    | none => decide
    | some agreed => cases agreed <;> decide
  | _ => decide

theorem delay_agreement_requires_review_iff (reason : DelayReason) :
    assessDelayReason reason = .agreementRequiresReview ↔
      reason = .awaitCompletionAcceptanceFiling (some true) ∨
      reason = .awaitFinalAccountsAudit (some true) := by
  cases reason with
  | awaitCompletionAcceptanceFiling agreed | awaitFinalAccountsAudit agreed =>
    cases agreed with
    | none => decide
    | some agreed => cases agreed <;> decide
  | _ => decide

theorem delay_agreement_unverified_iff (reason : DelayReason) :
    assessDelayReason reason = .agreementUnverified ↔
      reason = .awaitCompletionAcceptanceFiling none ∨
      reason = .awaitFinalAccountsAudit none := by
  cases reason with
  | awaitCompletionAcceptanceFiling agreed | awaitFinalAccountsAudit agreed =>
    cases agreed with
    | none => decide
    | some agreed => cases agreed <;> decide
  | _ => decide

example :
    assessBalance [⟨80000000, .undisputed (some true) (some 30000000)⟩,
      ⟨20000000, .disputed (some true)⟩] = .ok 50000000 := rfl

example :
    assessBalance [⟨80000000, .undisputed (some true) (some 80000001)⟩,
      ⟨20000000, .undisputed (some true) (some 0)⟩] = .error .overpayment := rfl

example :
    assessBalance [⟨80000000, .undisputed (some true) none⟩,
      ⟨20000000, .disputed (some true)⟩] = .error .attributionUnverified := rfl

example :
    assessBalance [⟨80000000, .undisputed (some true) (some 30000000)⟩,
      ⟨20000000, .disputed (some false)⟩] = .error .disputeAffectsOtherPerformance := rfl

end CnLaw.SmeBalance
