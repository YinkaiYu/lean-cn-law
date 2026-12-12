import CnLaw.Generated.Economic.SmePaymentRegulation

/-!
# 保障中小企业款项支付条例（国务院令第802号）第2、3、9、10条

本模块限于已经核定适用2025年6月1日起施行的修订条例的境内普通采购，
按合同订立时的企业规模类型分类。军队采购（第36条第2款）及另有特别规定（第9条第3款、第10条第2款）的情形交由外部核定。
第3条的主动告知义务与企业规模分类分别核定，本模块仅按已核定的规模分类。

第9条第2款的第三方付款条件检查与法释〔2024〕11号所涉合同条款效力及
裁判确定的付款期限和违约责任分别处理。后者需要个案法学判断，由本模块外核定。
日期使用同一时间轴上的连续自然日序，零日表示即期约定。起算日与期限日数
确定后，适用的顺延日期由调用方核定。第7条一般交易条件合理性另行核定。
-/

namespace CnLaw.SmePayment

open CnLaw.Generated.SmePaymentRegulation in
/-- 同专题五项核验使用同一施行版本，核对条号、效力与分款结构。 -/
theorem source_provisions :
    statute.effectiveDate = "2025-06-01" ∧
    [sec_2, sec_3, sec_9, sec_10, sec_14, sec_15, sec_16, sec_17,
      sec_24, sec_25, sec_36, sec_37].map (fun s => (s.articleNo, s.status, s.subs.length)) =
      [(2, .inForce, 1), (3, .inForce, 2), (9, .inForce, 4), (10, .inForce, 2),
       (14, .inForce, 1), (15, .inForce, 1), (16, .inForce, 2), (17, .inForce, 1),
       (24, .inForce, 2), (25, .inForce, 5), (36, .inForce, 2), (37, .inForce, 1)] := by
  decide

/-- 已核定适用的买方、已排除适用或适用性待核，供同专题规则共用。 -/
inductive Scope where
  | publicBuyer
  | largeBuyer
  | excluded
  | unknown
  deriving DecidableEq, Repr

inductive ProcurementApplicability where
  /-- 修订条例适用，境内普通货物、工程或服务采购，未发现应改走的特别规则。 -/
  | ordinary
  /-- 非本模型采购或应适用军队、其他特别规定。 -/
  | excluded
  | unknown
  deriving DecidableEq, Repr

inductive BuyerAtContract where
  | agencyOrInstitution
  | largeEnterprise
  | other
  | unknown
  deriving DecidableEq, Repr

inductive SupplierAtContract where
  /-- 境内依法设立，按国务院批准标准认定的中型、小型或微型企业。 -/
  | sme
  | other
  | unknown
  deriving DecidableEq, Repr

/-- 第2、3条的主体和事项范围，附加已核定的版本及普通采购条件。 -/
def classifyScope (applicability : ProcurementApplicability) (buyer : BuyerAtContract)
    (supplier : SupplierAtContract) : Scope :=
  match applicability, buyer, supplier with
  | .excluded, _, _ | _, .other, _ | _, _, .other => .excluded
  | .ordinary, .agencyOrInstitution, .sme => .publicBuyer
  | .ordinary, .largeEnterprise, .sme => .largeBuyer
  | _, _, _ => .unknown

theorem classifyScope_public_iff (applicability : ProcurementApplicability)
    (buyer : BuyerAtContract) (supplier : SupplierAtContract) :
    classifyScope applicability buyer supplier = .publicBuyer ↔
      applicability = .ordinary ∧ buyer = .agencyOrInstitution ∧ supplier = .sme := by
  cases applicability <;> cases buyer <;> cases supplier <;> simp [classifyScope]

theorem classifyScope_large_iff (applicability : ProcurementApplicability)
    (buyer : BuyerAtContract) (supplier : SupplierAtContract) :
    classifyScope applicability buyer supplier = .largeBuyer ↔
      applicability = .ordinary ∧ buyer = .largeEnterprise ∧ supplier = .sme := by
  cases applicability <;> cases buyer <;> cases supplier <;> simp [classifyScope]

theorem classifyScope_excluded_iff (applicability : ProcurementApplicability)
    (buyer : BuyerAtContract) (supplier : SupplierAtContract) :
    classifyScope applicability buyer supplier = .excluded ↔
      applicability = .excluded ∨ buyer = .other ∨ supplier = .other := by
  cases applicability <;> cases buyer <;> cases supplier <;> simp [classifyScope]

theorem classifyScope_unknown_iff (applicability : ProcurementApplicability)
    (buyer : BuyerAtContract) (supplier : SupplierAtContract) :
    classifyScope applicability buyer supplier = .unknown ↔
      applicability ≠ .excluded ∧ buyer ≠ .other ∧ supplier ≠ .other ∧
        (applicability = .unknown ∨ buyer = .unknown ∨ supplier = .unknown) := by
  cases applicability <;> cases buyer <;> cases supplier <;> simp [classifyScope]

inductive Reasonableness where
  | reasonable
  | unreasonable
  | unknown
  deriving DecidableEq, Repr

inductive AgreedTerm where
  | noAgreement
  /-- 大型企业的合理性依行业规范、交易习惯由外部核定。 -/
  | agreedDays (days : Nat) (reasonableness : Reasonableness)
  | unknown
  deriving DecidableEq, Repr

inductive ThirdPartyCondition where
  | absent
  | uponReceipt
  | inProportionToProgress
  | unknown
  deriving DecidableEq, Repr

inductive TermsIssue where
  | outOfScope
  | scopeUnverified
  | agreementUnverified
  | publicCapExceeded
  | unreasonableTerm
  | reasonablenessUnverified
  | thirdPartyReceiptProhibited
  | thirdPartyProgressProhibited
  | publicThirdPartyConditionNeedsReview
  | thirdPartyConditionUnverified
  | startBasisUnverified
  | competingStartBases
  | missingDeliveryDay
  | missingSettlementConfirmationDay
  | missingAcceptancePassDay
  | missingAcceptancePeriodEnd
  | acceptanceDelayUnverified
  | calendarUnverified
  | calendarDateBeforeUnadjustedDueDay
  deriving DecidableEq, Repr

/-- 第9条第1、2款的日数核验；超限或不合理的约定由外部复核其法律后果。 -/
def selectTerm (scope : Scope) (agreement : AgreedTerm) : Except TermsIssue Nat :=
  match scope, agreement with
  | .excluded, _ => .error .outOfScope
  | .unknown, _ => .error .scopeUnverified
  | _, .unknown => .error .agreementUnverified
  | .publicBuyer, .noAgreement => .ok 30
  | .publicBuyer, .agreedDays days _ =>
      if days ≤ 60 then .ok days else .error .publicCapExceeded
  | .largeBuyer, .noAgreement => .ok 60
  | .largeBuyer, .agreedDays days .reasonable => .ok days
  | .largeBuyer, .agreedDays _ .unreasonable => .error .unreasonableTerm
  | .largeBuyer, .agreedDays _ .unknown => .error .reasonablenessUnverified

theorem selectTerm_public_default : selectTerm .publicBuyer .noAgreement = .ok 30 := rfl

theorem selectTerm_public_agreement_iff (days selected : Nat) (review : Reasonableness) :
    selectTerm .publicBuyer (.agreedDays days review) = .ok selected ↔
      days ≤ 60 ∧ selected = days := by
  by_cases cap : days ≤ 60 <;> simp [selectTerm, cap, eq_comm]

theorem selectTerm_public_above_cap_iff (days : Nat) (review : Reasonableness) :
    selectTerm .publicBuyer (.agreedDays days review) = .error .publicCapExceeded ↔
      60 < days := by
  by_cases cap : days ≤ 60 <;> simp [selectTerm, cap, ← Nat.not_le]

theorem selectTerm_large_default : selectTerm .largeBuyer .noAgreement = .ok 60 := rfl

theorem selectTerm_large_agreement_iff (days selected : Nat) (review : Reasonableness) :
    selectTerm .largeBuyer (.agreedDays days review) = .ok selected ↔
      review = .reasonable ∧ selected = days := by
  cases review <;> simp [selectTerm, eq_comm]

theorem selectTerm_large_reasonableness (days : Nat) :
    selectTerm .largeBuyer (.agreedDays days .unreasonable) = .error .unreasonableTerm ∧
    selectTerm .largeBuyer (.agreedDays days .unknown) = .error .reasonablenessUnverified :=
  ⟨rfl, rfl⟩

theorem selectTerm_agreement_unverified_iff (scope : Scope) (agreement : AgreedTerm) :
    selectTerm scope agreement = .error .agreementUnverified ↔
      (scope = .publicBuyer ∨ scope = .largeBuyer) ∧ agreement = .unknown := by
  cases scope <;> cases agreement <;> simp [selectTerm]
  all_goals split <;> simp_all

inductive InspectionStatus where
  /-- 已核定未拖延；提供实际检验或验收合格日。 -/
  | noDelay (passDay : Option Nat)
  /-- 已核定买方拖延；提供有效约定的检验或验收期限届满日。 -/
  | buyerDelay (periodEnd : Option Nat)
  | delayUnverified
  deriving DecidableEq, Repr

inductive StartBasis where
  | delivery (day : Option Nat)
  /-- 适用约定的履行进度结算、定期结算等方式；提供双方确认结算金额之日。 -/
  | settlement (confirmationDay : Option Nat)
  /-- 已约定交付后经检验或验收合格作为付款条件；特别检验验收规则由外部排查。 -/
  | inspection (status : InspectionStatus)
  | competing
  | unknown
  deriving DecidableEq, Repr

/-- 第9条第1、2、4款和第10条的起算；由外部核定哪项依据适用。 -/
def selectStart (basis : StartBasis) : Except TermsIssue Nat :=
  match basis with
  | .delivery day => day.elim (.error .missingDeliveryDay) .ok
  | .settlement day => day.elim (.error .missingSettlementConfirmationDay) .ok
  | .inspection (.noDelay day) => day.elim (.error .missingAcceptancePassDay) .ok
  | .inspection (.buyerDelay day) => day.elim (.error .missingAcceptancePeriodEnd) .ok
  | .inspection .delayUnverified => .error .acceptanceDelayUnverified
  | .competing => .error .competingStartBases
  | .unknown => .error .startBasisUnverified

theorem selectStart_delivery (day : Nat) : selectStart (.delivery (some day)) = .ok day := rfl

theorem selectStart_settlement (day : Nat) : selectStart (.settlement (some day)) = .ok day := rfl

theorem selectStart_inspection_pass (day : Nat) :
    selectStart (.inspection (.noDelay (some day))) = .ok day := rfl

theorem selectStart_inspection_delay (day : Nat) :
    selectStart (.inspection (.buyerDelay (some day))) = .ok day := rfl

theorem selectStart_iff (basis : StartBasis) (day : Nat) :
    selectStart basis = .ok day ↔
      basis = .delivery (some day) ∨ basis = .settlement (some day) ∨
        basis = .inspection (.noDelay (some day)) ∨ basis = .inspection (.buyerDelay (some day)) := by
  cases basis with
  | delivery date | settlement date => cases date <;> simp [selectStart]
  | inspection status =>
    cases status with
    | noDelay date | buyerDelay date => cases date <;> simp [selectStart]
    | delayUnverified => simp [selectStart]
  | competing | unknown => simp [selectStart]

theorem selectStart_unavailable :
    selectStart (.delivery none) = .error .missingDeliveryDay ∧
    selectStart (.settlement none) = .error .missingSettlementConfirmationDay ∧
    selectStart (.inspection (.noDelay none)) = .error .missingAcceptancePassDay ∧
    selectStart (.inspection (.buyerDelay none)) = .error .missingAcceptancePeriodEnd ∧
    selectStart (.inspection .delayUnverified) = .error .acceptanceDelayUnverified ∧
    selectStart .competing = .error .competingStartBases ∧
    selectStart .unknown = .error .startBasisUnverified :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

structure PaymentWindow where
  startDay : Nat
  days : Nat
  deriving DecidableEq, Repr

/-- 单项给付期限的起算及日数。第9条第2款两类第三方条款各有单独结果。 -/
def checkPaymentTerms (scope : Scope) (thirdParty : ThirdPartyCondition) (agreement : AgreedTerm)
    (basis : StartBasis) : Except TermsIssue PaymentWindow :=
  match scope, thirdParty with
  | .excluded, _ => .error .outOfScope
  | .unknown, _ => .error .scopeUnverified
  | _, .unknown => .error .thirdPartyConditionUnverified
  | .publicBuyer, .uponReceipt | .publicBuyer, .inProportionToProgress =>
      .error .publicThirdPartyConditionNeedsReview
  | .largeBuyer, .uponReceipt => .error .thirdPartyReceiptProhibited
  | .largeBuyer, .inProportionToProgress => .error .thirdPartyProgressProhibited
  | _, .absent =>
    match selectTerm scope agreement, selectStart basis with
    | .error issue, _ | _, .error issue => .error issue
    | .ok days, .ok startDay => .ok ⟨startDay, days⟩

theorem checkPaymentTerms_excluded (condition : ThirdPartyCondition) (agreement : AgreedTerm)
    (basis : StartBasis) : checkPaymentTerms .excluded condition agreement basis = .error .outOfScope := by
  cases condition <;> rfl

theorem checkPaymentTerms_scope_unverified (condition : ThirdPartyCondition) (agreement : AgreedTerm)
    (basis : StartBasis) :
    checkPaymentTerms .unknown condition agreement basis = .error .scopeUnverified := by
  cases condition <;> rfl

theorem checkPaymentTerms_third_party (agreement : AgreedTerm) (basis : StartBasis) :
    checkPaymentTerms .largeBuyer .uponReceipt agreement basis = .error .thirdPartyReceiptProhibited ∧
    checkPaymentTerms .largeBuyer .inProportionToProgress agreement basis =
      .error .thirdPartyProgressProhibited ∧
    checkPaymentTerms .publicBuyer .uponReceipt agreement basis =
      .error .publicThirdPartyConditionNeedsReview ∧
    checkPaymentTerms .publicBuyer .inProportionToProgress agreement basis =
      .error .publicThirdPartyConditionNeedsReview ∧
    checkPaymentTerms .publicBuyer .unknown agreement basis = .error .thirdPartyConditionUnverified ∧
    checkPaymentTerms .largeBuyer .unknown agreement basis = .error .thirdPartyConditionUnverified :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem checkPaymentTerms_ok_iff (scope : Scope) (condition : ThirdPartyCondition)
    (agreement : AgreedTerm) (basis : StartBasis) (window : PaymentWindow) :
    checkPaymentTerms scope condition agreement basis = .ok window ↔
      condition = .absent ∧ selectTerm scope agreement = .ok window.days ∧
        selectStart basis = .ok window.startDay := by
  cases window with
  | mk startDay days =>
    cases scope with
    | excluded | unknown => cases condition <;> simp [checkPaymentTerms, selectTerm]
    | publicBuyer | largeBuyer =>
      cases condition <;> simp [checkPaymentTerms]
      all_goals
        split <;> simp_all [and_comm]

/-- 仅用于起日不计、从次日起按连续自然日计期的情形。含起日等其他计期约定另核，不进入本函数。
日历提供已核定的到期日，包含适用的顺延；排查缺失以及早于顺延前期限末日的输入。 -/
def confirmDueDay (calendar : PaymentWindow → Option Nat)
    (window : PaymentWindow) : Except TermsIssue Nat :=
  match calendar window with
  | none => .error .calendarUnverified
  | some day => if window.startDay + window.days ≤ day then .ok day else .error .calendarDateBeforeUnadjustedDueDay

theorem confirmDueDay_ok_iff (calendar : PaymentWindow → Option Nat) (window : PaymentWindow)
    (day : Nat) : confirmDueDay calendar window = .ok day ↔
      calendar window = some day ∧ window.startDay + window.days ≤ day := by
  cases h : calendar window with
  | none => simp [confirmDueDay, h]
  | some date =>
    by_cases order : window.startDay + window.days ≤ date
    · simp [confirmDueDay, h, order]
      intro eq
      simpa [← eq] using order
    · simp [confirmDueDay, h, order]
      intro eq
      simpa [← eq] using order

theorem confirmDueDay_missing_iff (calendar : PaymentWindow → Option Nat) (window : PaymentWindow) :
    confirmDueDay calendar window = .error .calendarUnverified ↔ calendar window = none := by
  cases h : calendar window with
  | none => simp [confirmDueDay, h]
  | some date => by_cases order : window.startDay + window.days ≤ date <;> simp [confirmDueDay, h, order]

theorem confirmDueDay_before_unadjusted_due_iff (calendar : PaymentWindow → Option Nat)
    (window : PaymentWindow) (day : Nat) (date : calendar window = some day) :
    confirmDueDay calendar window = .error .calendarDateBeforeUnadjustedDueDay ↔
      day < window.startDay + window.days := by
  simp [confirmDueDay, date, Nat.not_le]

example : classifyScope .excluded .largeEnterprise .sme = .excluded := rfl
example : classifyScope .ordinary .largeEnterprise .unknown = .unknown := rfl
example : checkPaymentTerms .publicBuyer .absent .noAgreement (.delivery (some 100)) =
    .ok ⟨100, 30⟩ := rfl
example : checkPaymentTerms .publicBuyer .absent (.agreedDays 60 .reasonable) (.delivery (some 100)) =
    .ok ⟨100, 60⟩ := rfl
example : checkPaymentTerms .publicBuyer .absent (.agreedDays 61 .reasonable) (.delivery (some 100)) =
    .error .publicCapExceeded := rfl
example : checkPaymentTerms .largeBuyer .absent .noAgreement (.delivery (some 100)) =
    .ok ⟨100, 60⟩ := rfl
example : checkPaymentTerms .largeBuyer .absent (.agreedDays 61 .reasonable) (.delivery (some 100)) =
    .ok ⟨100, 61⟩ := rfl
example : checkPaymentTerms .largeBuyer .absent (.agreedDays 61 .unknown) (.delivery (some 100)) =
    .error .reasonablenessUnverified := rfl
example : checkPaymentTerms .publicBuyer .absent .noAgreement (.settlement (some 115)) =
    .ok ⟨115, 30⟩ := rfl
example : checkPaymentTerms .publicBuyer .absent .noAgreement (.inspection (.noDelay (some 118))) =
    .ok ⟨118, 30⟩ := rfl
example : checkPaymentTerms .largeBuyer .absent .noAgreement (.inspection (.buyerDelay (some 120))) =
    .ok ⟨120, 60⟩ := rfl
example : checkPaymentTerms .largeBuyer .absent .noAgreement .competing = .error .competingStartBases := rfl
example : checkPaymentTerms .largeBuyer .uponReceipt .noAgreement (.delivery (some 100)) =
    .error .thirdPartyReceiptProhibited := rfl
example : checkPaymentTerms .largeBuyer .inProportionToProgress .noAgreement (.delivery (some 100)) =
    .error .thirdPartyProgressProhibited := rfl
example : checkPaymentTerms .publicBuyer .uponReceipt .noAgreement (.delivery (some 100)) =
    .error .publicThirdPartyConditionNeedsReview := rfl
example : confirmDueDay (fun _ => some 130) ⟨100, 30⟩ = .ok 130 := rfl
example : confirmDueDay (fun _ => some 132) ⟨100, 30⟩ = .ok 132 := rfl
example : confirmDueDay (fun _ => some 129) ⟨100, 30⟩ =
    .error .calendarDateBeforeUnadjustedDueDay := rfl
example : confirmDueDay (fun _ => some 100) ⟨100, 0⟩ = .ok 100 := rfl
example : confirmDueDay (fun _ => none) ⟨100, 30⟩ = .error .calendarUnverified := rfl

end CnLaw.SmePayment
