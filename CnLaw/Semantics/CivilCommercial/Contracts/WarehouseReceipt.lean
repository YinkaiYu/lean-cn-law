import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004

/-! 《民法典》第907—911条。限仓储关系及已经查明的事实。
义务、履行、赔偿责任、仓单记载与提货权转让分别判断。
不涉及第912条通知、仓单效力及所有权归属。 -/
namespace CnLaw.Semantics.WarehouseReceipt

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_907.live "" = true ∧
    sec_908.live "" = true ∧
    sec_909.live "" = true ∧
    sec_910.live "" = true ∧
    sec_911.live "" = true := by
  decide

inductive Compliance where
  | notTriggered | fulfilled | breached
  deriving DecidableEq, Repr

def checkDuty (trigger performed : Bool) : Compliance :=
  if trigger then
    if performed then .fulfilled else .breached
  else .notTriggered

theorem duty_rules (t p : Bool) :
    (checkDuty t p = .notTriggered ↔ t = false) ∧
    (checkDuty t p = .fulfilled ↔ t = true ∧ p = true) ∧
    (checkDuty t p = .breached ↔ t = true ∧ p = false) := by
  cases t <;> cases p <;> decide

/-- 第907条第一句：入库验收及按约履行。 -/
def acceptance907 (delivered accordingToAgreement : Bool) :
    Compliance :=
  checkDuty delivered accordingToAgreement

/-- 第907条第二句：验收时发现不符。
timelyToDepositor 指已及时通知存货人。 -/
def notice907 (delivered foundDuring timelyToDepositor : Bool) :
    Compliance :=
  checkDuty (delivered && foundDuring) timelyToDepositor

/-- 第907条第三句：已完成验收，验收后发生品种、
数量或质量不符合约定。仅判断本句赔偿责任依据。 -/
def compensation907 (accepted kindMismatch quantityMismatch
    qualityMismatch : Bool) : Bool :=
  accepted && (kindMismatch || quantityMismatch || qualityMismatch)

theorem acceptance_breach_iff (d a : Bool) :
    acceptance907 d a = .breached ↔
      d = true ∧ a = false := by
  cases d <;> cases a <;> decide

theorem notice_trigger_iff (d f t : Bool) :
    notice907 d f t ≠ .notTriggered ↔
      d = true ∧ f = true := by
  cases d <;> cases f <;> cases t <;> decide

theorem notice_breach_iff (d f t : Bool) :
    notice907 d f t = .breached ↔
      d = true ∧ f = true ∧ t = false := by
  cases d <;> cases f <;> cases t <;> decide

theorem notice_fulfilled_iff (d f t : Bool) :
    notice907 d f t = .fulfilled ↔
      d = true ∧ f = true ∧ t = true := by
  cases d <;> cases f <;> cases t <;> decide

theorem compensation_iff (a k q v : Bool) :
    compensation907 a k q v = true ↔
      a = true ∧ (k = true ∨ q = true ∨ v = true) := by
  cases a <;> cases k <;> cases q <;> cases v <;> decide

inductive Voucher where
  | none | warehouseReceipt | entrySlip | otherVoucher
  deriving DecidableEq, Repr

/-- 第908条：凭证种类已经核定。
otherVoucher 指依法属于本条的其他凭证。 -/
def voucher908 (delivered : Bool) (issued : Voucher) :
    Compliance :=
  checkDuty delivered (decide (issued ≠ .none))

theorem voucher_rules (d : Bool) (v : Voucher) :
    (voucher908 d v = .notTriggered ↔ d = false) ∧
    (voucher908 d v = .fulfilled ↔
      d = true ∧ v ≠ .none) ∧
    (voucher908 d v = .breached ↔
      d = true ∧ v = .none) := by
  cases d <;> cases v <;> decide

/-- 第909条签章要求；签名、盖章满足其一即可。
第910条转让环节的签章事实另行输入。 -/
def keeperMark (signed sealed : Bool) : Bool :=
  signed || sealed

theorem mark_iff (s c : Bool) :
    keeperMark s c = true ↔ s = true ∨ c = true := by
  cases s <;> cases c <;> decide

/-- 第909条八项记载。每组为真须该组全部子项齐备，
姓名或者名称等法定选择项除外。 -/
inductive ReceiptField where
  | depositorIdentityAndAddress
  | goodsDetails
  | wastageStandard
  | storagePlace
  | storagePeriod
  | storageFee
  | insurance
  | issuanceDetails
  deriving DecidableEq, Repr

def allFields : List ReceiptField :=
  [.depositorIdentityAndAddress, .goodsDetails,
   .wastageStandard, .storagePlace, .storagePeriod,
   .storageFee, .insurance, .issuanceDetails]

def requiredField (insured : Bool) : ReceiptField → Bool
  | .insurance => insured
  | _ => true

def fieldMissing (insured : Bool)
    (recorded : ReceiptField → Bool) (f : ReceiptField) : Bool :=
  requiredField insured f && !(recorded f)

/-- 仅报告法定记载缺项，不输出仓单效力结论。 -/
def missingFields (insured : Bool)
    (recorded : ReceiptField → Bool) : List ReceiptField :=
  allFields.filter (fieldMissing insured recorded)

theorem required_field_iff (insured : Bool) (f : ReceiptField) :
    requiredField insured f = true ↔
      f ≠ .insurance ∨ insured = true := by
  cases f <;> cases insured <;> decide

theorem missing_field_iff (insured : Bool)
    (recorded : ReceiptField → Bool) (f : ReceiptField) :
    fieldMissing insured recorded f = true ↔
      requiredField insured f = true ∧ recorded f = false := by
  cases h : requiredField insured f <;>
    cases r : recorded f <;> simp [fieldMissing, h, r]

theorem missing_list_iff (insured : Bool)
    (recorded : ReceiptField → Bool) (f : ReceiptField) :
    f ∈ missingFields insured recorded ↔
      fieldMissing insured recorded f = true := by
  have h : f ∈ allFields := by
    cases f <;> decide
  simp [missingFields, h]

theorem uninsured_omission (recorded : ReceiptField → Bool) :
    .insurance ∉ missingFields false recorded := by
  rw [missing_list_iff]
  simp [fieldMissing, requiredField]

theorem insured_omission_iff (recorded : ReceiptField → Bool) :
    .insurance ∈ missingFields true recorded ↔
      recorded .insurance = false := by
  rw [missing_list_iff, missing_field_iff]
  simp [requiredField]

/-- 第910条第一句：仅识别该句所指仓单凭证，
不排除第915条等其他提货凭证依据。 -/
def receiptEvidence910 : Voucher → Bool
  | .warehouseReceipt => true
  | _ => false

theorem receipt_evidence_iff (v : Voucher) :
    receiptEvidence910 v = true ↔
      v = .warehouseReceipt := by
  cases v <;> decide

inductive Party where
  | depositor | receiptHolder | other
  deriving DecidableEq, Repr

def eligible : Party → Bool
  | .depositor | .receiptHolder => true
  | .other => false

/-- 第910条第二句：仓单上背书并经保管人签章。
签章指本次转让环节，而非仅最初填发时的签章。
真值只表示本句规定的提货权转让条件具备。 -/
def mayTransferPickup910 (v : Voucher) (p : Party)
    (endorsed signed sealed : Bool) : Bool :=
  receiptEvidence910 v && eligible p && endorsed &&
    keeperMark signed sealed

theorem transfer_iff (v : Voucher) (p : Party)
    (e s c : Bool) :
    mayTransferPickup910 v p e s c = true ↔
      v = .warehouseReceipt ∧
      (p = .depositor ∨ p = .receiptHolder) ∧
      e = true ∧ (s = true ∨ c = true) := by
  cases v <;> cases p <;> cases e <;>
    cases s <;> cases c <;> decide

inductive AccessRequest where
  | none | inspect | sample | both
  deriving DecidableEq, Repr

/-- 第911条：分别输出应当同意检查、应当同意取样。
不以持有仓单作为存货人行使权利的附加条件。 -/
def mustConsent911 (p : Party) (r : AccessRequest) :
    Bool × Bool :=
  if eligible p then
    match r with
    | .none => (false, false)
    | .inspect => (true, false)
    | .sample => (false, true)
    | .both => (true, true)
  else (false, false)

theorem inspection_iff (p : Party) (r : AccessRequest) :
    (mustConsent911 p r).1 = true ↔
      (p = .depositor ∨ p = .receiptHolder) ∧
      (r = .inspect ∨ r = .both) := by
  cases p <;> cases r <;> decide

theorem sampling_iff (p : Party) (r : AccessRequest) :
    (mustConsent911 p r).2 = true ↔
      (p = .depositor ∨ p = .receiptHolder) ∧
      (r = .sample ∨ r = .both) := by
  cases p <;> cases r <;> decide

-- 第907条：未交付、验收不合约、及时通知及未及时通知。
example : acceptance907 false false = .notTriggered := by decide
example : acceptance907 true true = .fulfilled := by decide
example : acceptance907 true false = .breached := by decide
example : notice907 true true false = .breached := by decide
example : notice907 true false false = .notTriggered := by decide

-- 及时通知不当然排除验收后的赔偿责任。
example :
    notice907 true true true = .fulfilled ∧
    compensation907 true false true false = true := by decide

example : compensation907 false true true true = false := by decide
example : compensation907 true false false false = false := by decide
example : compensation907 true true false false = true := by decide
example : compensation907 true false false true = true := by decide

-- 第908条：不限于仓单；未交付时本条未触发。
example : voucher908 true .warehouseReceipt = .fulfilled := by decide
example : voucher908 true .entrySlip = .fulfilled := by decide
example : voucher908 true .otherVoucher = .fulfilled := by decide
example : voucher908 true .none = .breached := by decide
example : voucher908 false .none = .notTriggered := by decide

-- 第909条：签名或盖章，以及保险事项的条件性。
example : keeperMark true false = true := by decide
example : keeperMark false true = true := by decide
example : keeperMark false false = false := by decide

def recordedExceptInsurance (f : ReceiptField) : Bool :=
  decide (f ≠ .insurance)

example : missingFields false recordedExceptInsurance = [] := by decide
example :
    missingFields true recordedExceptInsurance = [.insurance] := by decide

example :
    missingFields false (fun f => decide (f ≠ .storageFee)) =
      [.storageFee] := by decide

-- 第910条：两类主体、两种签章及必要条件的反例。
example : receiptEvidence910 .warehouseReceipt = true := by decide
example : receiptEvidence910 .entrySlip = false := by decide

example :
    mayTransferPickup910 .warehouseReceipt .depositor
      true true false = true := by decide
example :
    mayTransferPickup910 .warehouseReceipt .receiptHolder
      true false true = true := by decide
example :
    mayTransferPickup910 .warehouseReceipt .depositor
      false true true = false := by decide
example :
    mayTransferPickup910 .warehouseReceipt .receiptHolder
      true false false = false := by decide
example :
    mayTransferPickup910 .warehouseReceipt .other
      true true true = false := by decide
example :
    mayTransferPickup910 .entrySlip .depositor
      true true true = false := by decide

-- 缺项报告不自动成为仓单无效或禁止转让的判定。
example :
    missingFields true recordedExceptInsurance = [.insurance] ∧
    mayTransferPickup910 .warehouseReceipt .depositor
      true true false = true := by decide

-- 第911条：检查、取样、两项请求及无合格请求。
example : mustConsent911 .depositor .inspect = (true, false) := by decide
example : mustConsent911 .receiptHolder .sample = (false, true) := by decide
example : mustConsent911 .receiptHolder .both = (true, true) := by decide
example : mustConsent911 .depositor .none = (false, false) := by decide
example : mustConsent911 .other .both = (false, false) := by decide

def demoOutput : IO Unit := do
  IO.println s!"验收时未及时通知：{repr (notice907 true true false)}"
  IO.println s!"验收后数量不符：{compensation907 true false true false}"
  IO.println s!"已投保仓单缺项：{repr (missingFields true recordedExceptInsurance)}"
  IO.println s!"背书并经保管人盖章：{mayTransferPickup910 .warehouseReceipt .receiptHolder true false true}"
  IO.println s!"存货人要求检查及取样：{repr (mustConsent911 .depositor .both)}"

end CnLaw.Semantics.WarehouseReceipt
