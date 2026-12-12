import Init

/-!
# CnLaw.Semantics.ServiceOfProcessPeriods — 《民事诉讼法》送达方式、送达日期与公告送达期间语义建模与核验

版本与口径：本模块依据外部官本《中华人民共和国民事诉讼法（2023 修正）》（中华人民共和国主席令第 11 号，2023 年 9 月 1 日通过，2024 年 1 月 1 日起施行，经聚法现行有效版本核对，暂未收录于仓库 `corpus/`，核对底本为 `batch5_fulltexts/civil_procedure_law.txt`）第八十八条至第九十一条、第九十五条（并参照第八十五条期间起算口径），对直接送达、留置送达、电子送达、邮寄送达及公告送达的法定要件、送达日期确定规则与三十日公告期间进行 Lean 4 正面核验。汉字条号在本模块注释中以阿拉伯数字第 88–91、95 条简称指代。

计量口径：本模块不涉货币金额；日期以日序号自然数表示，各送达方式的签收日、留置记录日、到达特定系统日、邮寄回执收件日、发出公告日及核查日均以 `Option Nat` 承载（`none` 表示尚未发生或未核定，不作推定）。公告送达三十日按第 85 条“期间开始的时和日，不计算在期间内”之口径，自发出公告次日起计满三十日（即 `issueDay + 30` 日）视为送达，与 `CivilTimeLimits.lean` 口径一致。

1. **五类国内法定送达方式列举与直接送达签收主体**（第 88–91、95 条）：以 `ServiceMethod` 列举直接送达、留置送达、电子送达、邮寄送达与公告送达五类方式，证明编号覆盖 1 至 5 且彼此互斥（`art88_95_five_service_methods_conserved`、`art88_95_service_method_number_injective`）；以 `DirectRecipientKind` 列举第 88 条五类法定签收主体并核验总数为 5（`art88_five_direct_recipients_conserved`）。直接送达以送达回证上签收的日期为送达日期，签收日期缺失时不作推定，留待有权机关核定或者当事人另行主张后认定（`art88_direct_service_uses_receipt_sign_day`、`art88_direct_missing_date_returns_none`）。

2. **留置送达的双重前提与两种法定方式**（第 89 条）：“受送达人或者他的同住成年家属拒绝接收诉讼文书的，送达人可以邀请有关基层组织或者所在单位的代表到场，说明情况，在送达回证上记明拒收事由和日期，由送达人、见证人签名或者盖章，把诉讼文书留在受送达人的住所；也可以把诉讼文书留在受送达人的住所，并采用拍照、录像等方式记录送达过程，即视为送达。”经证明：未发生拒收情形不得适用留置送达（`art89_left_without_refusal_invalid`）；留置方式或记录日期缺失时不作推定，留待有权机关核定或者当事人另行主张后认定（`art89_left_missing_mode_or_date_returns_none`）；满足拒收前提并完成法定留置方式时，以留置记录日视为送达（`art89_left_valid_served_on_record_day`）。

3. **电子送达的同意要件、到达系统日期与纸质文书提供义务**（第 90 条）：“经受送达人同意，人民法院可以采用能够确认其收悉的电子方式送达诉讼文书。通过电子方式送达的判决书、裁定书、调解书，受送达人提出需要纸质文书的，人民法院应当提供。”“采用前款方式送达的，以送达信息到达受送达人特定系统的日期为送达日期。”经证明：未经受送达人同意或无法确认其收悉的，电子送达不成立（`art90_electronic_without_consent_invalid`、`art90_electronic_unconfirmable_invalid`）；具备两项要件且信息到达特定系统时，以到达日为送达日期（`art90_electronic_valid_served_on_system_arrival_day`）；判决书、裁定书、调解书经电子送达且受送达人提出需要纸质文书时，法院应当提供纸质文书（`art90_paper_copy_duty_iff`）。

4. **邮寄送达回执收件日与公告送达三十日期间**（第 91、95 条）：“邮寄送达的，以回执上注明的收件日期为送达日期。”“受送达人下落不明，或者用本节规定的其他方式无法送达的，公告送达。自发出公告之日起，经过三十日，即视为送达。”经证明：邮寄送达以回执注明收件日为送达日期（`art91_postal_service_uses_receipt_day`）；公告送达须以下落不明或其他方式无法送达为前提（`art95_public_notice_without_precondition_invalid`）；核查日早于发出日加 30 日时处于公告期内尚未视为送达，达到或超过发出日加 30 日时以 `issueDay + 30` 视为送达，且视为送达日与发出公告日恒相隔 30 日（`art95_public_notice_before_30_days_pending`、`art95_public_notice_on_or_after_30_days_served`、`art95_public_notice_exact_30_day_gap`）。

5. **具体算例**（第 88–91、95 条）：以公告于第 100 日发出为例，第 129 日距满三十日尚需 1 日，仍处公告期未视为送达；第 130 日经过三十日，以第 130 日视为送达；第 135 日核查时送达日期仍为第 130 日。同时核验直接送达第 105 日签收、留置送达拒收与未拒收两态、电子送达经同意与未经同意两态、邮寄送达第 108 日回执收件、判决书电子送达后纸质文书提供义务，以及日期为 `none` 时不作推定，留待有权机关核定或者当事人另行主张后认定的全部情形（`art88_91_95_service_periods_concrete`）。

建模边界：本模块不建模送达地址确认书及涉外公告送达 60 日期间（第 283 条）；不建模「受送达人下落不明」「用本节规定的其他方式无法送达」「能够确认其收悉」的个案事实认定，亦不建模期间届满最后一日遇法定休假日之顺延（个案适用的末日调整须另行核定），上述裁量事实由审理者认定。与仓库既有 `CnLaw/Semantics/Procedural/CivilProcedure/` 下各模块（保全、先予执行、支付令、公示催告、小额诉讼、执行时效与异议等）条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.ServiceOfProcessPeriods

/-! ## 一、法定送达方式与签收主体列举（第 88–91、95 条） -/

/-- 第 95 条：国内公告送达法定期间为三十日。 -/
def publicNoticePeriodDays : Nat := 30

/-- 第 88–91、95 条：五类国内法定送达方式。 -/
inductive ServiceMethod where
  | direct
  | leftAtResidence
  | electronic
  | postal
  | publicNotice
  deriving Repr, DecidableEq

/-- 五类法定送达方式编号（1 至 5）。 -/
def serviceMethodNumber : ServiceMethod → Nat
  | .direct => 1
  | .leftAtResidence => 2
  | .electronic => 3
  | .postal => 4
  | .publicNotice => 5

/-- 五类国内法定送达方式全集。 -/
def allServiceMethods : List ServiceMethod :=
  [.direct, .leftAtResidence, .electronic, .postal, .publicNotice]

/-- 第 88 条：直接送达五类法定签收主体。 -/
inductive DirectRecipientKind where
  | recipientSelf
  | adultFamilyMember
  | orgReceiver
  | litigationAgent
  | designatedReceiver
  deriving Repr, DecidableEq

/-- 第 88 条五类法定签收主体全集。 -/
def allDirectRecipientKinds : List DirectRecipientKind :=
  [.recipientSelf, .adultFamilyMember, .orgReceiver, .litigationAgent, .designatedReceiver]

/-- 第 89 条：“在送达回证上记明拒收事由和日期，由送达人、见证人签名或者盖章，把诉讼文书留在受送达人的住所；也可以把诉讼文书留在受送达人的住所，并采用拍照、录像等方式记录送达过程，即视为送达。” -/
inductive LeftAtResidenceMode where
  | witnessedOnReceipt
  | recordedAtResidence
  deriving Repr, DecidableEq

/-- 第 88–91、95 条：送达效力与状态判定结果。 -/
inductive ServiceStatus where
  | servedOn (serviceDay : Nat)
  | pendingService
  | invalidConsentMissing
  | invalidElectronicUnconfirmable
  | invalidPreconditionNotMet
  deriving Repr, DecidableEq

/-- 第 88–91、95 条：送达程序核验输入（所有日期以 `Option Nat` 承载，`none` 表示未发生或未核定）。 -/
structure ServiceInput where
  method : ServiceMethod
  receiptSignDay : Option Nat
  refusedReceipt : Bool
  leftMode : Option LeftAtResidenceMode
  leftRecordDay : Option Nat
  recipientConsentedElectronic : Bool
  electronicConfirmable : Bool
  systemArrivalDay : Option Nat
  postalReceiptDay : Option Nat
  otherMethodsExhaustedOrMissing : Bool
  announcementIssueDay : Option Nat
  queryDay : Option Nat
  deriving Repr, DecidableEq

/-! ## 二、公告送达期满日、送达状态判定与纸质文书义务（第 88–91、95 条） -/

/-- 第 95 条：“自发出公告之日起，经过三十日，即视为送达。”结合第 85 条次日起算口径，第 `issueDay + 30` 日视为送达。 -/
def publicNoticeDeemedDay (issueDay : Nat) : Nat :=
  issueDay + publicNoticePeriodDays

/-- 第 88–91、95 条：依送达方式与法定要件判定送达状态及送达日期；关键日期或留置方式缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalService (inp : ServiceInput) : Option ServiceStatus :=
  match inp.method with
  | .direct =>
    match inp.receiptSignDay with
    | none => none
    | some d => some (.servedOn d)
  | .leftAtResidence =>
    if !inp.refusedReceipt then
      some .invalidPreconditionNotMet
    else
      match inp.leftMode, inp.leftRecordDay with
      | some _, some d => some (.servedOn d)
      | _, _ => none
  | .electronic =>
    if !inp.recipientConsentedElectronic then
      some .invalidConsentMissing
    else if !inp.electronicConfirmable then
      some .invalidElectronicUnconfirmable
    else
      match inp.systemArrivalDay with
      | none => none
      | some d => some (.servedOn d)
  | .postal =>
    match inp.postalReceiptDay with
    | none => none
    | some d => some (.servedOn d)
  | .publicNotice =>
    if !inp.otherMethodsExhaustedOrMissing then
      some .invalidPreconditionNotMet
    else
      match inp.announcementIssueDay, inp.queryDay with
      | some issue, some q =>
        if issue + publicNoticePeriodDays ≤ q then
          some (.servedOn (publicNoticeDeemedDay issue))
        else
          some .pendingService
      | _, _ => none

/-- 第 90 条第 1 款后段：“通过电子方式送达的判决书、裁定书、调解书，受送达人提出需要纸质文书的，人民法院应当提供。” -/
def mustProvidePaperCopy
    (isElectronicServed : Bool)
    (isJudgmentRulingOrMediation : Bool)
    (recipientRequestsPaper : Bool) : Bool :=
  isElectronicServed && isJudgmentRulingOrMediation && recipientRequestsPaper

/-! ## 三、核验定理、规则定理与具体算例（第 88–91、95 条） -/

/-- 核验算例（第 88–91、95 条）：五类国内法定送达方式总数为 5 且编号严格对应 1 至 5。 -/
theorem art88_95_five_service_methods_conserved :
    allServiceMethods.length = 5 ∧
    allServiceMethods.map serviceMethodNumber = [1, 2, 3, 4, 5] := by
  decide

/-- 互斥定理（第 88–91、95 条）：不同送达方式的编号互不相同。 -/
theorem art88_95_service_method_number_injective (m1 m2 : ServiceMethod)
    (h : serviceMethodNumber m1 = serviceMethodNumber m2) : m1 = m2 := by
  cases m1 <;> cases m2 <;> simp [serviceMethodNumber] at h <;> rfl

/-- 核验算例（第 88 条）：直接送达法定签收主体共五类。 -/
theorem art88_five_direct_recipients_conserved :
    allDirectRecipientKinds.length = 5 := by
  decide

/-- 规则定理（第 88 条）：直接送达以送达回证上签收的日期为送达日期。 -/
theorem art88_direct_service_uses_receipt_sign_day (inp : ServiceInput) (d : Nat)
    (hm : inp.method = .direct) (hd : inp.receiptSignDay = some d) :
    evalService inp = some (.servedOn d) := by
  simp [evalService, hm, hd]

/-- 缺失保留定理（第 88 条）：直接送达尚未在送达回证上签收（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art88_direct_missing_date_returns_none (inp : ServiceInput)
    (hm : inp.method = .direct) (hd : inp.receiptSignDay = none) :
    evalService inp = none := by
  simp [evalService, hm, hd]

/-- 规则定理（第 89 条）：受送达人或其同住成年家属未拒绝接收的，不得适用留置送达。 -/
theorem art89_left_without_refusal_invalid (inp : ServiceInput)
    (hm : inp.method = .leftAtResidence) (hr : inp.refusedReceipt = false) :
    evalService inp = some .invalidPreconditionNotMet := by
  simp [evalService, hm, hr]

/-- 缺失保留定理（第 89 条）：留置送达在拒收成立但未核定留置方式或记录日期时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art89_left_missing_mode_or_date_returns_none (inp : ServiceInput)
    (hm : inp.method = .leftAtResidence) (hr : inp.refusedReceipt = true)
    (hmiss : inp.leftMode = none ∨ inp.leftRecordDay = none) :
    evalService inp = none := by
  rcases hmiss with h1 | h2
  · simp [evalService, hm, hr, h1]
  · cases hmode : inp.leftMode <;> simp [evalService, hm, hr, hmode, h2]

/-- 规则定理（第 89 条）：拒收后依见证签章或拍照录像方式留置住所的，以记录日期视为送达。 -/
theorem art89_left_valid_served_on_record_day (inp : ServiceInput)
    (mode : LeftAtResidenceMode) (d : Nat)
    (hm : inp.method = .leftAtResidence) (hr : inp.refusedReceipt = true)
    (hmode : inp.leftMode = some mode) (hd : inp.leftRecordDay = some d) :
    evalService inp = some (.servedOn d) := by
  simp [evalService, hm, hr, hmode, hd]

/-- 规则定理（第 90 条）：未经受送达人同意的，不得采用电子方式送达。 -/
theorem art90_electronic_without_consent_invalid (inp : ServiceInput)
    (hm : inp.method = .electronic) (hc : inp.recipientConsentedElectronic = false) :
    evalService inp = some .invalidConsentMissing := by
  simp [evalService, hm, hc]

/-- 规则定理（第 90 条）：电子方式不能确认受送达人收悉的，电子送达不成立。 -/
theorem art90_electronic_unconfirmable_invalid (inp : ServiceInput)
    (hm : inp.method = .electronic) (hc : inp.recipientConsentedElectronic = true)
    (hconf : inp.electronicConfirmable = false) :
    evalService inp = some .invalidElectronicUnconfirmable := by
  simp [evalService, hm, hc, hconf]

/-- 规则定理（第 90 条）：经同意且能够确认收悉的电子送达，以送达信息到达特定系统的日期为送达日期。 -/
theorem art90_electronic_valid_served_on_system_arrival_day (inp : ServiceInput) (d : Nat)
    (hm : inp.method = .electronic) (hc : inp.recipientConsentedElectronic = true)
    (hconf : inp.electronicConfirmable = true) (hd : inp.systemArrivalDay = some d) :
    evalService inp = some (.servedOn d) := by
  simp [evalService, hm, hc, hconf, hd]

/-- 规则定理（第 90 条）：电子送达判决书、裁定书、调解书且受送达人提出需要纸质文书的，法院应当提供。 -/
theorem art90_paper_copy_duty_iff (e j r : Bool) :
    mustProvidePaperCopy e j r = true ↔ (e = true ∧ j = true ∧ r = true) := by
  cases e <;> cases j <;> cases r <;> decide

/-- 规则定理（第 91 条）：邮寄送达以回执上注明的收件日期为送达日期。 -/
theorem art91_postal_service_uses_receipt_day (inp : ServiceInput) (d : Nat)
    (hm : inp.method = .postal) (hd : inp.postalReceiptDay = some d) :
    evalService inp = some (.servedOn d) := by
  simp [evalService, hm, hd]

/-- 规则定理（第 95 条）：不满足下落不明或其他方式无法送达前提的，不得适用公告送达。 -/
theorem art95_public_notice_without_precondition_invalid (inp : ServiceInput)
    (hm : inp.method = .publicNotice) (hp : inp.otherMethodsExhaustedOrMissing = false) :
    evalService inp = some .invalidPreconditionNotMet := by
  simp [evalService, hm, hp]

/-- 规则定理（第 95 条）：公告发出后未满三十日时，处于公告期尚未视为送达。 -/
theorem art95_public_notice_before_30_days_pending (inp : ServiceInput) (issue q : Nat)
    (hm : inp.method = .publicNotice) (hp : inp.otherMethodsExhaustedOrMissing = true)
    (hi : inp.announcementIssueDay = some issue) (hq : inp.queryDay = some q)
    (hlt : q < issue + 30) :
    evalService inp = some .pendingService := by
  have hnot : ¬ (issue + publicNoticePeriodDays ≤ q) := by
    simp [publicNoticePeriodDays]
    omega
  simp [evalService, hm, hp, hi, hq, hnot]

/-- 规则定理（第 95 条）：公告发出后达到或超过三十日时，以发出日加 30 日视为送达。 -/
theorem art95_public_notice_on_or_after_30_days_served (inp : ServiceInput) (issue q : Nat)
    (hm : inp.method = .publicNotice) (hp : inp.otherMethodsExhaustedOrMissing = true)
    (hi : inp.announcementIssueDay = some issue) (hq : inp.queryDay = some q)
    (hge : issue + 30 ≤ q) :
    evalService inp = some (.servedOn (issue + 30)) := by
  simp [evalService, hm, hp, hi, hq, hge, publicNoticeDeemedDay, publicNoticePeriodDays]

/-- 核验定理（第 95 条）：公告视为送达日与发出公告日恒相隔 30 日。 -/
theorem art95_public_notice_exact_30_day_gap (issue : Nat) :
    publicNoticeDeemedDay issue - issue = 30 := by
  simp [publicNoticeDeemedDay, publicNoticePeriodDays]

/-- 具体算例（第 88–91、95 条）：核验五类送达方式、第 100 日发出公告之第 129/130/135 日两态、电子送达同意与纸质文书义务及 `none` 分支。 -/
theorem art88_91_95_service_periods_concrete :
    let base : ServiceInput :=
      { method := .direct, receiptSignDay := none, refusedReceipt := false
      , leftMode := none, leftRecordDay := none
      , recipientConsentedElectronic := false, electronicConfirmable := false
      , systemArrivalDay := none, postalReceiptDay := none
      , otherMethodsExhaustedOrMissing := false, announcementIssueDay := none
      , queryDay := none }
    evalService { base with method := .direct, receiptSignDay := some 105 } = some (.servedOn 105) ∧
    evalService { base with method := .direct, receiptSignDay := none } = none ∧
    evalService { base with method := .leftAtResidence, refusedReceipt := false, leftMode := some .recordedAtResidence, leftRecordDay := some 106 } = some .invalidPreconditionNotMet ∧
    evalService { base with method := .leftAtResidence, refusedReceipt := true, leftMode := some .recordedAtResidence, leftRecordDay := some 106 } = some (.servedOn 106) ∧
    evalService { base with method := .electronic, recipientConsentedElectronic := false, electronicConfirmable := true, systemArrivalDay := some 107 } = some .invalidConsentMissing ∧
    evalService { base with method := .electronic, recipientConsentedElectronic := true, electronicConfirmable := true, systemArrivalDay := some 107 } = some (.servedOn 107) ∧
    evalService { base with method := .postal, postalReceiptDay := some 108 } = some (.servedOn 108) ∧
    evalService { base with method := .publicNotice, otherMethodsExhaustedOrMissing := true, announcementIssueDay := some 100, queryDay := some 129 } = some .pendingService ∧
    evalService { base with method := .publicNotice, otherMethodsExhaustedOrMissing := true, announcementIssueDay := some 100, queryDay := some 130 } = some (.servedOn 130) ∧
    evalService { base with method := .publicNotice, otherMethodsExhaustedOrMissing := true, announcementIssueDay := some 100, queryDay := some 135 } = some (.servedOn 130) ∧
    evalService { base with method := .publicNotice, otherMethodsExhaustedOrMissing := true, announcementIssueDay := some 100, queryDay := none } = none ∧
    mustProvidePaperCopy true true true = true ∧
    mustProvidePaperCopy true true false = false := by
  decide

/-- Main.lean 演示输出入口：展示第 88–91、95 条送达日期与公告送达 30 日期间算例。 -/
def demoOutput : IO Unit := do
  let base : ServiceInput :=
    { method := .publicNotice, receiptSignDay := none, refusedReceipt := false
    , leftMode := none, leftRecordDay := none
    , recipientConsentedElectronic := false, electronicConfirmable := false
    , systemArrivalDay := none, postalReceiptDay := none
    , otherMethodsExhaustedOrMissing := true, announcementIssueDay := some 100
    , queryDay := some 129 }
  IO.println ""
  IO.println "《民事诉讼法（2023修正）》第88-91、95条送达方式与公告送达期间"
  IO.println s!"    - 国内法定送达方式数: {allServiceMethods.length}"
  IO.println s!"    - 第100日发出公告、第129日核查: {repr (evalService base)}"
  IO.println s!"    - 第100日发出公告、第130日核查: {repr (evalService { base with queryDay := some 130 })}"
  IO.println s!"    - 电子送达判决书受送达人要求纸质版: {mustProvidePaperCopy true true true}"

end CnLaw.Semantics.ServiceOfProcessPeriods
