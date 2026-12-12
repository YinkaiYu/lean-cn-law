import Init

/-!
# CnLaw.Semantics.ContractorPaymentRetention — 《建设工程质量保证金管理办法》缺陷责任期、3% 预留上限、禁止重复预留与 90/14 天期限语义建模与精确核验

## 外部官本声明与计量口径
- **外部官本来源**：《建设工程质量保证金管理办法（2017修订）》（建质〔2017〕138号，住房和城乡建设部、财政部2017年6月20日印发，2017年7月1日起施行；经聚法现行有效版本核对，暂未收录于仓库 `corpus/`）。
- **核心条文**：第二条第三款（缺陷责任期一般 1 年最长不超过 2 年）、第六条（竣工前已缴履约保证金或采用工程质量保证担保、保险等其他保证方式的不得重复预留）、第七条（保证金总预留比例与替代银行保函金额均不得高于工程价款结算总额的 3%）、第八条（发包人原因致无法竣工验收时提交竣工验收报告 90 天后自动进入缺陷责任期）、第十一条（14 天内核实、无约定时核实后 14 天内返还、14 天不答复经催告后 14 天仍不答复视同认可返还申请）。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）；3% 预留上限判定采用精确整数交叉相乘（`amountFen * 100 ≤ settlementTotalFen * 3`），超额部分拆分采用百分之一分（`1/100` 分）确保零截断、总额完整；缺陷责任期以月数建模（一般 12 个月、最长 24 个月）避免闰年歧义；90 天与 14 天日序期间与 `CivilTimeLimits.lean`（《民法典》第二百零一条第一款次日起算、闭区间）保持一致，起始当日不计入。未约定或未发生的日期、数额以 `Option Nat` 承载，不作推定。

## 核心发现与机器核验内容
1. **缺陷责任期一般 1 年、最长 2 年上限**（第二条第三款）：合同未约定期限（`none`）时按一般期限 12 个月处理；合同约定超过 24 个月的依法受 24 个月上限约束，经全称证明有效缺陷责任期恒不超过 24 个月。
2. **禁止与履约保证金及其他保证方式重复预留**（第六条）：工程项目竣工前已缴纳履约保证金的，发包人不得同时预留质量保证金；采用工程质量保证担保、工程质量保险等其他保证方式的，无论是否竣工均不得再预留保证金。
3. **3% 预留比例与银行保函同口径上限及差额确定**（第七条）：无论采取现金预留还是银行保函替代，均受 `amountFen * 100 ≤ settlementTotalFen * 3` 精确约束；经证明在百分之一分口径下，合规部分与超额部分之和恒等于发包人主张预留或保函总额。以工程价款结算总额 10,000,000.00 元（1,000,000,000 分）为例，300,000.00 元（30,000,000 分）合规且超额为 0，300,000.01 元（多 1 分）即超出法定 3% 上限。
4. **发包人原因 90 天自动进入缺陷责任期与 14+14 天视同认可**（第八条、第十一条）：发包人原因致无法按期竣工验收的，承包人提交竣工验收报告日为 `s` 时，次日起算 90 日内（含 `s + 90`）尚未自动进入，`s + 91` 日起自动进入缺陷责任期；接到返还申请日为 `a` 时，14 天核实期为 `a + 1` 至 `a + 14`（`a` 当日与 `a + 15` 日均不在期内）；14 天内不答复且经催告（催告日 `u > a + 14`）后 14 天内仍不答复的，于 `u + 15` 日起视同认可返还申请，未催告（`urgeDay = none`）时不触发视同认可。

## 正交关系与建模边界
- **正交关系**：本模块聚焦建设工程质量保证金的预留上限、防重复预留、缺陷责任期起算与返还核实程序；与仓库既有 `CnLaw/Semantics/CivilCommercial/Contracts/ConstructionPricePriority.lean`（建设工程价款优先受偿权）、`CnLaw/Semantics/CivilCommercial/Contracts/ConstructionTerminationPrice.lean`（合同解除后工程价款结算）正交。
- **建模边界**：本模块不建模工程缺陷是否由承包人原因造成的专业技术鉴定（第九条）、维修费用合理性评估、合同约定的保证金计息方式（第三条）、违约金具体数额计算，以及《民法典》第二百零三条期间末日遇法定节假日顺延（须结合具体日历另行核定）——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.ContractorPaymentRetention

/-! ## 一、缺陷责任期期限与禁止重复预留（第二条、第六条） -/

/-- 法定一般缺陷责任期（月，第二条第三款）：“缺陷责任期一般为1年，最长不超过2年，由发、承包双方在合同中约定。” -/
def defaultDefectMonths : Nat := 12

/-- 法定最长缺陷责任期上限（月，第二条第三款）：2 年即 24 个月。 -/
def maxDefectMonths : Nat := 24

/-- 有效缺陷责任期（月）：未约定（`none`）按一般期限 12 个月计，约定超过 24 个月按上限 24 个月截断。 -/
def effectiveDefectMonths (agreedMonths : Option Nat) : Nat :=
  match agreedMonths with
  | none   => defaultDefectMonths
  | some m => min m maxDefectMonths

/-- 合同约定缺陷责任期是否符合最长不超过 2 年的要求（第二条第三款）。 -/
def isAgreedDefectPeriodValid (m : Nat) : Bool :=
  m ≤ maxDefectMonths

/-- 保证金预留资格情形（第六条）。 -/
structure RetentionEligibility where
  projectCompleted         : Bool
  performanceBondPaid      : Bool
  alternativeGuaranteeUsed : Bool
  deriving DecidableEq, Repr

/-- 是否允许预留工程质量保证金（第六条）：
“在工程项目竣工前，已经缴纳履约保证金的，发包人不得同时预留工程质量保证金。”
“采用工程质量保证担保、工程质量保险等其他保证方式的，发包人不得再预留保证金。” -/
def retentionPermitted (e : RetentionEligibility) : Bool :=
  !(!e.projectCompleted && e.performanceBondPaid) && !e.alternativeGuaranteeUsed

/-! ## 二、3% 预留比例与银行保函上限（第七条） -/

/-- 保证金担保形式（第七条）：从工程款预留保证金，或以银行保函替代预留保证金。 -/
inductive RetentionForm where
  | cashRetention
  | bankGuarantee
  deriving DecidableEq, Repr

/-- 3% 上限精确判定（第七条，精确整数交叉相乘，无除法截断误差）：
“发包人应按照合同约定方式预留保证金，保证金总预留比例不得高于工程价款结算总额的3%。合同约定由承包人以银行保函替代预留保证金的，保函金额不得高于工程价款结算总额的3%。” -/
def withinThreePercentCap (_form : RetentionForm) (settlementTotalFen amountFen : Nat) : Bool :=
  decide (amountFen * 100 ≤ settlementTotalFen * 3)

/-- 3% 上限下合规部分（单位：百分之一分，`min (amountFen * 100) (settlementTotalFen * 3)`）。 -/
def legalRetentionCentiFen (settlementTotalFen amountFen : Nat) : Nat :=
  min (amountFen * 100) (settlementTotalFen * 3)

/-- 超出 3% 法定上限的违规部分（单位：百分之一分）。 -/
def excessRetentionCentiFen (settlementTotalFen amountFen : Nat) : Nat :=
  if amountFen * 100 > settlementTotalFen * 3 then
    amountFen * 100 - settlementTotalFen * 3
  else
    0

/-! ## 三、缺陷责任期起算与 14 天核实返还（第八条、第十一条） -/

/-- 工程无法按规定期限进行竣工验收的原因归属（第八条）。 -/
inductive AcceptanceDelayCause where
  | timely
  | contractorFault
  | employerFault
  deriving DecidableEq, Repr

/-- 发包人原因致无法按期竣工验收时是否已自动进入缺陷责任期（第八条，遵循《民法典》第 201 条第 1 款次日起算）：
“由于发包人原因导致工程无法按规定期限进行竣工验收的，在承包人提交竣工验收报告90天后，工程自动进入缺陷责任期。”
提交日 `submitDay` 不计入，第 1 天至第 90 天为 `submitDay + 1` 至 `submitDay + 90`，90 天后即 `currentDay > submitDay + 90`。 -/
def autoEnteredDefectPeriod (cause : AcceptanceDelayCause)
    (reportSubmitDay : Option Nat) (currentDay : Nat) : Bool :=
  match cause, reportSubmitDay with
  | .employerFault, some s => decide (currentDay > s + 90)
  | _, _                   => false

/-- 缺陷责任期实际起算日（第八条）：
“缺陷责任期从工程通过竣工验收之日起计。由于承包人原因导致工程无法按规定期限进行竣工验收的，缺陷责任期从实际通过竣工验收之日起计。”
发包人原因时按提交竣工验收报告 90 天后的次日（`s + 91`）自动起算；相应日期未提供时返回 `none`。 -/
def defectPeriodStartDay (cause : AcceptanceDelayCause)
    (actualAcceptanceDay : Option Nat) (reportSubmitDay : Option Nat) : Option Nat :=
  match cause with
  | .timely | .contractorFault => actualAcceptanceDay
  | .employerFault             => reportSubmitDay.map (fun s => s + 91)

/-- 14 天法定期限内判定（第十一条，遵循《民法典》第 201 条第 1 款次日起算闭区间：`startDay < currentDay ∧ currentDay ≤ startDay + 14`）。 -/
def within14Days (startDay currentDay : Nat) : Bool :=
  decide (startDay < currentDay ∧ currentDay ≤ startDay + 14)

/-- 超过 14 天法定期限判定（第十一条：`currentDay > startDay + 14`）。 -/
def past14Days (startDay currentDay : Nat) : Bool :=
  decide (currentDay > startDay + 14)

/-- 返还保证金申请视同认可判定（第十一条）：
“发包人在接到承包人返还保证金申请后，应于14天内会同承包人按照合同约定的内容进行核实。”
“发包人在接到承包人返还保证金申请后14天内不予答复，经催告后14天内仍不予答复，视同认可承包人的返还保证金申请。”
需同时满足：首次 14 天内未答复、已于首次 14 天届满后催告（`urgeDay = some u` 且 `u > appDay + 14`）、催告后 14 天内仍未答复且当前已超过 `u + 14`。 -/
def deemedApprovedReturn (appDay : Nat) (repliedInInitial14 : Bool)
    (urgeDay : Option Nat) (repliedInUrge14 : Bool) (currentDay : Nat) : Bool :=
  match urgeDay with
  | none => false
  | some u =>
      !repliedInInitial14 &&
      decide (u > appDay + 14) &&
      !repliedInUrge14 &&
      past14Days u currentDay

/-- 核实无异议后法定默认返还截止日（第十一条）：
“对返还期限没有约定或者约定不明确的，发包人应当在核实后14天内将保证金返还承包人，逾期未返还的，依法承担违约责任。” -/
def refundDueDay (verifyDay : Nat) (agreedRefundDays : Option Nat) : Nat :=
  match agreedRefundDays with
  | none   => verifyDay + 14
  | some d => verifyDay + d

/-! ## 四、规则定理与数额核验 -/

/-- 第二条第三款缺陷责任期上限定理：无论合同是否约定或约定多长，有效缺陷责任期恒不超过 24 个月（2 年）。 -/
theorem art2_effective_defect_months_le_24 (agreed : Option Nat) :
    effectiveDefectMonths agreed ≤ maxDefectMonths := by
  cases agreed with
  | none => simp [effectiveDefectMonths, defaultDefectMonths, maxDefectMonths]
  | some m => simp [effectiveDefectMonths, maxDefectMonths]; omega

/-- 第二条第三款未约定默认 1 年定理：合同未约定缺陷责任期（`none`）时，有效缺陷责任期为 12 个月。 -/
theorem art2_unstipulated_defaults_to_12_months :
    effectiveDefectMonths none = 12 := by
  decide

/-- 第六条第一款竣工前已缴履约保证金禁止同时预留定理。 -/
theorem art6_pre_completion_performance_bond_forbids_retention (e : RetentionEligibility)
    (hNotDone : e.projectCompleted = false)
    (hBond : e.performanceBondPaid = true) :
    retentionPermitted e = false := by
  simp [retentionPermitted, hNotDone, hBond]

/-- 第六条第二款采用其他保证方式禁止再预留定理：无论是否竣工，已采用工程质量保证担保或保险的不得再预留保证金。 -/
theorem art6_alternative_guarantee_forbids_retention (e : RetentionEligibility)
    (hAlt : e.alternativeGuaranteeUsed = true) :
    retentionPermitted e = false := by
  simp [retentionPermitted, hAlt]

/-- 第六条竣工后无其他保证方式允许预留定理：工程已竣工且未采用其他保证方式时，允许依约预留保证金。 -/
theorem art6_post_completion_without_alt_permits_retention (e : RetentionEligibility)
    (hDone : e.projectCompleted = true)
    (hNoAlt : e.alternativeGuaranteeUsed = false) :
    retentionPermitted e = true := by
  simp [retentionPermitted, hDone, hNoAlt]

/-- 第七条 3% 预留与超额拆解守恒定理：合规部分与超额部分之和（百分之一分）恒等于发包人主张预留或保函总额（折算为百分之一分）。 -/
theorem art7_retention_split_conserved (settlementTotalFen amountFen : Nat) :
    legalRetentionCentiFen settlementTotalFen amountFen +
    excessRetentionCentiFen settlementTotalFen amountFen = amountFen * 100 := by
  unfold legalRetentionCentiFen excessRetentionCentiFen
  split <;> omega

/-- 第七条 3% 合规与零超额充要定理：发包人预留或保函在 3% 上限内当且仅当超额部分为 0。 -/
theorem art7_within_cap_iff_zero_excess (form : RetentionForm) (settlementTotalFen amountFen : Nat) :
    withinThreePercentCap form settlementTotalFen amountFen = true ↔
    excessRetentionCentiFen settlementTotalFen amountFen = 0 := by
  unfold withinThreePercentCap excessRetentionCentiFen
  simp only [decide_eq_true_eq]
  split <;> omega

/-- 第七条银行保函与现金预留同口径上限定理：银行保函替代预留与现金预留适用完全相同的 3% 上限判定。 -/
theorem art7_bank_guarantee_same_cap_as_cash (settlementTotalFen amountFen : Nat) :
    withinThreePercentCap .bankGuarantee settlementTotalFen amountFen =
    withinThreePercentCap .cashRetention settlementTotalFen amountFen := by
  rfl

/-- 第八条发包人原因 90 天自动起算精确边界定理：提交竣工验收报告日为 `s` 时，第 90 天（`s + 90`）尚未自动进入，第 91 天（`s + 91`）自动进入。 -/
theorem art8_employer_delay_90_day_boundary (s : Nat) :
    autoEnteredDefectPeriod .employerFault (some s) (s + 90) = false ∧
    autoEnteredDefectPeriod .employerFault (some s) (s + 91) = true := by
  simp [autoEnteredDefectPeriod]

/-- 第八条非发包人原因或未提交验收报告不触发 90 天自动进入定理。 -/
theorem art8_contractor_fault_or_missing_report_no_auto_entry (s d : Nat) :
    autoEnteredDefectPeriod .contractorFault (some s) d = false ∧
    autoEnteredDefectPeriod .employerFault none d = false := by
  simp [autoEnteredDefectPeriod]

/-- 第十一条 14 天次日起算闭区间边界定理：起始当日 `a` 不在期内，次日 `a + 1` 与届满日 `a + 14` 在期内，次日 `a + 15` 逾期。 -/
theorem art11_14_day_period_boundaries (a : Nat) :
    within14Days a a = false ∧
    within14Days a (a + 1) = true ∧
    within14Days a (a + 14) = true ∧
    within14Days a (a + 15) = false ∧
    past14Days a (a + 14) = false ∧
    past14Days a (a + 15) = true := by
  simp [within14Days, past14Days]

/-- 第十一条未催告不触发视同认可定理：即便首次 14 天未答复，未催告（`urgeDay = none`）时不得视同认可返还申请。 -/
theorem art11_no_urge_no_deemed_approval (appDay cur : Nat) (r1 r2 : Bool) :
    deemedApprovedReturn appDay r1 none r2 cur = false := by
  rfl

/-- 第十一条首次 14 天内已答复或催告后 14 天内已答复均不触发视同认可定理。 -/
theorem art11_replied_prevents_deemed_approval (appDay u cur : Nat) :
    deemedApprovedReturn appDay true (some u) false cur = false ∧
    deemedApprovedReturn appDay false (some u) true cur = false := by
  simp [deemedApprovedReturn]

/-- 第十一条未约定返还期限默认核实后 14 天定理。 -/
theorem art11_default_refund_due_14_days (verifyDay : Nat) :
    refundDueDay verifyDay none = verifyDay + 14 := by
  rfl

/-! ## 五、反空洞具体算例（`decide` 核验） -/

/-- 第二条、第六条、第七条具体算例：
缺陷责任期未约定为 12 个月、约定 24 个月合法、约定 25 个月违规并截断为 24 个月；
竣工前已缴履约保证金或已投保质量保险均禁止预留；
结算总额 10,000,000.00 元（1,000,000,000 分）时，300,000.00 元合规且超额为 0，
300,000.01 元（多 1 分）超出 3% 上限，超额恰为 100 百分之一分（1 分）。 -/
theorem art2_6_7_cap_and_no_double_concrete :
    effectiveDefectMonths none = 12 ∧
    isAgreedDefectPeriodValid 24 = true ∧
    isAgreedDefectPeriodValid 25 = false ∧
    effectiveDefectMonths (some 25) = 24 ∧
    retentionPermitted { projectCompleted := false, performanceBondPaid := true, alternativeGuaranteeUsed := false } = false ∧
    retentionPermitted { projectCompleted := true, performanceBondPaid := true, alternativeGuaranteeUsed := false } = true ∧
    retentionPermitted { projectCompleted := true, performanceBondPaid := false, alternativeGuaranteeUsed := true } = false ∧
    withinThreePercentCap .cashRetention 1000000000 30000000 = true ∧
    excessRetentionCentiFen 1000000000 30000000 = 0 ∧
    withinThreePercentCap .cashRetention 1000000000 30000001 = false ∧
    withinThreePercentCap .bankGuarantee 1000000000 30000001 = false ∧
    excessRetentionCentiFen 1000000000 30000001 = 100 := by
  decide

/-- 第八条与第十一条 90 天及 14+14 天期限具体算例：
承包人第 100 日提交竣工验收报告且系发包人原因延误：第 190 日尚未自动进入，第 191 日自动进入缺陷责任期；
承包人第 200 日提交返还申请：14 天核实期为第 201 日至第 214 日（第 200 日与第 215 日均不在期内）；
发包人未答复，承包人第 215 日催告后发包人仍未答复：第 229 日尚未视同认可，第 230 日视同认可；未催告（`none`）则第 230 日仍不视同认可。 -/
theorem art8_11_periods_concrete :
    autoEnteredDefectPeriod .employerFault (some 100) 190 = false ∧
    autoEnteredDefectPeriod .employerFault (some 100) 191 = true ∧
    defectPeriodStartDay .employerFault none (some 100) = some 191 ∧
    within14Days 200 200 = false ∧
    within14Days 200 201 = true ∧
    within14Days 200 214 = true ∧
    within14Days 200 215 = false ∧
    deemedApprovedReturn 200 false (some 215) false 229 = false ∧
    deemedApprovedReturn 200 false (some 215) false 230 = true ∧
    deemedApprovedReturn 200 false none false 230 = false := by
  decide

/-- Main.lean 演示输出入口：《建设工程质量保证金管理办法》第 2、6、7、8、11 条具体算例演示。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《建设工程质量保证金管理办法》第2、6、7、8、11条保证金预留与返还"
  IO.println s!"    - 结算10,000,000元(3%上限): 预留300,000.00元合规={withinThreePercentCap .cashRetention 1000000000 30000000} / 300,000.01元合规={withinThreePercentCap .cashRetention 1000000000 30000001}"
  IO.println s!"    - 发包人原因90天自动起算(提交日100): 第190日={autoEnteredDefectPeriod .employerFault (some 100) 190} / 第191日={autoEnteredDefectPeriod .employerFault (some 100) 191}"
  IO.println s!"    - 14+14天视同认可(申请200日,催告215日): 第229日={deemedApprovedReturn 200 false (some 215) false 229} / 第230日={deemedApprovedReturn 200 false (some 215) false 230}"

end CnLaw.Semantics.ContractorPaymentRetention
