import Init

/-!
# CnLaw.Semantics.DepositInsuranceCap — 《存款保险条例》被保险存款范围、50 万元偿付限额与 7 个工作日偿付语义建模与守恒证明

版本与外部官本声明：本模块依据《存款保险条例（2015）》（国务院令第 660 号，2015 年 5 月 1 日起施行；
经聚法现行有效版本核对，暂未收录于仓库 `corpus/`，原文取自第五批交接包
`batch5_fulltexts/deposit_insurance_regulation.txt`）第四条、第五条与第十九条，对被保险存款范围与除外情形、
同一存款人在同一家投保机构 50 万元最高偿付限额合并计算、超额部分清算受偿守恒、基金管理机构同顺位代位债权
以及 7 个工作日足额偿付期限进行 Lean 4 正面核验。

计量口径：货币金额统一以分（fen）为计量单位（1 元 = 100 分，法定最高偿付限额人民币 50 万元 = 50,000,000 分）；
偿付期限以工作日序号自然数表示，情形发生工作日与实际偿付工作日均以 `Option Nat` 承载（`none` 表示尚未发生或未核定，
不静默归零），起算口径遵循《民法典》第 201 条第 1 款次日起算闭区间（`triggerWorkday < payWorkday ∧ payWorkday ≤ triggerWorkday + 7`）。

1. **被保险存款范围与三类法定除外**（第 4 条）：“被保险存款包括投保机构吸收的人民币存款和外币存款。但是，
   金融机构同业存款、投保机构的高级管理人员在本投保机构的存款以及存款保险基金管理机构规定不予保险的其他存款除外。”
   经证明：人民币存款与外币存款在非属三类除外情形时纳入被保险存款，金融机构同业存款、本投保机构高管存款及
   基金管理机构规定不予保险的其他存款均明确排除（`art4_rmb_and_fx_insured`、`art4_excluded_categories_not_insured`）。

2. **50 万元最高偿付限额合并计算、超额清算受偿守恒与同顺位代位债权**（第 5 条）：“存款保险实行限额偿付，
   最高偿付限额为人民币50万元。”“同一存款人在同一家投保机构所有被保险存款账户的存款本金和利息合并计算的资金数额
   在最高偿付限额以内的，实行全额偿付；超出最高偿付限额的部分，依法从投保机构清算财产中受偿。”
   “存款保险基金管理机构偿付存款人的被保险存款后，即在偿付金额范围内取得该存款人对投保机构相同清偿顺序的债权。”
   经证明：同一存款人在同一家投保机构全部被保险账户本息合并总额恒等于基金偿付额与清算受偿超额部分之和
   （`art5_payout_and_excess_conserved`）；基金偿付额恒不超过 50,000,000 分（`art5_payout_bounded_by_cap`）；
   合并本息未超过 50 万元时实行全额偿付且超额部分为 0（`art5_within_cap_full_payout`），超出 50 万元时偿付 50 万元
   且超出部分转入清算财产受偿（`art5_above_cap_capped_and_excess_pos`）；基金管理机构代位取得的同顺位债权数额
   恒等于其实际偿付额，且代位债权与存款人超额清算债权之和恒等于被保险存款本息总额
   （`art5_subrogation_equals_payout`、`art5_subrogation_and_excess_conserved`）；
   不予保险账户不计入合并本息与基金偿付（`art4_art5_excluded_account_zero_contribution`）。

3. **四类偿付触发情形与 7 个工作日足额偿付期限**（第 19 条）：“有下列情形之一的，存款人有权要求存款保险基金管理机构
   在本条例规定的限额内，使用存款保险基金偿付存款人的被保险存款：”“存款保险基金管理机构应当依照本条例的规定，
   在前款规定情形发生之日起7个工作日内足额偿付存款。”经证明：四类触发情形列举守恒为 4 项
   （`art19_four_trigger_events`）；情形发生日当日不计入、次日至第 7 个工作日闭区间内足额偿付属按期履职、
   第 8 个工作日及之后属逾期偿付，缺失日期时返回 `none`（`art19_missing_date_returns_none`、
   `art19_start_workday_excluded`、`art19_day7_timely`、`art19_day8_overdue`）。

4. **具体算例**（第 4 条、第 5 条、第 19 条）：同一存款人在同一投保机构持有本金 30 万元加利息 1 万元人民币账户
   与折合 19 万元外币账户（合计恰为 500,000 元 = 50,000,000 分）时全额获赔 500,000 元、超额为 0；
   若外币账户增至 190,000.01 元（合计 500,000.01 元 = 50,000,001 分），仅多出 1 分即产生 1 分超额部分须从清算财产受偿，
   而同业存款账户即使余额 100 万元亦获赔 0 元（`art4_art5_cap_boundary_concrete`）；
   第 10 个工作日发生破产受理情形时，第 17 个工作日偿付合规、第 18 个工作日即构成逾期（`art19_seven_workdays_concrete`）。

建模边界：本模块不建模保费费率与风险处置方案选择，亦不建模外币汇率折算标准、第 5 条第 4 款社会保险基金与住房公积金
另行偿付办法以及投保机构清算财产的实际清偿率。与仓库既有 `Bankruptcy/Deposit.lean` 及 `Insurance/Subrogation.lean`
条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.DepositInsuranceCap

/-! ## 一、法定常量与被保险存款范围（第 4 条、第 5 条） -/

/-- 第 5 条第 1 款：存款保险最高偿付限额人民币 50 万元，折合 50,000,000 分。 -/
def statutoryMaxCapFen : Nat := 50000000

/-- 第 19 条第 2 款：足额偿付法定期限 7 个工作日。 -/
def statutoryRepaymentWorkdays : Nat := 7

/-- 第 4 条：存款账户币种与法定除外类别。 -/
inductive DepositCategory where
  /-- 投保机构吸收的一般人民币存款（纳入被保险存款）。 -/
  | rmbGeneral
  /-- 投保机构吸收的一般外币存款（纳入被保险存款）。 -/
  | fxGeneral
  /-- 金融机构同业存款（法定除外）。 -/
  | interbank
  /-- 投保机构的高级管理人员在本投保机构的存款（法定除外）。 -/
  | seniorExecutiveOwnBank
  /-- 存款保险基金管理机构规定不予保险的其他存款（法定除外）。 -/
  | otherExcludedByAgency
  deriving Repr, DecidableEq

/-- 第 4 条：判定某类存款是否属于被保险存款。 -/
def isInsuredDepositCategory : DepositCategory → Bool
  | .rmbGeneral             => true
  | .fxGeneral              => true
  | .interbank              => false
  | .seniorExecutiveOwnBank => false
  | .otherExcludedByAgency  => false

/-- 第 4–5 条：单个存款账户记录（本金与利息统一折算为分）。 -/
structure DepositAccount where
  category : DepositCategory
  principalFen : Nat
  interestFen : Nat
  deriving Repr, DecidableEq

/-- 第 5 条第 2 款：单个账户计入被保险存款合并基数的本息和（非被保险存款计 0）。 -/
def accountInsuredAmountFen (acct : DepositAccount) : Nat :=
  if isInsuredDepositCategory acct.category then
    acct.principalFen + acct.interestFen
  else
    0

/-- 第 5 条第 2 款：同一存款人在同一家投保机构所有被保险存款账户的本金和利息合并总额（分）。 -/
def aggregateInsuredBalanceFen : List DepositAccount → Nat
  | [] => 0
  | a :: rest => accountInsuredAmountFen a + aggregateInsuredBalanceFen rest

/-! ## 二、限额偿付、清算受偿与代位求偿权（第 5 条） -/

/-- 第 5 条第 2–3 款：限额偿付结算结果（全额单位：分）。 -/
structure RepaymentBreakdown where
  /-- 被保险存款本息合并总额（分）。 -/
  totalInsuredBalanceFen : Nat
  /-- 存款保险基金直接偿付金额（不超过 50,000,000 分）。 -/
  fundPayoutFen : Nat
  /-- 超出最高偿付限额、依法从投保机构清算财产中受偿的部分（分）。 -/
  liquidationExcessFen : Nat
  /-- 基金管理机构偿付后取得的与该存款人相同清偿顺序的代位债权额（分）。 -/
  agencySubrogatedClaimFen : Nat
  /-- 是否构成限额内全额偿付。 -/
  isFullRepayment : Bool
  deriving Repr, DecidableEq

/-- 第 5 条第 2–3 款：按指定限额（默认为法定 50 万元）计算合并偿付、超额清算与同顺位代位债权。 -/
def computeRepaymentWithCap (capFen : Nat) (accounts : List DepositAccount) : RepaymentBreakdown :=
  let total := aggregateInsuredBalanceFen accounts
  let payout := Nat.min total capFen
  let excess := total - payout
  { totalInsuredBalanceFen := total
  , fundPayoutFen := payout
  , liquidationExcessFen := excess
  , agencySubrogatedClaimFen := payout
  , isFullRepayment := total ≤ capFen
  }

/-- 第 5 条：按法定最高偿付限额人民币 50 万元（50,000,000 分）计算偿付结果。 -/
def computeStatutoryRepayment (accounts : List DepositAccount) : RepaymentBreakdown :=
  computeRepaymentWithCap statutoryMaxCapFen accounts

/-- 第 5 条：账户清单缺失（`none`）时不静默归零，返回 `none`。 -/
def evalDepositInsuranceClaim (accounts : Option (List DepositAccount)) : Option RepaymentBreakdown :=
  accounts.map computeStatutoryRepayment

/-! ## 三、偿付触发情形与 7 个工作日偿付期限（第 19 条） -/

/-- 第 19 条第 1 款：存款人有权要求使用存款保险基金偿付的四类法定情形。 -/
inductive RepaymentTriggerEvent where
  /-- 第 1 项：存款保险基金管理机构担任投保机构的接管组织。 -/
  | agencyTakeover
  /-- 第 2 项：存款保险基金管理机构实施被撤销投保机构的清算。 -/
  | revokedInstitutionLiquidation
  /-- 第 3 项：人民法院裁定受理对投保机构的破产申请。 -/
  | courtAcceptedBankruptcy
  /-- 第 4 项：经国务院批准的其他情形。 -/
  | stateCouncilApprovedOther
  deriving Repr, DecidableEq

/-- 第 19 条第 1 款：四类触发情形的完整列举。 -/
def allRepaymentTriggers : List RepaymentTriggerEvent :=
  [ .agencyTakeover
  , .revokedInstitutionLiquidation
  , .courtAcceptedBankruptcy
  , .stateCouncilApprovedOther
  ]

/-- 第 19 条第 2 款：7 个工作日偿付期限履职状态。 -/
inductive RepaymentTimeliness where
  /-- 偿付工作日早于或等于触发日，尚未进入次日起算期间。 -/
  | notYetStarted
  /-- 在触发情形发生之日起 7 个工作日内足额偿付。 -/
  | timelyWithinSevenWorkdays
  /-- 超过 7 个工作日，构成未及时足额偿付。 -/
  | overdueBeyondSevenWorkdays
  deriving Repr, DecidableEq

/-- 第 19 条第 2 款：7 个工作日偿付期限核验输入；触发日与偿付日均为 `Option Nat`。 -/
structure RepaymentDeadlineInput where
  triggerEvent : RepaymentTriggerEvent
  triggerWorkday : Option Nat
  repaymentWorkday : Option Nat
  deriving Repr, DecidableEq

/-- 第 19 条第 2 款：依“在前款规定情形发生之日起7个工作日内足额偿付存款”与次日起算规则判定时效。 -/
def evalRepaymentTimeliness (inp : RepaymentDeadlineInput) : Option RepaymentTimeliness :=
  match inp.triggerWorkday, inp.repaymentWorkday with
  | some t, some p =>
    if p ≤ t then
      some .notYetStarted
    else if p ≤ t + statutoryRepaymentWorkdays then
      some .timelyWithinSevenWorkdays
    else
      some .overdueBeyondSevenWorkdays
  | _, _ => none

/-! ## 四、全称定理、守恒定理与具体算例（第 4、5、19 条） -/

/-- 第 4 条：投保机构吸收的一般人民币存款和外币存款均属于被保险存款。 -/
theorem art4_rmb_and_fx_insured :
    isInsuredDepositCategory .rmbGeneral = true ∧
    isInsuredDepositCategory .fxGeneral = true := by
  decide

/-- 第 4 条：金融机构同业存款、本投保机构高管存款及基金管理机构规定不予保险的其他存款均除外。 -/
theorem art4_excluded_categories_not_insured :
    isInsuredDepositCategory .interbank = false ∧
    isInsuredDepositCategory .seniorExecutiveOwnBank = false ∧
    isInsuredDepositCategory .otherExcludedByAgency = false := by
  decide

/-- 第 4–5 条：不予保险的账户对合并被保险存款总额贡献恒为 0。 -/
theorem art4_art5_excluded_account_zero_contribution (a : DepositAccount)
    (h : isInsuredDepositCategory a.category = false) :
    accountInsuredAmountFen a = 0 := by
  simp [accountInsuredAmountFen, h]

/-- 第 5 条金额守恒：基金偿付额与超额清算受偿部分之和恒等于合并被保险存款本息总额。 -/
theorem art5_payout_and_excess_conserved (accounts : List DepositAccount) :
    let r := computeStatutoryRepayment accounts
    r.fundPayoutFen + r.liquidationExcessFen = r.totalInsuredBalanceFen := by
  simp [computeStatutoryRepayment, computeRepaymentWithCap, Nat.min_def]
  split <;> omega

/-- 第 5 条限额上界：基金偿付额恒不超过法定最高偿付限额 50,000,000 分（人民币 50 万元）。 -/
theorem art5_payout_bounded_by_cap (accounts : List DepositAccount) :
    (computeStatutoryRepayment accounts).fundPayoutFen ≤ statutoryMaxCapFen := by
  simp [computeStatutoryRepayment, computeRepaymentWithCap, Nat.min_def]
  split <;> omega

/-- 第 5 条第 2 款：合并本息在 50 万元以内时实行全额偿付，且超额清算部分为 0。 -/
theorem art5_within_cap_full_payout (accounts : List DepositAccount)
    (h : aggregateInsuredBalanceFen accounts ≤ statutoryMaxCapFen) :
    let r := computeStatutoryRepayment accounts
    r.fundPayoutFen = r.totalInsuredBalanceFen ∧
    r.liquidationExcessFen = 0 ∧
    r.isFullRepayment = true := by
  simp [computeStatutoryRepayment, computeRepaymentWithCap, Nat.min_def]
  split <;> omega

/-- 第 5 条第 2 款：合并本息超出 50 万元时，基金按 50 万元限额偿付，且超额清算部分严格大于 0。 -/
theorem art5_above_cap_capped_and_excess_pos (accounts : List DepositAccount)
    (h : statutoryMaxCapFen < aggregateInsuredBalanceFen accounts) :
    let r := computeStatutoryRepayment accounts
    r.fundPayoutFen = statutoryMaxCapFen ∧
    r.liquidationExcessFen = r.totalInsuredBalanceFen - statutoryMaxCapFen ∧
    0 < r.liquidationExcessFen ∧
    r.isFullRepayment = false := by
  simp [computeStatutoryRepayment, computeRepaymentWithCap, Nat.min_def]
  split <;> omega

/-- 第 5 条第 3 款：基金管理机构代位取得的同顺位债权额恒等于其实际偿付额。 -/
theorem art5_subrogation_equals_payout (accounts : List DepositAccount) :
    let r := computeStatutoryRepayment accounts
    r.agencySubrogatedClaimFen = r.fundPayoutFen := by
  rfl

/-- 第 5 条第 3 款债权守恒：基金管理机构代位债权与存款人超额清算债权之和恒等于被保险存款本息总额。 -/
theorem art5_subrogation_and_excess_conserved (accounts : List DepositAccount) :
    let r := computeStatutoryRepayment accounts
    r.agencySubrogatedClaimFen + r.liquidationExcessFen = r.totalInsuredBalanceFen := by
  simp [computeStatutoryRepayment, computeRepaymentWithCap, Nat.min_def]
  split <;> omega

/-- 第 5 条：账户清单缺失（`none`）时返回 `none`，不静默按空账户归零。 -/
theorem art5_missing_accounts_returns_none :
    evalDepositInsuranceClaim none = none := by
  rfl

/-- 第 19 条第 1 款：存款人有权要求基金偿付的法定触发情形总数守恒为 4 项。 -/
theorem art19_four_trigger_events :
    allRepaymentTriggers.length = 4 := by
  decide

/-- 第 19 条第 2 款：触发工作日或偿付工作日缺失（`none`）时返回 `none`。 -/
theorem art19_missing_date_returns_none (ev : RepaymentTriggerEvent) (x : Option Nat) :
    evalRepaymentTimeliness { triggerEvent := ev, triggerWorkday := none, repaymentWorkday := x } = none ∧
    evalRepaymentTimeliness { triggerEvent := ev, triggerWorkday := x, repaymentWorkday := none } = none := by
  cases x <;> constructor <;> rfl

/-- 第 19 条第 2 款：情形发生当日不计入 7 个工作日计算。 -/
theorem art19_start_workday_excluded (ev : RepaymentTriggerEvent) (t : Nat) :
    evalRepaymentTimeliness { triggerEvent := ev, triggerWorkday := some t, repaymentWorkday := some t } =
      some .notYetStarted := by
  simp [evalRepaymentTimeliness]

/-- 第 19 条第 2 款：情形发生次日至第 7 个工作日内完成偿付均为按期足额偿付。 -/
theorem art19_day7_timely (ev : RepaymentTriggerEvent) (t p : Nat)
    (h1 : t < p) (h2 : p ≤ t + statutoryRepaymentWorkdays) :
    evalRepaymentTimeliness { triggerEvent := ev, triggerWorkday := some t, repaymentWorkday := some p } =
      some .timelyWithinSevenWorkdays := by
  have hle : ¬ p ≤ t := by omega
  simp [evalRepaymentTimeliness, hle, h2]

/-- 第 19 条第 2 款：第 8 个工作日及以后偿付均构成逾期。 -/
theorem art19_day8_overdue (ev : RepaymentTriggerEvent) (t p : Nat)
    (h : t + statutoryRepaymentWorkdays < p) :
    evalRepaymentTimeliness { triggerEvent := ev, triggerWorkday := some t, repaymentWorkday := some p } =
      some .overdueBeyondSevenWorkdays := by
  have h1 : ¬ p ≤ t := by simp [statutoryRepaymentWorkdays] at h; omega
  have h2 : ¬ p ≤ t + statutoryRepaymentWorkdays := by omega
  simp [evalRepaymentTimeliness, h1, h2]

/-- 第 4–5 条具体算例：同一存款人本息合计 500,000.00 元（50,000,000 分）全额获赔、超额 0 分；
多出 1 分达 500,000.01 元（50,000,001 分）即触发 1 分清算受偿与 50,000,000 分同顺位代位债权；
同业存款 1,000,000 元不纳入被保险存款，偿付额为 0。 -/
theorem art4_art5_cap_boundary_concrete :
    let exactCapAccounts : List DepositAccount :=
      [ { category := .rmbGeneral, principalFen := 30000000, interestFen := 1000000 }
      , { category := .fxGeneral, principalFen := 19000000, interestFen := 0 }
      ]
    let oneFenOverAccounts : List DepositAccount :=
      [ { category := .rmbGeneral, principalFen := 30000000, interestFen := 1000000 }
      , { category := .fxGeneral, principalFen := 19000001, interestFen := 0 }
      ]
    let excludedOnlyAccounts : List DepositAccount :=
      [ { category := .interbank, principalFen := 100000000, interestFen := 0 }
      , { category := .seniorExecutiveOwnBank, principalFen := 20000000, interestFen := 0 }
      ]
    (computeStatutoryRepayment exactCapAccounts).fundPayoutFen = 50000000 ∧
    (computeStatutoryRepayment exactCapAccounts).liquidationExcessFen = 0 ∧
    (computeStatutoryRepayment exactCapAccounts).isFullRepayment = true ∧
    (computeStatutoryRepayment oneFenOverAccounts).fundPayoutFen = 50000000 ∧
    (computeStatutoryRepayment oneFenOverAccounts).liquidationExcessFen = 1 ∧
    (computeStatutoryRepayment oneFenOverAccounts).agencySubrogatedClaimFen = 50000000 ∧
    (computeStatutoryRepayment oneFenOverAccounts).isFullRepayment = false ∧
    (computeStatutoryRepayment excludedOnlyAccounts).totalInsuredBalanceFen = 0 ∧
    (computeStatutoryRepayment excludedOnlyAccounts).fundPayoutFen = 0 := by
  decide

/-- 第 19 条具体算例：第 10 个工作日人民法院裁定受理破产申请时，第 10 日当日不计入、
第 11 日至第 17 日均属 7 个工作日内足额偿付、第 18 日即构成逾期，缺失日期返回 `none`。 -/
theorem art19_seven_workdays_concrete :
    evalRepaymentTimeliness
      { triggerEvent := .courtAcceptedBankruptcy, triggerWorkday := some 10, repaymentWorkday := some 10 } =
      some .notYetStarted ∧
    evalRepaymentTimeliness
      { triggerEvent := .courtAcceptedBankruptcy, triggerWorkday := some 10, repaymentWorkday := some 11 } =
      some .timelyWithinSevenWorkdays ∧
    evalRepaymentTimeliness
      { triggerEvent := .courtAcceptedBankruptcy, triggerWorkday := some 10, repaymentWorkday := some 17 } =
      some .timelyWithinSevenWorkdays ∧
    evalRepaymentTimeliness
      { triggerEvent := .courtAcceptedBankruptcy, triggerWorkday := some 10, repaymentWorkday := some 18 } =
      some .overdueBeyondSevenWorkdays ∧
    evalRepaymentTimeliness
      { triggerEvent := .agencyTakeover, triggerWorkday := some 10, repaymentWorkday := none } =
      none := by
  decide

/-- Main.lean 演示输出入口：展示《存款保险条例》第 4、5、19 条偿付限额与 7 个工作日算例。 -/
def demoOutput : IO Unit := do
  let overCap := computeStatutoryRepayment
    [ { category := .rmbGeneral, principalFen := 30000000, interestFen := 1000000 }
    , { category := .fxGeneral, principalFen := 19000001, interestFen := 0 }
    ]
  let day17 := evalRepaymentTimeliness
    { triggerEvent := .courtAcceptedBankruptcy, triggerWorkday := some 10, repaymentWorkday := some 17 }
  let day18 := evalRepaymentTimeliness
    { triggerEvent := .courtAcceptedBankruptcy, triggerWorkday := some 10, repaymentWorkday := some 18 }
  IO.println ""
  IO.println "《存款保险条例》第4、5、19条50万元偿付限额与7个工作日偿付"
  IO.println s!"    - 合计500,000.01元(50,000,001分): 基金偿付={overCap.fundPayoutFen}分, 清算受偿={overCap.liquidationExcessFen}分, 代位债权={overCap.agencySubrogatedClaimFen}分"
  IO.println s!"    - 第10工作日破产受理, 第17日/第18日偿付: {repr day17} / {repr day18}"

end CnLaw.Semantics.DepositInsuranceCap
