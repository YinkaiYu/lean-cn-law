import Init.Omega

/-!
# CnLaw.Semantics.StampTaxSchedules — 《印花税法》证券单边征收、四类计税依据、一证多目与申报期限语义建模与核验

## 版本、外部官本与口径说明

- **外部官本声明**：本模块依据《中华人民共和国印花税法》（中华人民共和国主席令第 89 号，2021 年 6 月 10 日全国人民代表大会常务委员会通过，2022-07-01 施行）。经聚法现行有效版本核对，全文暂未收录于仓库 `corpus/`，本模块注释内全部中文引号引文均逐字抄录自随批核对的官本全文 `stamp_tax_law.txt`。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）。具体税目税率数值由本法所附《印花税税目税率表》确定，在本模块中作为十万分率自然数参数 `ratePer100k` 外置输入（例如 0.03% 对应 30、0.05% 对应 50、0.025% 对应 25、0.1% 对应 100），应纳税额统一以十万分之一分（`1/100000` 分）计，零除法、零舍入。日期以自然数日序号表示，期间口径遵循《民法典》第 201 条次日起算闭区间（`baseDay < d ∧ d ≤ baseDay + limitDays`）。未知金额或未知基准日以 `Option Nat` 承载，缺失时 `none` 不作推定。

## 核心规范与机器核验结论

1. **证券交易单边向出让方征收**（第 3 条）：证券交易印花税对证券交易的出让方征收，不对受让方征收。经证明：受让方应纳税额恒为 `some 0`，出让方按成交金额乘以适用税率计税。
2. **四类计税依据与不含列明增值税**（第 5 条、第 8 条）：应税合同与应税产权转移书据的计税依据为所列金额扣除列明的增值税税款；应税营业账簿为实收资本（股本）与资本公积合计金额；证券交易为成交金额。经证明：四类计税依据编号覆盖 1 至 4；合同与产权转移书据列明增值税时，计税依据与列明增值税之和恒等于所列总金额；总金额缺失（`none`）或列明增值税超过总金额时不作推定，留待有权机关核定或者当事人另行主张后认定。
3. **一证多目分列与未分列从高、多方分别计税及营业账簿增量计税**（第 9 条、第 10 条、第 11 条）：经证明：同一应税凭证载有两个以上税目事项时，分别列明金额按各自税率计算的应纳税额恒不超过未分别列明金额从高适用税率时的应纳税额；多方当事人书立同一凭证各自按涉及金额计税之和恒等于各方涉及金额总和乘以适用税率；已缴印花税的营业账簿在以后年度未增加时增加部分应纳税额为 0，增加时已缴基数与增加额之和恒等于本年合计金额。以同一凭证载有买卖事项 200,000 元（十万分率 30）与借款事项 800,000 元（十万分率 5）为例，分别列明应纳税 100 元，未分别列明从高适用十万分率 30 则应纳税 300 元，多缴 200 元。
4. **按季/按年/按次 15 日申报与证券按周 5 日解缴**（第 16 条）：按季、按年、按次计征自终了之日或纳税义务发生之日起 15 日内申报缴纳，证券交易扣缴义务人自每周终了之日起 5 日内申报解缴。经证明：起算基准日当日不计入，次日起至届满日内按期，次日之后逾期；基准日缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。

## 建模边界

建模边界：具体税目税率数值由本法所附《印花税税目税率表》确定并作为十万分率参数外置输入，本模块不建模凭证性质归类、第 6 条无列明金额时的市场价格/政府定价核定、第 7 条证券收盘价与面值确定、第 12 条八项法定免税凭证及国务院专项减免政策，亦不建模节假日顺延。
-/

namespace CnLaw.Semantics.StampTaxSchedules

/-! ## 一、四类计税依据与证券交易单边征收（第 3 条、第 5 条、第 8 条） -/

/-- 印花税四类计税依据类别（第 5 条）：
“印花税的计税依据如下：”
“（一）应税合同的计税依据，为合同所列的金额，不包括列明的增值税税款；”
“（二）应税产权转移书据的计税依据，为产权转移书据所列的金额，不包括列明的增值税税款；”
“（三）应税营业账簿的计税依据，为账簿记载的实收资本（股本）、资本公积合计金额；”
“（四）证券交易的计税依据，为成交金额。” -/
inductive TaxBaseCategory where
  | taxableContract
  | propertyTransferDeed
  | businessBook
  | securitiesTrade
  deriving DecidableEq, Repr

/-- 四类计税依据对应的法定项号（1 至 4）。 -/
def categoryNumber : TaxBaseCategory → Nat
  | .taxableContract => 1
  | .propertyTransferDeed => 2
  | .businessBook => 3
  | .securitiesTrade => 4

/-- 第 5 条列举的全部四类计税依据清单。 -/
def allCategories : List TaxBaseCategory :=
  [.taxableContract, .propertyTransferDeed, .businessBook, .securitiesTrade]

/-- 定理 1（第 5 条）：四类计税依据总数恒为 4，且法定项号依次覆盖 1 至 4。 -/
theorem art5_four_categories_conserved :
    allCategories.length = 4 ∧
      allCategories.map categoryNumber = [1, 2, 3, 4] := by
  decide

/-- 证券交易当事人角色（第 3 条第 2 款）：
“证券交易印花税对证券交易的出让方征收，不对受让方征收。” -/
inductive SecuritiesPartyRole where
  | transferor
  | transferee
  deriving DecidableEq, Repr

/-- 合同或产权转移书据计税依据（分，第 5 条第 1、2 项）：
扣除列明的增值税税款；若所列总金额为 `none`，或列明的增值税税款超过总金额，不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def contractOrDeedTaxBase (statedAmountFen statedVatFen : Option Nat) : Option Nat :=
  match statedAmountFen, statedVatFen with
  | none, _ => none
  | some total, none => some total
  | some total, some vat =>
    if vat ≤ total then some (total - vat) else none

/-- 营业账簿计税依据（分，第 5 条第 3 项）：实收资本（股本）与资本公积合计金额。 -/
def businessBookTaxBase (paidInCapitalFen capitalReserveFen : Option Nat) : Option Nat :=
  match paidInCapitalFen, capitalReserveFen with
  | some cap, some res => some (cap + res)
  | _, _ => none

/-- 应纳税额（以 `1/100000` 分计，零舍入，第 8 条）：
“印花税的应纳税额按照计税依据乘以适用税率计算。” -/
def computeTaxPer100k (taxBaseFen ratePer100k : Nat) : Nat :=
  taxBaseFen * ratePer100k

/-- 证券交易印花税应纳税额（以 `1/100000` 分计，第 3 条第 2 款、第 5 条第 4 项、第 8 条）。
受让方一律不征收（`some 0`）；出让方按成交金额乘以适用税率计算，成交金额缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalSecuritiesStampTax (role : SecuritiesPartyRole) (tradeAmountFen : Option Nat)
    (ratePer100k : Nat) : Option Nat :=
  match role with
  | .transferee => some 0
  | .transferor =>
    match tradeAmountFen with
    | none => none
    | some amt => some (computeTaxPer100k amt ratePer100k)

/-- 定理 2（第 3 条第 2 款）：证券交易印花税不对受让方征收，受让方应纳税额恒为 `some 0`。 -/
theorem art3_securities_transferee_zero_tax (tradeAmountFen : Option Nat) (rate : Nat) :
    evalSecuritiesStampTax .transferee tradeAmountFen rate = some 0 := by
  rfl

/-- 定理 3（第 3 条第 2 款、第 8 条）：证券交易出让方在成交金额明确时，按成交金额乘以适用税率计税；成交金额缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art3_securities_transferor_taxed (amt rate : Nat) :
    evalSecuritiesStampTax .transferor (some amt) rate = some (amt * rate) ∧
      evalSecuritiesStampTax .transferor none rate = none := by
  constructor <;> rfl

/-- 定理 4（第 5 条第 1 项）：应税合同列明增值税税款且未超总金额时，计税依据为总金额减除列明增值税，且两者之和等于总金额。 -/
theorem art5_contract_excludes_stated_vat (total vat : Nat) (h : vat ≤ total) :
    contractOrDeedTaxBase (some total) (some vat) = some (total - vat) ∧
      (total - vat) + vat = total := by
  constructor
  · simp [contractOrDeedTaxBase, h]
  · omega

/-- 定理 5（第 5 条第 2 项）：应税产权转移书据未列明增值税时按所列全部金额计税，列明增值税超过总金额时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art5_deed_excludes_stated_vat (total vat : Nat) (hgt : total < vat) :
    contractOrDeedTaxBase (some total) none = some total ∧
      contractOrDeedTaxBase (some total) (some vat) = none := by
  have hnot : ¬ (vat ≤ total) := by omega
  simp [contractOrDeedTaxBase, hnot]

/-- 定理 6（第 5 条第 1、2 项）：合同或产权转移书据所列金额缺失（`none`）时，计税依据不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art5_missing_amount_returns_none (vat : Option Nat) :
    contractOrDeedTaxBase none vat = none := by
  rfl

/-- 定理 7（第 5 条第 3 项）：营业账簿计税依据等于实收资本（股本）与资本公积之和；任一项缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art5_business_book_base_sum (cap res : Nat) :
    businessBookTaxBase (some cap) (some res) = some (cap + res) ∧
      businessBookTaxBase none (some res) = none ∧
      businessBookTaxBase (some cap) none = none := by
  refine ⟨rfl, rfl, rfl⟩

/-! ## 二、营业账簿以后年度增量计税（第 11 条） -/

/-- 营业账簿以后年度增加额（分，第 11 条）：
“已缴纳印花税的营业账簿，以后年度记载的实收资本（股本）、资本公积合计金额比已缴纳印花税的实收资本（股本）、资本公积合计金额增加的，按照增加部分计算应纳税额。” -/
def businessBookIncrementalBase (priorTaxedFen currentTotalFen : Nat) : Nat :=
  currentTotalFen - priorTaxedFen

/-- 营业账簿以后年度增量应纳税额（以 `1/100000` 分计，第 11 条）。 -/
def businessBookIncrementalTax (priorTaxedFen currentTotalFen ratePer100k : Nat) : Nat :=
  computeTaxPer100k (businessBookIncrementalBase priorTaxedFen currentTotalFen) ratePer100k

/-- 定理 8（第 11 条）：营业账簿以后年度合计金额未高于已缴税基数时，增加部分应纳税额恒为 0。 -/
theorem art11_business_book_incremental_zero_if_no_increase (prior curr rate : Nat)
    (h : curr ≤ prior) :
    businessBookIncrementalTax prior curr rate = 0 := by
  unfold businessBookIncrementalTax businessBookIncrementalBase computeTaxPer100k
  have hz : curr - prior = 0 := by omega
  rw [hz]
  simp

/-- 定理 9（第 11 条）：营业账簿以后年度合计金额高于已缴税基数时，已缴基数与本次计税增加额之和恒等于本年合计金额。 -/
theorem art11_business_book_incremental_conserved (prior curr : Nat) (h : prior ≤ curr) :
    prior + businessBookIncrementalBase prior curr = curr := by
  unfold businessBookIncrementalBase
  omega

/-! ## 三、一证多目与多方书立同一凭证（第 9 条、第 10 条） -/

/-- 同一应税凭证内的单项税目事项（第 9 条）：
“同一应税凭证载有两个以上税目事项并分别列明金额的，按照各自适用的税目税率分别计算应纳税额；未分别列明金额的，从高适用税率。” -/
structure ScheduleItem where
  amountFen : Nat
  ratePer100k : Nat
  deriving DecidableEq, Repr

/-- 凭证各事项金额之和。 -/
def sumItemAmounts : List ScheduleItem → Nat
  | [] => 0
  | it :: rest => it.amountFen + sumItemAmounts rest

/-- 凭证所涉各税目中的最高税率（十万分率）。 -/
def maxItemRate : List ScheduleItem → Nat
  | [] => 0
  | it :: rest => Nat.max it.ratePer100k (maxItemRate rest)

/-- 分别列明金额时，按各自适用税目税率分别计算的应纳税额之和（以 `1/100000` 分计，第 9 条）。 -/
def separateItemsTax : List ScheduleItem → Nat
  | [] => 0
  | it :: rest => computeTaxPer100k it.amountFen it.ratePer100k + separateItemsTax rest

/-- 未分别列明金额时，从高适用税率计算的应纳税额（以 `1/100000` 分计，第 9 条）。 -/
def combinedHighestRateTax (items : List ScheduleItem) : Nat :=
  computeTaxPer100k (sumItemAmounts items) (maxItemRate items)

/-- 辅助性质：任意上界税率 `M` 不小于列表中每一项税率时，分别计税之和不超过合计金额乘以 `M`。 -/
private theorem separateItemsTax_le_mul_bound (items : List ScheduleItem) (M : Nat)
    (hM : maxItemRate items ≤ M) :
    separateItemsTax items ≤ sumItemAmounts items * M := by
  induction items with
  | nil => simp [separateItemsTax, sumItemAmounts]
  | cons it rest ih =>
    simp only [maxItemRate, Nat.max_def] at hM
    have hHeadRate : it.ratePer100k ≤ M := by
      split at hM <;> omega
    have hTailMax : maxItemRate rest ≤ M := by
      split at hM <;> omega
    have hHead : it.amountFen * it.ratePer100k ≤ it.amountFen * M :=
      Nat.mul_le_mul_left it.amountFen hHeadRate
    have hTail : separateItemsTax rest ≤ sumItemAmounts rest * M := ih hTailMax
    simp only [separateItemsTax, sumItemAmounts, computeTaxPer100k]
    rw [Nat.add_mul]
    exact Nat.add_le_add hHead hTail

/-- 定理 10（第 9 条）：同一应税凭证载有多个税目事项时，分别列明金额各自计税的应纳税额恒不超过未分别列明金额从高适用税率时的应纳税额。 -/
theorem art9_separate_listing_le_highest_rate (items : List ScheduleItem) :
    separateItemsTax items ≤ combinedHighestRateTax items := by
  unfold combinedHighestRateTax computeTaxPer100k
  exact separateItemsTax_le_mul_bound items (maxItemRate items) (Nat.le_refl _)

/-- 多方书立同一凭证时，各当事人各自按涉及金额计算的应纳税额之和（第 10 条）：
“同一应税凭证由两方以上当事人书立的，按照各自涉及的金额分别计算应纳税额。” -/
def multipartyTaxSum (partyAmounts : List Nat) (ratePer100k : Nat) : Nat :=
  match partyAmounts with
  | [] => 0
  | amt :: rest => computeTaxPer100k amt ratePer100k + multipartyTaxSum rest ratePer100k

/-- 各方涉及金额之和。 -/
def sumPartyAmounts : List Nat → Nat
  | [] => 0
  | amt :: rest => amt + sumPartyAmounts rest

/-- 定理 11（第 10 条）：两方以上当事人书立同一应税凭证时，各方各自按涉及金额计税之和恒等于各方涉及金额总和乘以适用税率。 -/
theorem art10_multiparty_tax_sum_conserved (partyAmounts : List Nat) (rate : Nat) :
    multipartyTaxSum partyAmounts rate = computeTaxPer100k (sumPartyAmounts partyAmounts) rate := by
  induction partyAmounts with
  | nil => simp [multipartyTaxSum, sumPartyAmounts, computeTaxPer100k]
  | cons amt rest ih =>
    simp only [multipartyTaxSum, sumPartyAmounts, computeTaxPer100k] at *
    rw [ih, Nat.add_mul]

/-! ## 四、申报缴纳税款与证券按周解缴期限（第 16 条） -/

/-- 印花税计征与解缴周期类别（第 16 条）：
“印花税按季、按年或者按次计征。实行按季、按年计征的，纳税人应当自季度、年度终了之日起十五日内申报缴纳税款；实行按次计征的，纳税人应当自纳税义务发生之日起十五日内申报缴纳税款。”
“证券交易印花税按周解缴。证券交易印花税扣缴义务人应当自每周终了之日起五日内申报解缴税款以及银行结算的利息。” -/
inductive FilingSchedule where
  | quarterly
  | annually
  | perTransaction
  | securitiesWeekly
  deriving DecidableEq, Repr

/-- 法定申报或解缴期限天数（第 16 条）：按季/按年/按次为 15 日，证券按周为 5 日。 -/
def filingDeadlineDays : FilingSchedule → Nat
  | .quarterly => 15
  | .annually => 15
  | .perTransaction => 15
  | .securitiesWeekly => 5

/-- 申报是否按期判定（遵循次日起算闭区间：`baseDay < filingDay ∧ filingDay ≤ baseDay + limitDays`，第 16 条）。
起算基准日（终了之日或纳税义务发生之日）为 `none` 时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def isTimelyFiling (sched : FilingSchedule) (baseDay : Option Nat) (filingDay : Nat) : Option Bool :=
  match baseDay with
  | none => none
  | some b => some (decide (b < filingDay ∧ filingDay ≤ b + filingDeadlineDays sched))

/-- 定理 12（第 16 条）：起算基准日缺失（`none`）时，申报期限判定不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art16_filing_missing_base_day_returns_none (sched : FilingSchedule) (d : Nat) :
    isTimelyFiling sched none d = none := by
  rfl

/-- 定理 13（第 16 条第 1 款）：按季、按年、按次 15 日申报期内，起算基准日当日不计入（`false`），次日（`b + 1`）至第 15 日（`b + 15`）均按期（`true`），第 16 日（`b + 16`）逾期（`false`）。 -/
theorem art16_regular_filing_15_days_bounds (sched : FilingSchedule)
    (hreg : sched = .quarterly ∨ sched = .annually ∨ sched = .perTransaction) (b : Nat) :
    isTimelyFiling sched (some b) b = some false ∧
    isTimelyFiling sched (some b) (b + 1) = some true ∧
    isTimelyFiling sched (some b) (b + 15) = some true ∧
    isTimelyFiling sched (some b) (b + 16) = some false := by
  rcases hreg with rfl | rfl | rfl <;>
    simp [isTimelyFiling, filingDeadlineDays] <;> omega

/-- 定理 14（第 16 条第 2 款）：证券交易按周 5 日解缴期内，每周终了当日不计入（`false`），次日（`b + 1`）至第 5 日（`b + 5`）均按期（`true`），第 6 日（`b + 6`）逾期（`false`）。 -/
theorem art16_securities_weekly_5_days_bounds (b : Nat) :
    isTimelyFiling .securitiesWeekly (some b) b = some false ∧
    isTimelyFiling .securitiesWeekly (some b) (b + 1) = some true ∧
    isTimelyFiling .securitiesWeekly (some b) (b + 5) = some true ∧
    isTimelyFiling .securitiesWeekly (some b) (b + 6) = some false := by
  simp [isTimelyFiling, filingDeadlineDays]

/-! ## 五、具体算例核验（第 3 条、第 5 条、第 8 条至第 11 条、第 16 条） -/

/-- 定理 15（第 3 条、第 5 条、第 9 条、第 11 条具体算例）：
- 合同总价 1,130,000 元含列明增值税 130,000 元，计税依据为 1,000,000 元（100,000,000 分）；
- 证券交易成交 500,000 元（外置十万分率 100），出让方应纳税 500 元，受让方为 0 元；
- 同一凭证载买卖 200,000 元（十万分率 30）与借款 800,000 元（十万分率 5），分别列明应纳税 100 元，未分别列明从高适用十万分率 30 应纳税 300 元；
- 营业账簿从已缴基数 1,000,000 元增至 1,500,000 元（十万分率 25），按增加额 500,000 元计税 125 元；
- 合同金额为 `none` 时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art3_art5_art9_art11_tax_concrete :
    contractOrDeedTaxBase (some 113000000) (some 13000000) = some 100000000 ∧
    contractOrDeedTaxBase none (some 13000000) = none ∧
    evalSecuritiesStampTax .transferor (some 50000000) 100 = some 5000000000 ∧
    evalSecuritiesStampTax .transferee (some 50000000) 100 = some 0 ∧
    separateItemsTax [⟨20000000, 30⟩, ⟨80000000, 5⟩] = 1000000000 ∧
    combinedHighestRateTax [⟨20000000, 30⟩, ⟨80000000, 5⟩] = 3000000000 ∧
    businessBookIncrementalTax 100000000 150000000 25 = 1250000000 := by
  decide

/-- 定理 16（第 16 条申报与解缴期限具体算例）：
基准日为第 100 日时：
- 按季申报：第 100 日 `false`、第 101 日 `true`、第 115 日 `true`、第 116 日 `false`；
- 证券按周解缴：第 100 日 `false`、第 101 日 `true`、第 105 日 `true`、第 106 日 `false`；
- 基准日为 `none` 时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art16_filing_deadlines_concrete :
    isTimelyFiling .quarterly (some 100) 100 = some false ∧
    isTimelyFiling .quarterly (some 100) 101 = some true ∧
    isTimelyFiling .quarterly (some 100) 115 = some true ∧
    isTimelyFiling .quarterly (some 100) 116 = some false ∧
    isTimelyFiling .securitiesWeekly (some 100) 100 = some false ∧
    isTimelyFiling .securitiesWeekly (some 100) 101 = some true ∧
    isTimelyFiling .securitiesWeekly (some 100) 105 = some true ∧
    isTimelyFiling .securitiesWeekly (some 100) 106 = some false ∧
    isTimelyFiling .perTransaction none 105 = none := by
  decide

/-- 演示输出摘要，供 `Main.lean` 汇总打印。 -/
def demoOutput : String :=
  "StampTaxSchedules: unilateral securities tax, 4 bases excl. VAT, multi-item highest-rate, multiparty sum, incremental book, and 15d/5d filing verified (16 theorems)."

end CnLaw.Semantics.StampTaxSchedules
