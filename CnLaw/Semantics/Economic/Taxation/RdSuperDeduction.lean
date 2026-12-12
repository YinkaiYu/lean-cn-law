/-
# 研发费用税前加计扣除政策（财政部、税务总局公告 2023 年第 7 号；财税〔2015〕119 号；财税〔2018〕64 号）

外部官本依据（暂未收录于仓库 `corpus/`，全部逐字引文均核对自随批官本全文
`batch5_fulltexts/rd_super_deduction_policy.txt`、`rd_deduction_119.txt`、`rd_deduction_64.txt`）：
1. 《财政部、税务总局关于进一步完善研发费用税前加计扣除政策的公告（2023）》
   （财政部、税务总局公告 2023 年第 7 号，2023-03-26 发布，2023-01-01 起执行，现行有效）第一条；
2. 《财政部、国家税务总局、科技部关于完善研究开发费用税前加计扣除政策的通知》
   （财税〔2015〕119 号，2015-11-02 发布，2016-01-01 起执行，部分失效——比例由 2023 年第 7 号公告更新、
   境外委托禁令由财税〔2018〕64 号废止）第一条（一）6、第二条 1、第三条 2、第四条、第五条 1；
3. 《财政部、税务总局、科技部关于企业委托境外研究开发费用税前加计扣除有关政策问题的通知》
   （财税〔2018〕64 号，2018-06-25 发布，2018-01-01 起执行，现行有效）第一条、第六条。

核心逐字引文：
- 2023 年第 7 号公告第一条：“企业开展研发活动中实际发生的研发费用，未形成无形资产计入当期损益的，在按规定据实扣除的基础上，自2023年1月1日起，再按照实际发生额的100%在税前加计扣除；形成无形资产的，自2023年1月1日起，按照无形资产成本的200%在税前摊销。”
- 财税〔2015〕119 号第一条（一）6：“此项费用总额不得超过可加计扣除研发费用总额的10%。”
- 财税〔2015〕119 号第二条 1：“企业委托外部机构或个人进行研发活动所发生的费用，按照费用实际发生额的80%计入委托方研发费用并计算加计扣除，受托方不得再进行加计扣除。”
- 财税〔2015〕119 号第三条 2：“企业应对研发费用和生产经营费用分别核算，准确、合理归集各项费用支出，对划分不清的，不得实行加计扣除。”
- 财税〔2015〕119 号第五条 1：“本通知适用于会计核算健全、实行查账征收并能够准确归集研发费用的居民企业。”
- 财税〔2018〕64 号第一条：“委托境外进行研发活动所发生的费用，按照费用实际发生额的80%计入委托方的委托境外研发费用。委托境外研发费用不超过境内符合条件的研发费用三分之二的部分，可以按规定在企业所得税前加计扣除。”
- 财税〔2018〕64 号第六条：“本通知所称委托境外进行研发活动不包括委托境外个人进行的研发活动。”

建模边界：
- 费用与成本均以整数分（或 `1/9` 分、`1/100` 分、`1/300` 分精确有理缩放单位）表示，全程零浮点、零舍入误差；
- 不建模行业主营业务收入 50% 判定细则、集成电路及工业母机等专项 120%/220% 政策、关联交易定价调整、
  技术合同登记程序及地市级科技部门异议鉴定程序。
-/

namespace CnLaw.Semantics.RdSuperDeduction

/-- 研发支出的会计处理方式（2023 年第 7 号公告第一条）。 -/
inductive RdAccountingTreatment where
  /-- 未形成无形资产计入当期损益（费用化：据实扣除 + 100% 加计扣除 = 200% 税前扣除）。 -/
  | expensed
  /-- 形成无形资产（资本化：按无形资产成本的 200% 在税前摊销）。 -/
  | capitalized
  deriving DecidableEq, Repr

/-- 财税〔2015〕119 号第四条：不适用税前加计扣除政策的七类负面清单行业。 -/
inductive ExcludedIndustry where
  /-- 1. 烟草制造业。 -/
  | tobaccoManufacturing
  /-- 2. 住宿和餐饮业。 -/
  | accommodationAndCatering
  /-- 3. 批发和零售业。 -/
  | wholesaleAndRetail
  /-- 4. 房地产业。 -/
  | realEstate
  /-- 5. 租赁和商务服务业。 -/
  | leasingAndBusinessServices
  /-- 6. 娱乐业。 -/
  | entertainment
  /-- 7. 财政部和国家税务总局规定的其他行业。 -/
  | otherMinistrySpecified
  deriving DecidableEq, Repr

/-- 负面清单行业法定序号（1 至 7）。 -/
def excludedIndustryNumber : ExcludedIndustry → Nat
  | .tobaccoManufacturing => 1
  | .accommodationAndCatering => 2
  | .wholesaleAndRetail => 3
  | .realEstate => 4
  | .leasingAndBusinessServices => 5
  | .entertainment => 6
  | .otherMinistrySpecified => 7

/-- 财税〔2015〕119 号第四条全部七类负面清单行业列表。 -/
def allExcludedIndustries : List ExcludedIndustry :=
  [ .tobaccoManufacturing
  , .accommodationAndCatering
  , .wholesaleAndRetail
  , .realEstate
  , .leasingAndBusinessServices
  , .entertainment
  , .otherMinistrySpecified
  ]

/-- 委托研发中的当事方身份（财税〔2015〕119 号第二条 1）。 -/
inductive EntrustmentRole where
  /-- 委托方：按实际发生额的 80% 计入委托方研发费用。 -/
  | principal
  /-- 受托方：不得再进行加计扣除。 -/
  | trustee
  deriving DecidableEq, Repr

/-- 委托境外研发的受托对象类型（财税〔2018〕64 号第一条、第六条）。 -/
inductive OverseasCounterparty where
  /-- 境外机构：按 80% 计入且不超过境内符合条件研发费用的三分之二。 -/
  | institution
  /-- 境外个人：不包括在内，不得加计扣除。 -/
  | individual
  deriving DecidableEq, Repr

/-- 企业适用加计扣除政策的主体与核算前提（财税〔2015〕119 号第三条 2、第四条、第五条 1）。 -/
structure RdEnterpriseQualification where
  /-- 是否为会计核算健全、实行查账征收并能够准确归集研发费用的居民企业。 -/
  isAuditAssessedResident : Bool
  /-- 是否对研发费用和生产经营费用分别核算、划分清楚。 -/
  isSeparatelyAccounted : Bool
  /-- 若落入负面清单行业，则为 `some industry`；不属于负面清单行业则为 `none`。 -/
  excludedIndustry : Option ExcludedIndustry
  deriving DecidableEq, Repr

/-- 判断企业是否满足税前加计扣除的主体、行业与核算前提。 -/
def isEligibleEnterprise (q : RdEnterpriseQualification) : Bool :=
  q.isAuditAssessedResident && q.isSeparatelyAccounted && q.excludedIndustry.isNone

/--
2023 年第 7 号公告第一条：计算单笔符合条件研发费用的税前总扣除/摊销基数（单位：分）。
- 费用化（未形成无形资产）：据实扣除 `amount` + 100% 加计扣除 `amount` = `2 * amount`；
- 资本化（形成无形资产）：按无形资产成本的 200% 在税前摊销 = `2 * amount`。
-/
def totalPreTaxDeductionFen (treatment : RdAccountingTreatment) (amountFen : Nat) : Nat :=
  match treatment with
  | .expensed => amountFen + amountFen
  | .capitalized => 2 * amountFen

/--
2023 年第 7 号公告第一条：计算单笔符合条件研发费用的额外加计扣除/摊销增量（单位：分）。
无论是费用化额外加计 100%，还是资本化由 100% 提至 200%，额外增量均为 `amountFen`。
-/
def extraSuperDeductionFen (treatment : RdAccountingTreatment) (amountFen : Nat) : Nat :=
  match treatment with
  | .expensed => amountFen
  | .capitalized => amountFen

/--
结合企业主体/行业/核算前提与 `Option Nat` 费用额，计算税前总扣除/摊销基数（单位：分）。
- 费用额缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定；
- 不符合主体、行业或分别核算前提时，加计扣除不适用（加计扣除额为 0）。
-/
def evalExtraSuperDeductionFen
    (q : RdEnterpriseQualification)
    (treatment : RdAccountingTreatment)
    (amountFen : Option Nat) : Option Nat :=
  match amountFen with
  | none => none
  | some amt =>
    if isEligibleEnterprise q then
      some (extraSuperDeductionFen treatment amt)
    else
      some 0

/--
财税〔2015〕119 号第一条（一）6：其他相关费用不得超过可加计扣除研发费用总额的 10%。
设前五项允许加计扣除的研发费用合计为 `baseFiveFen`（单位：分），其他相关费用实际发生额为
`otherActualFen`（单位：分）。
由 `otherEligible / (baseFive + otherEligible) ≤ 1/10` 等价于 `otherEligible ≤ baseFive / 9`，
在 `1/9` 分精确整数单位下：
- 允许计入的其他相关费用（`1/9` 分）= `min (9 * otherActualFen) baseFiveFen`；
- 可加计扣除研发费用总额（`1/9` 分）= `9 * baseFiveFen + otherEligibleNinthFen`。
-/
def otherExpenseEligibleNinthFen (baseFiveFen otherActualFen : Nat) : Nat :=
  min (9 * otherActualFen) baseFiveFen

/-- 可加计扣除研发费用总额（单位：`1/9` 分，含前五项及受 10% 上限约束的其他相关费用）。 -/
def totalEligibleRdNinthFen (baseFiveFen otherActualFen : Nat) : Nat :=
  9 * baseFiveFen + otherExpenseEligibleNinthFen baseFiveFen otherActualFen

/--
财税〔2015〕119 号第二条 1：境内委托外部机构或个人进行研发活动，
按实际发生额的 80% 计入委托方研发费用并计算加计扣除，受托方不得再进行加计扣除。
计算结果单位为 `1/100` 分（即 `80 * actualFen` 表示 `80% * actualFen`）。
-/
def domesticEntrustmentEligibleHundredthFen (role : EntrustmentRole) (actualFen : Nat) : Nat :=
  match role with
  | .principal => 80 * actualFen
  | .trustee => 0

/--
财税〔2018〕64 号第一条、第六条：委托境外进行研发活动。
- 委托境外机构：按费用实际发生额的 80% 计入委托方的委托境外研发费用，且不超过境内符合条件的研发费用
  三分之二（`2/3`）的部分可加计扣除；
- 委托境外个人：不包括在内，不得加计扣除（恒为 0）。
计算结果单位为 `1/300` 分：`240 * overseasActualFen` 精确等于 `80% * overseasActualFen`（以 `1/300` 分计），
`200 * domesticEligibleFen` 精确等于 `(2/3) * domesticEligibleFen`（以 `1/300` 分计）。
-/
def overseasEntrustmentEligibleThreeHundredthFen
    (counterparty : OverseasCounterparty)
    (overseasActualFen domesticEligibleFen : Nat) : Nat :=
  match counterparty with
  | .institution => min (240 * overseasActualFen) (200 * domesticEligibleFen)
  | .individual => 0

/-! ### 公理化正面核验定理（18 条） -/

/-- 1. 财税〔2015〕119 号第四条：负面清单行业共 7 类，编号覆盖 1 至 7。 -/
theorem negative_list_seven_industries_conserved :
    allExcludedIndustries.length = 7 ∧
    allExcludedIndustries.map excludedIndustryNumber = [1, 2, 3, 4, 5, 6, 7] := by
  decide

/-- 2. 财税〔2015〕119 号第四条：七类负面清单行业编号单射互斥。 -/
theorem negative_list_industry_injective (a b : ExcludedIndustry)
    (h : excludedIndustryNumber a = excludedIndustryNumber b) : a = b := by
  cases a <;> cases b <;> simp [excludedIndustryNumber] at h ⊢

/-- 3. 2023 年第 7 号公告第一条（费用化）：未形成无形资产时额外加计 100%，税前总扣除为实际发生额的 200%。 -/
theorem announcement7_expense_super_deduction_100pct (actualFen : Nat) :
    extraSuperDeductionFen .expensed actualFen = actualFen ∧
    totalPreTaxDeductionFen .expensed actualFen = 2 * actualFen := by
  constructor
  · rfl
  · simp [totalPreTaxDeductionFen]
    omega

/-- 4. 2023 年第 7 号公告第一条（资本化）：形成无形资产时按成本的 200% 税前摊销，较原成本额外增加 100%。 -/
theorem announcement7_intangible_amortization_200pct (costFen : Nat) :
    totalPreTaxDeductionFen .capitalized costFen = 2 * costFen ∧
    totalPreTaxDeductionFen .capitalized costFen = costFen + extraSuperDeductionFen .capitalized costFen := by
  constructor
  · rfl
  · simp [totalPreTaxDeductionFen, extraSuperDeductionFen]
    omega

/-- 5. 2023 年第 7 号公告第一条：同额研发支出，费用化总扣除与资本化总摊销基数相等。 -/
theorem announcement7_equal_base_same_total_deduction (amountFen : Nat) :
    totalPreTaxDeductionFen .expensed amountFen =
    totalPreTaxDeductionFen .capitalized amountFen := by
  simp [totalPreTaxDeductionFen]
  omega

/-- 6. 财税〔2015〕119 号第一条（一）6：其他相关费用计入额恒不超过可加计扣除研发费用总额的 10%。 -/
theorem notice119_other_expense_cap_never_exceeds_10pct (baseFiveFen otherActualFen : Nat) :
    10 * otherExpenseEligibleNinthFen baseFiveFen otherActualFen ≤
    totalEligibleRdNinthFen baseFiveFen otherActualFen := by
  unfold totalEligibleRdNinthFen otherExpenseEligibleNinthFen
  omega

/-- 7. 财税〔2015〕119 号第一条（一）6：其他相关费用未触及 10% 上限时全额计入。 -/
theorem notice119_other_expense_within_limit_full_inclusion
    (baseFiveFen otherActualFen : Nat)
    (h : 9 * otherActualFen ≤ baseFiveFen) :
    otherExpenseEligibleNinthFen baseFiveFen otherActualFen = 9 * otherActualFen := by
  unfold otherExpenseEligibleNinthFen
  omega

/-- 8. 财税〔2015〕119 号第一条（一）6：其他相关费用超过或达到上限时，允许计入额恰为可加计扣除总额的 10%。 -/
theorem notice119_other_expense_above_limit_exact_10pct
    (baseFiveFen otherActualFen : Nat)
    (h : baseFiveFen ≤ 9 * otherActualFen) :
    10 * otherExpenseEligibleNinthFen baseFiveFen otherActualFen =
    totalEligibleRdNinthFen baseFiveFen otherActualFen := by
  unfold totalEligibleRdNinthFen otherExpenseEligibleNinthFen
  omega

/-- 9. 财税〔2015〕119 号第二条 1：境内委托研发按 80% 计入委托方，受托方不得再加计扣除（恒为 0）。 -/
theorem notice119_domestic_entrustment_80pct_and_trustee_zero (actualFen : Nat) :
    domesticEntrustmentEligibleHundredthFen .principal actualFen = 80 * actualFen ∧
    domesticEntrustmentEligibleHundredthFen .trustee actualFen = 0 := by
  exact ⟨rfl, rfl⟩

/-- 10. 财税〔2015〕119 号第二条 1：正数支出下，委托方计入额严格小于 100% 且二者之和不产生重复加计。 -/
theorem notice119_domestic_entrustment_strictly_below_full (actualFen : Nat) (h : 0 < actualFen) :
    domesticEntrustmentEligibleHundredthFen .principal actualFen +
      domesticEntrustmentEligibleHundredthFen .trustee actualFen < 100 * actualFen := by
  simp [domesticEntrustmentEligibleHundredthFen]
  omega

/-- 11. 财税〔2018〕64 号第一条：委托境外机构研发可加计扣除额同时满足 80% 上限与境内合格研发费用 2/3 上限。 -/
theorem notice64_overseas_institution_within_both_caps
    (overseasActualFen domesticEligibleFen : Nat) :
    overseasEntrustmentEligibleThreeHundredthFen .institution overseasActualFen domesticEligibleFen ≤
      240 * overseasActualFen ∧
    3 * overseasEntrustmentEligibleThreeHundredthFen .institution overseasActualFen domesticEligibleFen ≤
      2 * (300 * domesticEligibleFen) := by
  simp only [overseasEntrustmentEligibleThreeHundredthFen]
  omega

/-- 12. 财税〔2018〕64 号第六条：委托境外个人进行研发活动，不得享受税前加计扣除（恒为 0）。 -/
theorem notice64_overseas_individual_always_zero
    (overseasActualFen domesticEligibleFen : Nat) :
    overseasEntrustmentEligibleThreeHundredthFen .individual overseasActualFen domesticEligibleFen = 0 := by
  rfl

/-- 13. 财税〔2018〕64 号第一条：境内符合条件研发费用为 0 时，委托境外研发可加计扣除额恒为 0。 -/
theorem notice64_overseas_zero_domestic_blocks_overseas
    (counterparty : OverseasCounterparty) (overseasActualFen : Nat) :
    overseasEntrustmentEligibleThreeHundredthFen counterparty overseasActualFen 0 = 0 := by
  cases counterparty <;> simp [overseasEntrustmentEligibleThreeHundredthFen]

/-- 14. 财税〔2018〕64 号第一条：委托境外机构可加计扣除额随境外实际支出与境内合格基数单调不减。 -/
theorem notice64_overseas_monotone_in_actual_and_domestic
    (o1 o2 d1 d2 : Nat) (ho : o1 ≤ o2) (hd : d1 ≤ d2) :
    overseasEntrustmentEligibleThreeHundredthFen .institution o1 d1 ≤
    overseasEntrustmentEligibleThreeHundredthFen .institution o2 d2 := by
  simp only [overseasEntrustmentEligibleThreeHundredthFen]
  omega

/-- 15. 财税〔2015〕119 号第三条 2、第四条、第五条 1：非查账征收、划分不清或落入负面清单行业均不得享受加计扣除。 -/
theorem notice119_ineligible_enterprise_zero
    (q : RdEnterpriseQualification) (treatment : RdAccountingTreatment) (amt : Nat)
    (h : q.isAuditAssessedResident = false ∨ q.isSeparatelyAccounted = false ∨ q.excludedIndustry.isSome) :
    evalExtraSuperDeductionFen q treatment (some amt) = some 0 := by
  unfold evalExtraSuperDeductionFen isEligibleEnterprise
  rcases h with h1 | h2 | h3
  · simp [h1]
  · simp [h2]
  · cases he : q.excludedIndustry with
    | none => simp [he] at h3
    | some _ => simp

/-- 16. 费用额缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem notice119_missing_expense_returns_none
    (q : RdEnterpriseQualification) (treatment : RdAccountingTreatment) :
    evalExtraSuperDeductionFen q treatment none = none := by
  rfl

/-- 17. 具体算例（2023 年第 7 号公告 + 财税〔2015〕119 号 10% 上限）：费用化 100%、资本化 200%、其他费用限额边界与超限。 -/
theorem rd_super_deduction_concrete_2023_and_other_cap :
    totalPreTaxDeductionFen .expensed 1000000 = 2000000 ∧
    totalPreTaxDeductionFen .capitalized 1000000 = 2000000 ∧
    otherExpenseEligibleNinthFen 900000 100000 = 900000 ∧
    totalEligibleRdNinthFen 900000 100000 = 9000000 ∧
    otherExpenseEligibleNinthFen 900000 150000 = 900000 ∧
    otherExpenseEligibleNinthFen 900000 50000 = 450000 := by
  decide

/-- 18. 具体算例（境内委托 80% + 境外机构 80% 与境内 2/3 双限 + 境外个人归零 + 负面清单排除）。 -/
theorem rd_entrustment_domestic_and_overseas_concrete :
    domesticEntrustmentEligibleHundredthFen .principal 1000000 = 80000000 ∧
    domesticEntrustmentEligibleHundredthFen .trustee 1000000 = 0 ∧
    overseasEntrustmentEligibleThreeHundredthFen .institution 1000000 900000 = 180000000 ∧
    overseasEntrustmentEligibleThreeHundredthFen .institution 500000 900000 = 120000000 ∧
    overseasEntrustmentEligibleThreeHundredthFen .individual 1000000 900000 = 0 ∧
    evalExtraSuperDeductionFen ⟨true, true, none⟩ .expensed (some 1000000) = some 1000000 ∧
    evalExtraSuperDeductionFen ⟨true, true, some .realEstate⟩ .expensed (some 1000000) = some 0 ∧
    evalExtraSuperDeductionFen ⟨true, false, none⟩ .expensed (some 1000000) = some 0 := by
  decide

/-- 演示输出摘要（供 `Main.lean` 调用）。 -/
def demoOutput : IO Unit := do
  IO.println "=== 研发费用税前加计扣除政策（2023 年第 7 号公告 / 财税〔2015〕119 号 / 财税〔2018〕64 号）==="
  IO.println s!"  费用化 100 万元税前总扣除（分）: {totalPreTaxDeductionFen .expensed 100000000}"
  IO.println s!"  资本化 100 万元税前总摊销（分）: {totalPreTaxDeductionFen .capitalized 100000000}"
  IO.println s!"  境内委托 100 万元委托方计入（1/100 分）: {domesticEntrustmentEligibleHundredthFen .principal 100000000}"
  IO.println s!"  境外机构 100 万元（境内合格 90 万元）可加计（1/300 分）: {overseasEntrustmentEligibleThreeHundredthFen .institution 100000000 90000000}"

end CnLaw.Semantics.RdSuperDeduction
