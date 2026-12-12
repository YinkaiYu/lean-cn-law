import Init.Omega

/-!
# CnLaw.Semantics.LandAppreciationSuperRate — 《土地增值税暂行条例》四级超率累进税率与普通标准住宅免征语义建模、等价性证明与单调性核验

## 版本、外部官本与口径说明

- **外部官本声明**：本模块依据《中华人民共和国土地增值税暂行条例（2011 修订）》（1993 年 12 月 13 日国务院令第 138 号发布，2011 年 1 月 8 日《国务院关于废止和修改部分行政法规的决定》国务院令第 588 号修订，2011-01-08 施行）。经聚法现行有效版本核对，全文暂未收录于仓库 `corpus/`，本模块注释内全部中文引号引文均逐字抄录自随批核对的官本全文 `land_appreciation_tax_regulation.txt`。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）。为避免 50% 分段出现奇数分除 2 舍入误差，四级超率累进的逐级分段累加定义采用 `1/200` 分（二百分之一分）精确整数口径，速算扣除公式同时给出 `1/100` 分（百分之一分）与 `1/200` 分口径，并证明逐级分段累加税额恒等于 `2 × 速算扣除税额（1/100 分）`，全程零除法、零舍入。未知收入或未知扣除项目金额以 `Option Nat` 承载，缺失或扣除项目金额为 0 时，以 `none` 表示，不作推定。

## 核心规范与机器核验结论

1. **增值额定义与收入划分**（第 4 条）：纳税人转让房地产所取得的收入减除本条例第六条规定扣除项目金额后的余额为增值额。经证明：收入不大于扣除项目金额时增值额为 0；收入不小于扣除项目金额时，扣除项目金额与增值额之和恒等于转让收入。
2. **四级超率累进分段累加与速算扣除严格等价性**（第 7 条）：增值额未超过扣除项目金额 50% 的部分税率 30%，超过 50% 至 100% 的部分税率 40%，超过 100% 至 200% 的部分税率 50%，超过 200% 的部分税率 60%。经证明：四级分段长度之和恒等于 2 倍增值额；逐级分段累加税额与四级速算扣除公式（30%、40%-5%、50%-15%、60%-35%）对所有自然数增值额与扣除项目金额严格相等；应纳税额恒不超过增值额的 60%。
3. **未免税情形下税后净增值单调不减**（第 7 条）：经证明：在固定扣除项目金额（大于 0）且不触发第 8 条免征的情形下，随着增值额增加，应纳税额单调不减，税后净增值亦单调不减（不会出现增值额增加反致税后净增值下降的现象）。
4. **普通标准住宅 20% 免征与全额计税对比**（第 8 条）：纳税人建造普通标准住宅出售、增值额未超过扣除项目金额 20% 的免征土地增值税；因国家建设需要依法征收、收回的房地产免征土地增值税。经证明：普通标准住宅一旦增值额超过扣除项目金额 20%，即丧失免征资格而须就全部增值额按 30% 计税，导致税后净增值在越过 20% 处发生显著反向下降。具体算例：以扣除项目金额 1,000,000 元的普通标准住宅为例，增值 200,000 元（恰好 20%）免征，税后净增值 200,000 元；增值 200,001 元（超过 20% 仅 1 元）须全额按 30% 缴税 60,000.30 元，税后净增值 140,000.70 元，多增值 1 元致税后净增值减少 59,999.30 元。

## 建模边界

建模边界：本模块与仓库既有 `CnLaw/Semantics/Economic/Taxation/LandAppreciationTail.lean`（清算后普通标准住宅尾盘按季土地增值税，依据国家税务总局 2026 年第 3 号公告）正交、条文分工互补；本模块仅建模《土地增值税暂行条例》第 4 条、第 7 条、第 8 条核心计税与免征规则，不建模第 6 条各扣除项目的具体成本归集、第 9 条房地产评估价格核定及第 10 条 7 日申报期限。
-/

namespace CnLaw.Semantics.LandAppreciationSuperRate

/-! ## 一、增值额计算（第 4 条） -/

/-- 增值额（分，第 4 条）：
“纳税人转让房地产所取得的收入减除本条例第六条规定扣除项目金额后的余额，为增值额。”
当收入未超过扣除项目金额时，自然数减法截断为 0。 -/
def appreciationFen (revenueFen deductionFen : Nat) : Nat :=
  revenueFen - deductionFen

/-- 定理 1（第 4 条）：转让收入不大于扣除项目金额时，增值额恒为 0。 -/
theorem art4_appreciation_zero_when_no_gain (rev ded : Nat) (h : rev ≤ ded) :
    appreciationFen rev ded = 0 := by
  unfold appreciationFen
  omega

/-- 定理 2（第 4 条）：转让收入不小于扣除项目金额时，扣除项目金额与增值额之和恒等于转让收入。 -/
theorem art4_revenue_partition_conserved (rev ded : Nat) (h : ded ≤ rev) :
    ded + appreciationFen rev ded = rev := by
  unfold appreciationFen
  omega

/-! ## 二、四级超率累进税率：逐级分段累加与速算扣除（第 7 条） -/

/-- 第 1 级分段（`2 × 增值额` 口径，对应未超过扣除项目金额 50% 的部分，第 7 条）：
“土地增值税实行四级超率累进税率：”
“增值额未超过扣除项目金额50%的部分，税率为30%。” -/
def bracket1DoubleFen (gain ded : Nat) : Nat :=
  Nat.min (2 * gain) ded

/-- 第 2 级分段（`2 × 增值额` 口径，对应超过 50%、未超过 100% 的部分，第 7 条）：
“增值额超过扣除项目金额50%、未超过扣除项目金额100%的部分，税率为40%。” -/
def bracket2DoubleFen (gain ded : Nat) : Nat :=
  Nat.min (2 * gain - bracket1DoubleFen gain ded) ded

/-- 第 3 级分段（`2 × 增值额` 口径，对应超过 100%、未超过 200% 的部分，第 7 条）：
“增值额超过扣除项目金额100%、未超过扣除项目金额200%的部分，税率为50%。” -/
def bracket3DoubleFen (gain ded : Nat) : Nat :=
  Nat.min (2 * gain - bracket1DoubleFen gain ded - bracket2DoubleFen gain ded) (2 * ded)

/-- 第 4 级分段（`2 × 增值额` 口径，对应超过 200% 的部分，第 7 条）：
“增值额超过扣除项目金额200%的部分，税率为60%。” -/
def bracket4DoubleFen (gain ded : Nat) : Nat :=
  2 * gain - bracket1DoubleFen gain ded - bracket2DoubleFen gain ded - bracket3DoubleFen gain ded

/-- 四级超率累进逐级分段累加税额（以 `1/200` 分计，零除法、零舍入，第 7 条）。 -/
def segmentedTaxTwoHundredthFen (gain ded : Nat) : Nat :=
  30 * bracket1DoubleFen gain ded +
  40 * bracket2DoubleFen gain ded +
  50 * bracket3DoubleFen gain ded +
  60 * bracket4DoubleFen gain ded

/-- 四级超率累进速算扣除税额（以 `1/100` 分计，零除法、零舍入，第 7 条）：
- 增值率 ≤ 50%：`30% × 增值额`
- 50% < 增值率 ≤ 100%：`40% × 增值额 - 5% × 扣除额`
- 100% < 增值率 ≤ 200%：`50% × 增值额 - 15% × 扣除额`
- 增值率 > 200%：`60% × 增值额 - 35% × 扣除额` -/
def quickDeductionTaxHundredthFen (gain ded : Nat) : Nat :=
  if 2 * gain ≤ ded then
    30 * gain
  else if gain ≤ ded then
    40 * gain - 5 * ded
  else if gain ≤ 2 * ded then
    50 * gain - 15 * ded
  else
    60 * gain - 35 * ded

/-- 速算扣除税额换算至 `1/200` 分口径，用于与逐级分段累加直接比对。 -/
def quickDeductionTaxTwoHundredthFen (gain ded : Nat) : Nat :=
  2 * quickDeductionTaxHundredthFen gain ded

/-- 税后净增值（以 `1/100` 分计，未免税应税情形）：`100 × 增值额 - 应纳税额（1/100 分）`。 -/
def netAppreciationHundredthFen (gain ded : Nat) : Nat :=
  100 * gain - quickDeductionTaxHundredthFen gain ded

/-- 定理 3（第 7 条）：四级超率累进各分段长度之和恒等于 `2 × 增值额`。 -/
theorem art7_four_brackets_partition_conserved (gain ded : Nat) :
    bracket1DoubleFen gain ded + bracket2DoubleFen gain ded +
      bracket3DoubleFen gain ded + bracket4DoubleFen gain ded = 2 * gain := by
  unfold bracket4DoubleFen bracket3DoubleFen bracket2DoubleFen bracket1DoubleFen
  simp only [Nat.min_def]
  repeat' (split <;> try omega)

/-- 定理 4（第 7 条）：逐级分段累加税额与四级速算扣除公式在 `1/200` 分口径下对所有自然数严格相等。 -/
theorem art7_segmented_eq_quick_deduction (gain ded : Nat) :
    segmentedTaxTwoHundredthFen gain ded = quickDeductionTaxTwoHundredthFen gain ded := by
  unfold segmentedTaxTwoHundredthFen quickDeductionTaxTwoHundredthFen quickDeductionTaxHundredthFen
  unfold bracket4DoubleFen bracket3DoubleFen bracket2DoubleFen bracket1DoubleFen
  simp only [Nat.min_def]
  repeat' (split <;> try omega)

/-- 定理 5（第 7 条）：逐级分段累加税额（`1/200` 分）恒为偶数且精确等于 `1/100` 分速算扣除税额的 2 倍。 -/
theorem art7_segmented_always_even (gain ded : Nat) :
    segmentedTaxTwoHundredthFen gain ded % 2 = 0 ∧
      segmentedTaxTwoHundredthFen gain ded / 2 = quickDeductionTaxHundredthFen gain ded := by
  rw [art7_segmented_eq_quick_deduction]
  unfold quickDeductionTaxTwoHundredthFen
  omega

/-- 定理 6（第 7 条）：四级超率累进应纳税额恒不超过增值额的 60%。 -/
theorem art7_tax_le_sixty_percent_gain (gain ded : Nat) :
    quickDeductionTaxHundredthFen gain ded ≤ 60 * gain := by
  unfold quickDeductionTaxHundredthFen
  repeat' (split <;> try omega)

/-- 定理 7（第 7 条）：固定扣除项目金额下，未免税应纳税额随增值额单调不减。 -/
theorem art7_tax_monotone_in_gain (g1 g2 ded : Nat) (h : g1 ≤ g2) :
    quickDeductionTaxHundredthFen g1 ded ≤ quickDeductionTaxHundredthFen g2 ded := by
  unfold quickDeductionTaxHundredthFen
  repeat' (split <;> try omega)

/-- 定理 8（第 7 条）：固定扣除项目金额下，未免税情形的税后净增值随增值额单调不减。 -/
theorem art7_net_appreciation_monotone_when_taxable (g1 g2 ded : Nat) (h : g1 ≤ g2) :
    netAppreciationHundredthFen g1 ded ≤ netAppreciationHundredthFen g2 ded := by
  unfold netAppreciationHundredthFen quickDeductionTaxHundredthFen
  repeat' (split <;> try omega)

/-! ## 三、法定免征与完整应纳税额评估（第 4 条、第 7 条、第 8 条） -/

/-- 房地产转让性质（第 8 条）：
“有下列情形之一的，免征土地增值税：”
“（一）纳税人建造普通标准住宅出售，增值额未超过扣除项目金额20%的；”
“（二）因国家建设需要依法征收、收回的房地产。” -/
inductive TransferCategory where
  | ordinaryStandardResidence
  | stateConstructionExpropriation
  | otherRealEstate
  deriving DecidableEq, Repr

/-- 土地增值税核算输入（第 4 条、第 7 条、第 8 条）。
收入与扣除项目金额以 `Option Nat` 承载，缺失时不作推定。 -/
structure LandAppreciationInput where
  revenueFen : Option Nat
  deductionFen : Option Nat
  category : TransferCategory
  deriving DecidableEq, Repr

/-- 土地增值税最终应纳税额（以 `1/100` 分计，零舍入）。
因国家建设需要依法征收、收回的直接免征；其他情形须收入与正数扣除项目金额齐备，缺失或扣除为 0 时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalLandAppreciationTaxHundredthFen (inp : LandAppreciationInput) : Option Nat :=
  match inp.category with
  | .stateConstructionExpropriation => some 0
  | .ordinaryStandardResidence =>
    match inp.revenueFen, inp.deductionFen with
    | some rev, some ded =>
      if ded = 0 then none
      else
        let gain := appreciationFen rev ded
        if 5 * gain ≤ ded then
          some 0
        else
          some (quickDeductionTaxHundredthFen gain ded)
    | _, _ => none
  | .otherRealEstate =>
    match inp.revenueFen, inp.deductionFen with
    | some rev, some ded =>
      if ded = 0 then none
      else
        let gain := appreciationFen rev ded
        some (quickDeductionTaxHundredthFen gain ded)
    | _, _ => none

/-- 完整规则下的税后净增值（以 `1/100` 分计）。 -/
def evalNetAppreciationHundredthFen (inp : LandAppreciationInput) : Option Nat :=
  match inp.revenueFen, inp.deductionFen, evalLandAppreciationTaxHundredthFen inp with
  | some rev, some ded, some tax => some (100 * appreciationFen rev ded - tax)
  | _, _, _ => none

/-- 定理 9（第 4 条、第 7 条）：非国家建设征收情形下，收入缺失、扣除缺失或扣除项目金额为 0 时均不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art7_missing_or_zero_deduction_returns_none (cat : TransferCategory)
    (hcat : cat ≠ .stateConstructionExpropriation) (rev ded : Option Nat)
    (h : rev = none ∨ ded = none ∨ ded = some 0) :
    evalLandAppreciationTaxHundredthFen
      { revenueFen := rev, deductionFen := ded, category := cat } = none := by
  cases cat with
  | stateConstructionExpropriation => exact absurd rfl hcat
  | ordinaryStandardResidence =>
    rcases h with rfl | rfl | rfl
    · rfl
    · cases rev <;> rfl
    · cases rev <;> simp [evalLandAppreciationTaxHundredthFen]
  | otherRealEstate =>
    rcases h with rfl | rfl | rfl
    · rfl
    · cases rev <;> rfl
    · cases rev <;> simp [evalLandAppreciationTaxHundredthFen]

/-- 定理 10（第 8 条第 1 项）：普通标准住宅出售且增值额未超过扣除项目金额 20%（`5 * gain ≤ ded`）时，免征土地增值税（应纳税额为零）。 -/
theorem art8_ordinary_residential_exempt_le_20pct (rev ded : Nat)
    (hded : ded > 0) (h20 : 5 * appreciationFen rev ded ≤ ded) :
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some rev, deductionFen := some ded, category := .ordinaryStandardResidence } =
      some 0 := by
  simp [evalLandAppreciationTaxHundredthFen, Nat.ne_of_gt hded, h20]

/-- 定理 11（第 8 条第 2 项）：因国家建设需要依法征收、收回的房地产，一律免征土地增值税（应纳税额为零）。 -/
theorem art8_state_expropriation_exempt (rev ded : Option Nat) :
    evalLandAppreciationTaxHundredthFen
      { revenueFen := rev, deductionFen := ded, category := .stateConstructionExpropriation } =
      some 0 := by
  rfl

/-- 定理 12（第 8 条第 1 项、第 7 条）：普通标准住宅增值额超过扣除项目金额 20% 且未超过 50% 时，丧失免征资格并就全部增值额按 30% 计税。 -/
theorem art8_ordinary_residential_above_20pct_full_tax (rev ded : Nat)
    (hded : ded > 0)
    (hgt20 : ded < 5 * appreciationFen rev ded)
    (hle50 : 2 * appreciationFen rev ded ≤ ded) :
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some rev, deductionFen := some ded, category := .ordinaryStandardResidence } =
      some (30 * appreciationFen rev ded) := by
  have hnot20 : ¬ (5 * appreciationFen rev ded ≤ ded) := by omega
  simp [evalLandAppreciationTaxHundredthFen, Nat.ne_of_gt hded, hnot20,
        quickDeductionTaxHundredthFen, hle50]

/-- 定理 13（第 8 条第 1 项普遍性反例）：存在普通标准住宅转让，收入更高（增值额更大）但税后净增值反而严格更低。 -/
theorem art8_ordinary_residential_nonmonotone_exists :
    ∃ (ded rev1 rev2 net1 net2 : Nat),
      rev1 < rev2 ∧
      evalNetAppreciationHundredthFen
        { revenueFen := some rev1, deductionFen := some ded, category := .ordinaryStandardResidence } = some net1 ∧
      evalNetAppreciationHundredthFen
        { revenueFen := some rev2, deductionFen := some ded, category := .ordinaryStandardResidence } = some net2 ∧
      net2 < net1 := by
  refine ⟨100000000, 120000000, 120000100, 2000000000, 1400007000, by omega, ?_, ?_, by omega⟩
  · decide
  · decide

/-! ## 四、具体算例核验（第 4 条、第 7 条、第 8 条） -/

/-- 定理 14（第 7 条具体算例）：
扣除项目金额 1,000,000 元（100,000,000 分）的非普通房地产在四级分段下的逐级累加与速算扣除完全一致：
- 增值 500,000 元（50%）：税额 150,000 元；
- 增值 800,000 元（80%）：税额 270,000 元；
- 增值 1,500,000 元（150%）：税额 600,000 元；
- 增值 2,500,000 元（250%）：税额 1,150,000 元；
- 扣除为 0 或收入缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art7_four_brackets_concrete :
    segmentedTaxTwoHundredthFen 50000000 100000000 = 3000000000 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 150000000, deductionFen := some 100000000, category := .otherRealEstate } = some 1500000000 ∧
    segmentedTaxTwoHundredthFen 80000000 100000000 = 5400000000 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 180000000, deductionFen := some 100000000, category := .otherRealEstate } = some 2700000000 ∧
    segmentedTaxTwoHundredthFen 150000000 100000000 = 12000000000 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 250000000, deductionFen := some 100000000, category := .otherRealEstate } = some 6000000000 ∧
    segmentedTaxTwoHundredthFen 250000000 100000000 = 23000000000 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 350000000, deductionFen := some 100000000, category := .otherRealEstate } = some 11500000000 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 150000000, deductionFen := some 0, category := .otherRealEstate } = none ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := none, deductionFen := some 100000000, category := .otherRealEstate } = none := by
  decide

/-- 定理 15（第 8 条第 1 项具体算例）：
扣除项目金额 1,000,000 元（100,000,000 分）的普通标准住宅：
- 售价 1,200,000 元（增值 200,000 元，恰好 20%）：免征（税额 0 元），税后净增值 200,000 元；
- 售价 1,200,001 元（增值 200,001 元，超过 20% 仅 1 元）：全额按 30% 缴税 60,000.30 元，税后净增值骤降至 140,000.70 元。 -/
theorem art8_twenty_percent_comparison_concrete :
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 120000000, deductionFen := some 100000000, category := .ordinaryStandardResidence } = some 0 ∧
    evalNetAppreciationHundredthFen
      { revenueFen := some 120000000, deductionFen := some 100000000, category := .ordinaryStandardResidence } = some 2000000000 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 120000100, deductionFen := some 100000000, category := .ordinaryStandardResidence } = some 600003000 ∧
    evalNetAppreciationHundredthFen
      { revenueFen := some 120000100, deductionFen := some 100000000, category := .ordinaryStandardResidence } = some 1400007000 := by
  decide

/-- 定理 16（第 8 条具体算例）：
因国家建设需要依法征收、收回的房地产一律免征（应纳税额为零）；
非普通标准住宅即使增值率恰好为 20%（扣除 1,000,000 元、增值 200,000 元）仍须全额按 30% 缴税 60,000 元。 -/
theorem art8_expropriation_and_non_ordinary_concrete :
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 350000000, deductionFen := some 100000000, category := .stateConstructionExpropriation } = some 0 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := none, deductionFen := none, category := .stateConstructionExpropriation } = some 0 ∧
    evalLandAppreciationTaxHundredthFen
      { revenueFen := some 120000000, deductionFen := some 100000000, category := .otherRealEstate } = some 600000000 := by
  decide

/-- 演示输出摘要，供 `Main.lean` 汇总打印。 -/
def demoOutput : String :=
  "LandAppreciationSuperRate: 4-tier super-rate equivalence, taxable net-gain monotonicity, and 20% ordinary-residence exemption verified (16 theorems)."

end CnLaw.Semantics.LandAppreciationSuperRate
