import Init

/-!
# CnLaw.Semantics.UrbanLandUseTaxBrackets — 《城镇土地使用税暂行条例》四档税额幅度、落后地区降幅上限与新征地起缴时点语义建模与核验

版本与外部官本声明：本模块依据《中华人民共和国城镇土地使用税暂行条例》（国务院令第 709 号，
2019 年 3 月 2 日起施行；经聚法现行有效版本核对，暂未收录于仓库 `corpus/`，原文取自第五批交接包
`batch5_fulltexts/urban_land_use_tax_regulation.txt`）第三条、第四条、第五条第三款与第九条，
对以实际占用土地面积为计税依据、四档每平方米年税额幅度、经济落后地区适用税额降低不得超过最低税额 30%
以及新征收耕地满 1 年与非耕地次月起缴规则进行 Lean 4 正面核验。

计量口径：每平方米年税额与应纳税额统一换算为整数分（fen，1 元 = 100 分），四档年税额幅度分别对应
大城市 150–3,000 分、中等城市 120–2,400 分、小城市 90–1,800 分、县城／建制镇／工矿区 60–1,200 分；
土地面积以整数平方米表示；30% 降低上限全部以精确整数交叉相乘验证（`reductionFen * 100 ≤ minRateFen * 30`，
等价于降低后适用税额 `rateFen * 100 ≥ minRateFen * 70`）；新征地起缴时点以自然数月序号表示，
实际占用面积、批准征收月份与核验月份均以 `Option Nat` 承载（`none` 不作推定）。

1. **实际占用土地面积计税依据与四档年税额幅度**（第 3 条、第 4 条）：“土地使用税以纳税人实际占用的土地面积为计税依据，
   依照规定税额计算征收。”“土地使用税每平方米年税额如下：
   （一）大城市1.5元至30元；
   （二）中等城市1.2元至24元；
   （三）小城市0.9元至18元；
   （四）县城、建制镇、工矿区0.6元至12元。”
   经证明：四档城建类别列举为 4 项（`art4_four_brackets_exact_fen`）；每一档最高年税额恒等于该档最低年税额的 20 倍
   （`art4_max_is_twenty_times_min`）；四档上下限按地区层级严格递增（`art4_bracket_strict_monotonicity`）；
   面积缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定（`art3_missing_area_returns_none`）；任意法定幅度内适用税额所算年税额均落于
   `area * minRate` 与 `area * maxRate` 闭区间内（`art3_art4_annual_tax_bounded`）。

2. **经济落后地区降幅不得超过最低税额 30%**（第 5 条第 3 款）：“经省、自治区、直辖市人民政府批准，
   经济落后地区土地使用税的适用税额标准可以适当降低，但降低额不得超过本条例第四条规定最低税额的30%。”
   经证明：未获省级人民政府批准时适用税额不得低于第四条最低税额（`art5_unapproved_cannot_go_below_min`）；
   经批准的经济落后地区最低允许适用税额恰好为最低税额的 70%（大城市 105 分、中等城市 84 分、小城市 63 分、
   县城建制镇工矿区 42 分），且精确交叉相乘不等式 `reduction * 100 ≤ minRate * 30` 与
   `rate * 100 ≥ minRate * 70` 完全等价（`art5_underdeveloped_floor_exact_fen`、`art5_reduction_bound_iff_floor`）。

3. **新征收土地起缴时点**（第 9 条）：“新征收的土地，依照下列规定缴纳土地使用税：
   （一）征收的耕地，自批准征收之日起满1年时开始缴纳土地使用税；
   （二）征收的非耕地，自批准征收次月起缴纳土地使用税。”
   经证明：批准征收月份或核验月份缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定（`art9_missing_month_returns_none`）；
   征收耕地满 12 个月前（含第 11 个月）尚未起缴、满 12 个月当月起开始缴纳（`art9_arable_land_start_month`）；
   征收非耕地批准当月尚未起缴、批准次月起开始缴纳（`art9_non_arable_land_start_month`）；
   同一批准月份下耕地起缴月份恒晚于非耕地 11 个月（`art9_arable_vs_non_arable_gap`）。

4. **具体算例**（第 3、4、5、9 条）：以 1,000 平方米大城市用地为例，法定普通幅度为 150–3,000 分/平方米
   （年税额 1,500 元至 30,000 元）；经省政府批准的经济落后地区可降至 105 分/平方米（降幅恰好 45 分＝30%，合规），
   降至 104 分/平方米即超限违法；第 10 月批准征收时，非耕地第 11 月起缴，耕地第 21 月仍免缴、第 22 月（满 1 年）起缴
   （`art4_art5_underdeveloped_concrete`、`art9_new_expropriation_concrete`）。

建模边界：本模块不建模地方具体土地等级划分，亦不建模第 5 条第 3 款后段经济发达地区报财政部批准提高税额的具体核准、
第 6 条法定免税用地、第 7 条困难减免及第 8 条省级分期缴纳期限。与仓库既有 `LandAppreciationTail.lean`（土地增值税）
条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.UrbanLandUseTaxBrackets

/-! ## 一、四档地区层级与每平方米年税额幅度（第 3 条、第 4 条） -/

/-- 第 4 条：城镇土地使用税四档地区类别。 -/
inductive CityBracket where
  /-- 第 4 条第 1 项：大城市（1.5 元至 30 元 = 150 分至 3,000 分）。 -/
  | largeCity
  /-- 第 4 条第 2 项：中等城市（1.2 元至 24 元 = 120 分至 2,400 分）。 -/
  | mediumCity
  /-- 第 4 条第 3 项：小城市（0.9 元至 18 元 = 90 分至 1,800 分）。 -/
  | smallCity
  /-- 第 4 条第 4 项：县城、建制镇、工矿区（0.6 元至 12 元 = 60 分至 1,200 分）。 -/
  | countyTownMining
  deriving Repr, DecidableEq

/-- 第 4 条：四档地区类别完整列举。 -/
def allCityBrackets : List CityBracket :=
  [.largeCity, .mediumCity, .smallCity, .countyTownMining]

/-- 第 4 条：各档每平方米法定最低年税额（分）。 -/
def minAnnualRateFen : CityBracket → Nat
  | .largeCity        => 150
  | .mediumCity       => 120
  | .smallCity        => 90
  | .countyTownMining => 60

/-- 第 4 条：各档每平方米法定最高年税额（分）。 -/
def maxAnnualRateFen : CityBracket → Nat
  | .largeCity        => 3000
  | .mediumCity       => 2400
  | .smallCity        => 1800
  | .countyTownMining => 1200

/-- 第 4 条：判定每平方米年税额（分）是否位于普通法定上下限幅度内。 -/
def isWithinStandardBracket (b : CityBracket) (rateFen : Nat) : Bool :=
  minAnnualRateFen b ≤ rateFen && rateFen ≤ maxAnnualRateFen b

/-! ## 二、经济落后地区 30% 降低上限与年税额计算（第 3 条、第 5 条第 3 款） -/

/-- 第 5 条第 3 款：经省级政府批准的经济落后地区每平方米最低允许年税额（最低税额的 70%，单位：分）。 -/
def underdevelopedFloorRateFen (b : CityBracket) : Nat :=
  (minAnnualRateFen b * 70) / 100

/-- 第 5 条第 3 款：精确整数交叉相乘校验降低额是否不超过最低税额的 30%。 -/
def reductionWithin30Pct (b : CityBracket) (rateFen : Nat) : Bool :=
  let minR := minAnnualRateFen b
  if minR ≤ rateFen then
    true
  else
    (minR - rateFen) * 100 ≤ minR * 30

/-- 第 4–5 条：判定适用税额标准是否合法（普通地区须在第四条幅度内；
经省级政府批准的经济落后地区下限可降至最低税额的 70%，上限仍不超过第四条最高税额）。 -/
def isValidApplicableRate (b : CityBracket) (rateFen : Nat)
    (isUnderdevelopedApproved : Bool) : Bool :=
  if isUnderdevelopedApproved then
    reductionWithin30Pct b rateFen && rateFen ≤ maxAnnualRateFen b
  else
    isWithinStandardBracket b rateFen

/-- 第 3 条：按实际占用土地面积（平方米）与合法适用每平方米年税额（分）计算年应纳税额（分）；
面积缺失或适用税额不合法时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalAnnualLandUseTaxFen (b : CityBracket) (areaSqm : Option Nat)
    (rateFen : Nat) (isUnderdevelopedApproved : Bool) : Option Nat :=
  match areaSqm with
  | none => none
  | some area =>
    if isValidApplicableRate b rateFen isUnderdevelopedApproved then
      some (area * rateFen)
    else
      none

/-! ## 三、新征收土地起缴时点（第 9 条） -/

/-- 第 9 条：新征收土地类型（耕地或非耕地）。 -/
inductive ExpropriatedLandKind where
  /-- 第 9 条第 1 项：征收的耕地，自批准征收之日起满 1 年（12 个月）时开始缴纳。 -/
  | arableLand
  /-- 第 9 条第 2 项：征收的非耕地，自批准征收次月（+1 个月）起缴纳。 -/
  | nonArableLand
  deriving Repr, DecidableEq

/-- 第 9 条：新征收土地自批准征收月份起算的起缴月延迟（耕地 12 个月、非耕地 1 个月）。 -/
def startDelayMonths : ExpropriatedLandKind → Nat
  | .arableLand    => 12
  | .nonArableLand => 1

/-- 第 9 条：新征地缴纳状态。 -/
inductive TaxCommencementStatus where
  /-- 尚未到达法定起缴月份，暂不缴纳。 -/
  | notYetTaxable
  /-- 已到达或超过法定起缴月份，应当缴纳城镇土地使用税。 -/
  | taxableCommenced
  deriving Repr, DecidableEq

/-- 第 9 条：新征收土地起缴时点核验输入（月序号以 `Option Nat` 承载）。 -/
structure NewLandTaxStartInput where
  landKind : ExpropriatedLandKind
  approvalMonth : Option Nat
  queryMonth : Option Nat
  deriving Repr, DecidableEq

/-- 第 9 条：判定在 `queryMonth` 当月是否已开始缴纳土地使用税；月份缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalNewLandCommencement (inp : NewLandTaxStartInput) : Option TaxCommencementStatus :=
  match inp.approvalMonth, inp.queryMonth with
  | some appM, some qM =>
    if appM + startDelayMonths inp.landKind ≤ qM then
      some .taxableCommenced
    else
      some .notYetTaxable
  | _, _ => none

/-! ## 四、全称定理、核验定理与具体算例（第 3、4、5、9 条） -/

/-- 第 4 条：四档地区类别总数为 4，换算为分后的上下限逐项精确匹配官本。 -/
theorem art4_four_brackets_exact_fen :
    allCityBrackets.length = 4 ∧
    minAnnualRateFen .largeCity = 150 ∧ maxAnnualRateFen .largeCity = 3000 ∧
    minAnnualRateFen .mediumCity = 120 ∧ maxAnnualRateFen .mediumCity = 2400 ∧
    minAnnualRateFen .smallCity = 90 ∧ maxAnnualRateFen .smallCity = 1800 ∧
    minAnnualRateFen .countyTownMining = 60 ∧ maxAnnualRateFen .countyTownMining = 1200 := by
  decide

/-- 第 4 条比例核验：全部四档最高年税额恒等于各自最低年税额的 20 倍。 -/
theorem art4_max_is_twenty_times_min (b : CityBracket) :
    maxAnnualRateFen b = 20 * minAnnualRateFen b := by
  cases b <;> decide

/-- 第 4 条单调性：四档最低年税额与最高年税额均随地区层级严格递增。 -/
theorem art4_bracket_strict_monotonicity :
    minAnnualRateFen .countyTownMining < minAnnualRateFen .smallCity ∧
    minAnnualRateFen .smallCity < minAnnualRateFen .mediumCity ∧
    minAnnualRateFen .mediumCity < minAnnualRateFen .largeCity ∧
    maxAnnualRateFen .countyTownMining < maxAnnualRateFen .smallCity ∧
    maxAnnualRateFen .smallCity < maxAnnualRateFen .mediumCity ∧
    maxAnnualRateFen .mediumCity < maxAnnualRateFen .largeCity := by
  decide

/-- 第 3 条：实际占用土地面积缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art3_missing_area_returns_none (b : CityBracket) (rateFen : Nat) (approved : Bool) :
    evalAnnualLandUseTaxFen b none rateFen approved = none := by
  rfl

/-- 第 3–4 条年税额界限：普通法定幅度内任意适用税额对应的年税额恒落于最低年税额与最高年税额之间。 -/
theorem art3_art4_annual_tax_bounded (b : CityBracket) (area rateFen : Nat)
    (h : isWithinStandardBracket b rateFen = true) :
    evalAnnualLandUseTaxFen b (some area) rateFen false = some (area * rateFen) ∧
    area * minAnnualRateFen b ≤ area * rateFen ∧
    area * rateFen ≤ area * maxAnnualRateFen b := by
  simp [isWithinStandardBracket] at h
  refine ⟨?_, ?_, ?_⟩
  · simp [evalAnnualLandUseTaxFen, isValidApplicableRate, isWithinStandardBracket, h.1, h.2]
  · exact Nat.mul_le_mul_left area h.1
  · exact Nat.mul_le_mul_left area h.2

/-- 第 5 条第 3 款：四档经济落后地区经批准可降低后的最低允许税额依次为 105、84、63、42 分，
且均精确满足 `floor * 100 = minRate * 70`。 -/
theorem art5_underdeveloped_floor_exact_fen :
    underdevelopedFloorRateFen .largeCity = 105 ∧
    underdevelopedFloorRateFen .mediumCity = 84 ∧
    underdevelopedFloorRateFen .smallCity = 63 ∧
    underdevelopedFloorRateFen .countyTownMining = 42 ∧
    (∀ b : CityBracket, underdevelopedFloorRateFen b * 100 = minAnnualRateFen b * 70) := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro b
  cases b <;> decide

/-- 第 5 条第 3 款精确交叉相乘等价性：降低额不超过最低税额 30% 当且仅当适用税额不低于该档 70% 下限。 -/
theorem art5_reduction_bound_iff_floor (b : CityBracket) (rateFen : Nat) :
    reductionWithin30Pct b rateFen = true ↔ underdevelopedFloorRateFen b ≤ rateFen := by
  by_cases h : minAnnualRateFen b ≤ rateFen
  · simp [reductionWithin30Pct, h]
    cases b <;> simp [underdevelopedFloorRateFen, minAnnualRateFen] at h ⊢ <;> omega
  · simp [reductionWithin30Pct, h]
    cases b <;> simp [underdevelopedFloorRateFen, minAnnualRateFen] at h ⊢ <;> omega

/-- 第 5 条第 3 款：未获省级政府批准降低时，低于第四条最低税额的税率不合法，不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art5_unapproved_cannot_go_below_min (b : CityBracket) (area rateFen : Nat)
    (h : rateFen < minAnnualRateFen b) :
    evalAnnualLandUseTaxFen b (some area) rateFen false = none := by
  have hnot : ¬ minAnnualRateFen b ≤ rateFen := by omega
  simp [evalAnnualLandUseTaxFen, isValidApplicableRate, isWithinStandardBracket, hnot]

/-- 第 5 条第 3 款：经省级政府批准的经济落后地区，若降至低于最低税额 70% 下限仍不合法，不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art5_exceeding_30pct_reduction_rejected (b : CityBracket) (area rateFen : Nat)
    (h : rateFen < underdevelopedFloorRateFen b) :
    evalAnnualLandUseTaxFen b (some area) rateFen true = none := by
  have hfalse : reductionWithin30Pct b rateFen = false := by
    cases hred : reductionWithin30Pct b rateFen with
    | false => rfl
    | true =>
      have hge := (art5_reduction_bound_iff_floor b rateFen).mp hred
      omega
  simp [evalAnnualLandUseTaxFen, isValidApplicableRate, hfalse]

/-- 第 9 条：批准征收月份或核验月份缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art9_missing_month_returns_none (k : ExpropriatedLandKind) (x : Option Nat) :
    evalNewLandCommencement { landKind := k, approvalMonth := none, queryMonth := x } = none ∧
    evalNewLandCommencement { landKind := k, approvalMonth := x, queryMonth := none } = none := by
  cases x <;> constructor <;> rfl

/-- 第 9 条第 1 项：新征收耕地自批准征收之日起满 1 年（12 个月）前暂不缴纳，满 12 个月起开始缴纳。 -/
theorem art9_arable_land_start_month (appM qM : Nat) :
    (qM < appM + 12 →
      evalNewLandCommencement
        { landKind := .arableLand, approvalMonth := some appM, queryMonth := some qM } =
        some .notYetTaxable) ∧
    (appM + 12 ≤ qM →
      evalNewLandCommencement
        { landKind := .arableLand, approvalMonth := some appM, queryMonth := some qM } =
        some .taxableCommenced) := by
  constructor
  · intro h
    have hnot : ¬ appM + 12 ≤ qM := by omega
    simp [evalNewLandCommencement, startDelayMonths, hnot]
  · intro h
    simp [evalNewLandCommencement, startDelayMonths, h]

/-- 第 9 条第 2 项：新征收非耕地批准当月暂不缴纳，自批准征收次月起开始缴纳。 -/
theorem art9_non_arable_land_start_month (appM qM : Nat) :
    (qM ≤ appM →
      evalNewLandCommencement
        { landKind := .nonArableLand, approvalMonth := some appM, queryMonth := some qM } =
        some .notYetTaxable) ∧
    (appM + 1 ≤ qM →
      evalNewLandCommencement
        { landKind := .nonArableLand, approvalMonth := some appM, queryMonth := some qM } =
        some .taxableCommenced) := by
  constructor
  · intro h
    have hnot : ¬ appM + 1 ≤ qM := by omega
    simp [evalNewLandCommencement, startDelayMonths, hnot]
  · intro h
    simp [evalNewLandCommencement, startDelayMonths, h]

/-- 第 9 条：新征收耕地的法定起缴延迟（12 个月）恒比非耕地（1 个月）晚 11 个月。 -/
theorem art9_arable_vs_non_arable_gap :
    startDelayMonths .arableLand = startDelayMonths .nonArableLand + 11 := by
  decide

/-- 第 3、4、5 条具体算例：1,000 平方米大城市用地按 150 分（1.5 元）计年税 1,500 元、按 3,000 分（30 元）计 30,000 元；
经省政府批准的经济落后地区降至 105 分（降幅恰 30%）合规且年税 1,050 元，降至 104 分超限不作推定，留待有权机关核定或者当事人另行主张后认定；
未经批准按 105 分亦不作推定，留待有权机关核定或者当事人另行主张后认定；县城工矿区经批准降至 42 分合规、41 分超限。 -/
theorem art4_art5_underdeveloped_concrete :
    evalAnnualLandUseTaxFen .largeCity (some 1000) 150 false = some 150000 ∧
    evalAnnualLandUseTaxFen .largeCity (some 1000) 3000 false = some 3000000 ∧
    evalAnnualLandUseTaxFen .largeCity (some 1000) 105 false = none ∧
    evalAnnualLandUseTaxFen .largeCity (some 1000) 105 true = some 105000 ∧
    evalAnnualLandUseTaxFen .largeCity (some 1000) 104 true = none ∧
    evalAnnualLandUseTaxFen .countyTownMining (some 1000) 42 true = some 42000 ∧
    evalAnnualLandUseTaxFen .countyTownMining (some 1000) 41 true = none ∧
    evalAnnualLandUseTaxFen .largeCity none 150 false = none := by
  decide

/-- 第 9 条具体算例：第 10 月批准征收时，非耕地第 10 月暂不缴纳、第 11 月（次月）起缴；
耕地第 21 月（未满 1 年）暂不缴纳、第 22 月（满 1 年）起缴；缺失月份不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art9_new_expropriation_concrete :
    evalNewLandCommencement { landKind := .nonArableLand, approvalMonth := some 10, queryMonth := some 10 } =
      some .notYetTaxable ∧
    evalNewLandCommencement { landKind := .nonArableLand, approvalMonth := some 10, queryMonth := some 11 } =
      some .taxableCommenced ∧
    evalNewLandCommencement { landKind := .arableLand, approvalMonth := some 10, queryMonth := some 21 } =
      some .notYetTaxable ∧
    evalNewLandCommencement { landKind := .arableLand, approvalMonth := some 10, queryMonth := some 22 } =
      some .taxableCommenced ∧
    evalNewLandCommencement { landKind := .arableLand, approvalMonth := none, queryMonth := some 22 } =
      none := by
  decide

/-- Main.lean 演示输出入口：展示《城镇土地使用税暂行条例》第 3、4、5、9 条税额幅度与起缴时点算例。 -/
def demoOutput : IO Unit := do
  let stdMin := evalAnnualLandUseTaxFen .largeCity (some 1000) 150 false
  let reducedOk := evalAnnualLandUseTaxFen .largeCity (some 1000) 105 true
  let reducedFail := evalAnnualLandUseTaxFen .largeCity (some 1000) 104 true
  let arable22 := evalNewLandCommencement
    { landKind := .arableLand, approvalMonth := some 10, queryMonth := some 22 }
  IO.println ""
  IO.println "《城镇土地使用税暂行条例》第3、4、5、9条四档税额幅度与起缴时点"
  IO.println s!"    - 大城市1000㎡: 普通最低150分={repr stdMin}分, 落后地区批准105分={repr reducedOk}分, 104分超限={repr reducedFail}"
  IO.println s!"    - 第10月批准新征耕地, 第22月(满1年): {repr arable22}"

end CnLaw.Semantics.UrbanLandUseTaxBrackets
