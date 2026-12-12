import Init

/-!
# CnLaw.Semantics.VehicleVesselTax — 《中华人民共和国车船税法》纳税义务、法定免税、代收代缴与按月折算语义建模及核验

## 版本、外部官本声明与计量口径

- **外部官本声明**：本模块依据《中华人民共和国车船税法（2019）》（中华人民共和国主席令第 29 号，2019 年 4 月 23 日公布并施行），经聚法现行有效版本核对（官本全文来源 `batch5_fulltexts/vehicle_vessel_tax_law.txt`）；该法暂未收录于仓库 `corpus/`，待后续统一并入语料库后再回链至 `corpus/` 路径。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）；月份以自然数 `1..12` 表示；按月折算采用精确十二分之几整数分子（`annualTaxFen * monthsRemaining`，分母恒为 12）与整分商余分解双轨核验，避免中间浮点舍入。缺失月份以 `Option Nat` 承载，`none` 不作推定。

## 核验要点

1. **纳税人范围与分档幅度税额参数化验证**（第一条、第二条）：在中华人民共和国境内属于《车船税税目税额表》规定的车辆、船舶的所有人或者管理人为车船税纳税人。车辆具体适用税额由省、自治区、直辖市人民政府在附表税额幅度和国务院规定内确定，船舶具体适用税额由国务院在附表税额幅度内确定。经证明税额设定主体按车船类别精确分流，且具体适用年税额须落入法定幅度区间 `[minAnnualTaxFen, maxAnnualTaxFen]`。
2. **五类法定免税车船**（第三条）：逐项列举捕捞养殖渔船、军队武警专用车船、警用车船、悬挂应急救援专用号牌的国家综合性消防救援车辆和专用船舶、依法免税的外国驻华使领馆及国际组织驻华代表机构车船五类情形。经证明五类情形编号 1 至 5 一一对应、总数恒为 5，且符合任一法定免税情形时应纳税额恒为 0 分。
3. **交强险保险机构代收代缴**（第六条）：从事机动车第三者责任强制保险业务的保险机构为机动车车船税的扣缴义务人，收取保险费时依法代收车船税并出具代收税款凭证。经证明应税机动车投保交强险时保险机构须履行代收并出具凭证义务，船舶或法定免税机动车不触发代收税款义务。
4. **取得当月起算与按月折算精确算术对应**（第八条）：车船税纳税义务发生时间为取得车船所有权或者管理权的当月，当年应纳税月份为取得当月至十二月（共 `13 - m` 个月）。经证明已过月份 `m - 1` 与剩余应税月份 `13 - m` 之和恒等于 12，对应精确十二分之几税额分子之和恒等于 `annualTaxFen * 12`（年额总数对应）；1 月取得全额计征、12 月取得计征十二分之一，取得月份越早应纳税额越高；月份缺失（`none`）或超出 `1..12` 时不作推定，留待有权机关核定或者当事人另行主张后认定。
5. **具体算例**：以年税额 480.00 元（48,000 分，落入省级幅度 36,000 至 66,000 分）的乘用车为例，1 月取得应缴 48,000 分（12 个月），7 月取得应缴 24,000 分（6 个月），12 月取得应缴 4,000 分（1 个月），而警用车船与捕捞渔船应缴 0 分，取得月份为 `none` 或 `0`、`13` 时不作推定，留待有权机关核定或者当事人另行主张后认定。

## 建模边界

建模边界：本模块不建模附表具体税目分类及各省、自治区、直辖市具体税额档次表（以外置参数 `AnnualTaxBracket` 与 `annualTaxFen` 传入），不建模第四条节约能源、使用新能源车船减免目录及自然灾害困难减免认定，亦不建模第五条地方公共交通与农村车船定期减免及第十条登记检验核查程序——上述行政认定与地方裁量事项由主管机关依实务核定。
-/

namespace CnLaw.Semantics.VehicleVesselTax

/-! ## 一、车船类别、纳税人与税额幅度（第一条、第二条） -/

/-- 车船资产类别（第一条、第二条）：区分车辆与船舶以对应不同税额确定主体。 -/
inductive TaxAssetKind where
  | vehicle
  | vessel
  deriving DecidableEq, Repr

/-- 具体适用税额确定机关（第二条）：“车辆的具体适用税额由省、自治区、直辖市人民政府依照本法所附《车船税税目税额表》规定的税额幅度和国务院的规定确定。”“船舶的具体适用税额由国务院在本法所附《车船税税目税额表》规定的税额幅度内确定。” -/
inductive RateSettingAuthority where
  | provincialGovernment
  | stateCouncil
  deriving DecidableEq, Repr

/-- 根据车船类别确定法定具体适用税额的制定机关（第二条）。 -/
def rateSettingAuthority : TaxAssetKind → RateSettingAuthority
  | .vehicle => .provincialGovernment
  | .vessel => .stateCouncil

/-- 纳税人身份角色（第一条）：“在中华人民共和国境内属于本法所附《车船税税目税额表》规定的车辆、船舶（以下简称车船）的所有人或者管理人，为车船税的纳税人，应当依照本法缴纳车船税。” -/
inductive TaxpayerRole where
  | owner
  | manager
  deriving DecidableEq, Repr

/-- 附表分档幅度税额参数（第二条，单位：分/年）。 -/
structure AnnualTaxBracket where
  minAnnualTaxFen : Nat
  maxAnnualTaxFen : Nat
  deriving DecidableEq, Repr

/-- 核验给定年税额是否落入法定税额幅度（含上下限，单位：分）。 -/
def isWithinAnnualBracket (annualTaxFen : Nat) (bracket : AnnualTaxBracket) : Bool :=
  bracket.minAnnualTaxFen ≤ annualTaxFen && annualTaxFen ≤ bracket.maxAnnualTaxFen

/-! ## 二、五类法定免税车船（第三条） -/

/-- 法定免税车船五类情形（第三条）：“下列车船免征车船税：（一）捕捞、养殖渔船；（二）军队、武装警察部队专用的车船；（三）警用车船；（四）悬挂应急救援专用号牌的国家综合性消防救援车辆和国家综合性消防救援专用船舶；（五）依照法律规定应当予以免税的外国驻华使领馆、国际组织驻华代表机构及其有关人员的车船。” -/
inductive StatutoryExemptionCategory where
  | fishingAquacultureVessel
  | militaryArmedPolice
  | policeUse
  | nationalFireRescue
  | diplomaticConsularIntlOrg
  deriving DecidableEq, Repr

/-- 第三条法定免税车船项号（1 至 5）。 -/
def exemptionItemNumber : StatutoryExemptionCategory → Nat
  | .fishingAquacultureVessel => 1
  | .militaryArmedPolice => 2
  | .policeUse => 3
  | .nationalFireRescue => 4
  | .diplomaticConsularIntlOrg => 5

/-- 第三条全部五类法定免税车船列表。 -/
def allStatutoryExemptions : List StatutoryExemptionCategory :=
  [ .fishingAquacultureVessel
  , .militaryArmedPolice
  , .policeUse
  , .nationalFireRescue
  , .diplomaticConsularIntlOrg
  ]

/-! ## 三、取得当月起算与按月折算精确算术（第一条、第二条、第三条、第八条） -/

/-- 车船税应税核定输入参数（第一条、第二条、第三条、第八条）。 -/
structure VehicleVesselTaxInput where
  assetKind : TaxAssetKind
  role : TaxpayerRole
  withinPrc : Bool
  inTaxSchedule : Bool
  exemption : Option StatutoryExemptionCategory
  bracket : AnnualTaxBracket
  annualTaxFen : Nat
  /-- 取得所有权或者管理权的月份（1 至 12）；缺失时为 `none`。 -/
  acquisitionMonth : Option Nat
  deriving DecidableEq, Repr

/-- 按月折算的精确税额结果（以十二分之几分表示，避免中途截断，同时给出整分商与余数）。 -/
structure ProratedTaxResult where
  taxableMonths : Nat
  /-- 精确年额分子（实际税额 = `exactNumeratorFen / 12` 分）。 -/
  exactNumeratorFen : Nat
  /-- 整分商（`exactNumeratorFen / 12`）。 -/
  floorFen : Nat
  /-- 除 12 余数（`exactNumeratorFen % 12`，恒小于 12）。 -/
  remainderMod12 : Nat
  deriving DecidableEq, Repr

/-- 取得当月至年底的应税月数计算（第八条）：“车船税纳税义务发生时间为取得车船所有权或者管理权的当月。”合法月份 `1..12` 核定为 `some (13 - m)`，缺失或非法月份不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def computeTaxableMonths (acquisitionMonth : Option Nat) : Option Nat :=
  match acquisitionMonth with
  | none => none
  | some m =>
    if 1 ≤ m && m ≤ 12 then
      some (13 - m)
    else
      none

/-- 按月折算精确算术函数：输入年税额（分）与应税月数，输出精确十二分之几分子及商余。 -/
def prorateAnnualTax (annualTaxFen : Nat) (monthsRemaining : Nat) : ProratedTaxResult :=
  let num := annualTaxFen * monthsRemaining
  { taxableMonths := monthsRemaining
  , exactNumeratorFen := num
  , floorFen := num / 12
  , remainderMod12 := num % 12
  }

/-- 零税额结果构造（用于不属征税范围或法定免税情形）。 -/
def zeroTaxResult : ProratedTaxResult :=
  { taxableMonths := 0
  , exactNumeratorFen := 0
  , floorFen := 0
  , remainderMod12 := 0
  }

/-- 车船税当年度应纳税额核心核定函数（第一条、第二条、第三条、第八条）。
    - 不在境内、不在税目表内或符合第三条五类法定免税情形的，直接核定为 `some zeroTaxResult`；
    - 应税情形下，年税额须落入法定幅度区间且取得月份为合法的 `some m`（`1 ≤ m ≤ 12`），否则不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalVehicleVesselTax (inp : VehicleVesselTaxInput) : Option ProratedTaxResult :=
  if !inp.withinPrc || !inp.inTaxSchedule then
    some zeroTaxResult
  else if inp.exemption.isSome then
    some zeroTaxResult
  else if !isWithinAnnualBracket inp.annualTaxFen inp.bracket then
    none
  else
    match computeTaxableMonths inp.acquisitionMonth with
    | none => none
    | some months => some (prorateAnnualTax inp.annualTaxFen months)

/-! ## 四、交强险保险机构代收代缴义务（第六条） -/

/-- 交强险代收代缴输入参数（第六条）：“从事机动车第三者责任强制保险业务的保险机构为机动车车船税的扣缴义务人，应当在收取保险费时依法代收车船税，并出具代收税款凭证。” -/
structure WithholdingInput where
  taxInput : VehicleVesselTaxInput
  isCompulsoryMotorInsurer : Bool
  collectingPremium : Bool
  deriving DecidableEq, Repr

/-- 代收代缴判定结果（第六条）。 -/
inductive WithholdingDecision where
  | collectAndIssueReceipt (tax : ProratedTaxResult)
  | noWithholdingRequired
  | taxParametersIncomplete
  deriving DecidableEq, Repr

/-- 核定交强险保险机构是否负有代收车船税并出具代收税款凭证的义务（第六条）。 -/
def evalInsurerWithholding (inp : WithholdingInput) : WithholdingDecision :=
  if inp.taxInput.assetKind ≠ .vehicle || !inp.isCompulsoryMotorInsurer || !inp.collectingPremium then
    .noWithholdingRequired
  else if !inp.taxInput.withinPrc || !inp.taxInput.inTaxSchedule || inp.taxInput.exemption.isSome then
    .noWithholdingRequired
  else
    match evalVehicleVesselTax inp.taxInput with
    | none => .taxParametersIncomplete
    | some res => .collectAndIssueReceipt res

/-! ## 五、核心规范定理、核验定理与具体算例 -/

/-- 第三条法定免税车船总数核验（具体核验）：五类法定免税车船总数恒为 5，项号依次覆盖 1 至 5。 -/
theorem art3_five_exemptions_conserved :
    allStatutoryExemptions.length = 5 ∧
    allStatutoryExemptions.map exemptionItemNumber = [1, 2, 3, 4, 5] := by
  decide

/-- 第三条五类法定免税项号单射性：不同免税类别对应不同项号。 -/
theorem art3_exemption_number_injective (a b : StatutoryExemptionCategory)
    (h : exemptionItemNumber a = exemptionItemNumber b) : a = b := by
  cases a <;> cases b <;> simp [exemptionItemNumber] at h ⊢

/-- 第二条税额确定机关分流定理：车辆由省级人民政府确定，船舶由国务院确定。 -/
theorem art2_authority_by_asset_kind :
    rateSettingAuthority .vehicle = .provincialGovernment ∧
    rateSettingAuthority .vessel = .stateCouncil := by
  decide

/-- 第二条幅度税额校验充要定理：适用年税额落入法定幅度当且仅当位于上下限闭区间内。 -/
theorem art2_bracket_valid_iff (t : Nat) (b : AnnualTaxBracket) :
    isWithinAnnualBracket t b = true ↔ b.minAnnualTaxFen ≤ t ∧ t ≤ b.maxAnnualTaxFen := by
  simp [isWithinAnnualBracket]

/-- 第一条征税范围排除定理：不在中华人民共和国境内或不属于附表税目车船的，应纳税额恒为 0。 -/
theorem art1_outside_scope_zero_tax (inp : VehicleVesselTaxInput)
    (h : inp.withinPrc = false ∨ inp.inTaxSchedule = false) :
    evalVehicleVesselTax inp = some zeroTaxResult := by
  cases h with
  | inl h1 => simp [evalVehicleVesselTax, h1]
  | inr h2 => simp [evalVehicleVesselTax, h2]

/-- 第三条法定免税定理：凡属第三条五类法定免税车船之一的，应纳税额恒为 0。 -/
theorem art3_exempt_asset_zero_tax (inp : VehicleVesselTaxInput)
    (cat : StatutoryExemptionCategory)
    (hEx : inp.exemption = some cat) :
    evalVehicleVesselTax inp = some zeroTaxResult := by
  unfold evalVehicleVesselTax
  cases h1 : inp.withinPrc <;> cases h2 : inp.inTaxSchedule <;> simp [hEx]

/-- 第二条超幅度年税额拒绝定理：应税且非免税车船的年税额超出法定幅度区间时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art2_out_of_bracket_returns_none (inp : VehicleVesselTaxInput)
    (hPrc : inp.withinPrc = true)
    (hSch : inp.inTaxSchedule = true)
    (hEx : inp.exemption = none)
    (hOut : isWithinAnnualBracket inp.annualTaxFen inp.bracket = false) :
    evalVehicleVesselTax inp = none := by
  simp [evalVehicleVesselTax, hPrc, hSch, hEx, hOut]

/-- 第八条缺失月份不作推定定理：应税且非免税车船取得月份为 `none` 时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art8_missing_month_returns_none (inp : VehicleVesselTaxInput)
    (hPrc : inp.withinPrc = true)
    (hSch : inp.inTaxSchedule = true)
    (hEx : inp.exemption = none)
    (hIn : isWithinAnnualBracket inp.annualTaxFen inp.bracket = true)
    (hNone : inp.acquisitionMonth = none) :
    evalVehicleVesselTax inp = none := by
  simp [evalVehicleVesselTax, computeTaxableMonths, hPrc, hSch, hEx, hIn, hNone]

/-- 第八条非法月份不作推定定理：月份为 0 或大于 12 时 `computeTaxableMonths` 不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art8_invalid_month_returns_none (m : Nat) (h : m = 0 ∨ m > 12) :
    computeTaxableMonths (some m) = none := by
  unfold computeTaxableMonths
  cases h with
  | inl h0 => subst h0; simp
  | inr h12 =>
    have hfalse : (1 ≤ m && m ≤ 12) = false := by
      simp [Nat.not_le.mpr h12]
    simp [hfalse]

/-- 第八条全年月份核验定理：对于任意合法取得月份 `m ∈ [1, 12]`，取得前已过月数 `m - 1` 与当月至年底应税月数 `13 - m` 之和恒等于 12。 -/
theorem art8_taxable_months_conserved (m : Nat) (h1 : 1 ≤ m) (h12 : m ≤ 12) :
    (m - 1) + (13 - m) = 12 := by
  omega

/-- 第八条按月折算精确年额核验定理：取得前月数对应分子与取得后应税月数对应分子之和恒等于 `annualTaxFen * 12`。 -/
theorem art8_annual_twelfths_conserved (annualTaxFen m : Nat) (h1 : 1 ≤ m) (h12 : m ≤ 12) :
    annualTaxFen * (m - 1) + (prorateAnnualTax annualTaxFen (13 - m)).exactNumeratorFen =
    annualTaxFen * 12 := by
  simp only [prorateAnnualTax]
  have hsum : (m - 1) + (13 - m) = 12 := by omega
  rw [← Nat.mul_add, hsum]

/-- 第八条商余精确重构定理：任意年税额与应税月数下，`floorFen * 12 + remainderMod12 = exactNumeratorFen` 且 `remainderMod12 < 12`。 -/
theorem art8_proration_div_mod_identity (annualTaxFen months : Nat) :
    (prorateAnnualTax annualTaxFen months).floorFen * 12 +
    (prorateAnnualTax annualTaxFen months).remainderMod12 =
    (prorateAnnualTax annualTaxFen months).exactNumeratorFen ∧
    (prorateAnnualTax annualTaxFen months).remainderMod12 < 12 := by
  simp only [prorateAnnualTax]
  constructor
  · have h := Nat.div_add_mod (annualTaxFen * months) 12
    omega
  · exact Nat.mod_lt _ (by decide)

/-- 第八条一月取得全年计征定理：1 月取得车船时应税月数为 12，整分商恒等于年税额且余数为 0。 -/
theorem art8_january_full_annual_tax (annualTaxFen : Nat) :
    prorateAnnualTax annualTaxFen 12 =
    { taxableMonths := 12
    , exactNumeratorFen := annualTaxFen * 12
    , floorFen := annualTaxFen
    , remainderMod12 := 0 } := by
  simp only [prorateAnnualTax]
  have hdiv : (annualTaxFen * 12) / 12 = annualTaxFen := Nat.mul_div_left annualTaxFen (by decide)
  have hmod : (annualTaxFen * 12) % 12 = 0 := Nat.mul_mod_left annualTaxFen 12
  simp [hdiv, hmod]

/-- 第八条整月年额精确核验定理：当年税额为 12 的整数倍（`annualTaxFen = 12 * monthlyFen`）时，取得前折算整分额与取得后折算整分额之和恒等于年税额。 -/
theorem art8_monthly_divisible_exact_conservation (monthlyFen m : Nat) (h1 : 1 ≤ m) (h12 : m ≤ 12) :
    (prorateAnnualTax (12 * monthlyFen) (m - 1)).floorFen +
    (prorateAnnualTax (12 * monthlyFen) (13 - m)).floorFen =
    12 * monthlyFen := by
  simp only [prorateAnnualTax]
  have hA : (12 * monthlyFen * (m - 1)) / 12 = monthlyFen * (m - 1) := by
    have : 12 * monthlyFen * (m - 1) = 12 * (monthlyFen * (m - 1)) := by
      rw [Nat.mul_assoc]
    rw [this, Nat.mul_div_right _ (by decide)]
  have hB : (12 * monthlyFen * (13 - m)) / 12 = monthlyFen * (13 - m) := by
    have : 12 * monthlyFen * (13 - m) = 12 * (monthlyFen * (13 - m)) := by
      rw [Nat.mul_assoc]
    rw [this, Nat.mul_div_right _ (by decide)]
  rw [hA, hB, ← Nat.mul_add]
  have hsum : (m - 1) + (13 - m) = 12 := by omega
  rw [hsum, Nat.mul_comm]

/-- 第八条取得月份单调性定理：在合法月份内，取得月份越早（`m1 ≤ m2`），当年应纳税额精确分子越高或相等。 -/
theorem art8_earlier_month_higher_or_equal_tax (annualTaxFen m1 m2 : Nat)
    (_h1 : 1 ≤ m1) (h12 : m1 ≤ m2) (_h2 : m2 ≤ 12) :
    (prorateAnnualTax annualTaxFen (13 - m2)).exactNumeratorFen ≤
    (prorateAnnualTax annualTaxFen (13 - m1)).exactNumeratorFen := by
  simp only [prorateAnnualTax]
  apply Nat.mul_le_mul_left
  omega

/-- 第六条交强险保险机构代收代缴定理：应税机动车投保交强险且参数完备时，保险机构须代收车船税并出具代收税款凭证。 -/
theorem art6_compulsory_insurer_must_withhold (inp : WithholdingInput) (m : Nat)
    (hVeh : inp.taxInput.assetKind = .vehicle)
    (hIns : inp.isCompulsoryMotorInsurer = true)
    (hPre : inp.collectingPremium = true)
    (hPrc : inp.taxInput.withinPrc = true)
    (hSch : inp.taxInput.inTaxSchedule = true)
    (hEx : inp.taxInput.exemption = none)
    (hIn : isWithinAnnualBracket inp.taxInput.annualTaxFen inp.taxInput.bracket = true)
    (hM : inp.taxInput.acquisitionMonth = some m)
    (h1 : 1 ≤ m) (h12 : m ≤ 12) :
    evalInsurerWithholding inp =
      .collectAndIssueReceipt (prorateAnnualTax inp.taxInput.annualTaxFen (13 - m)) := by
  have hvalid : (1 ≤ m && m ≤ 12) = true := by simp [h1, h12]
  simp [evalInsurerWithholding, evalVehicleVesselTax, computeTaxableMonths,
        hVeh, hIns, hPre, hPrc, hSch, hEx, hIn, hM, hvalid]

/-- 第六条船舶或免税车船不触发交强险代收定理：船舶或法定免税车船不适用机动车交强险代收代缴。 -/
theorem art6_vessel_or_exempt_no_withholding (inp : WithholdingInput)
    (h : inp.taxInput.assetKind = .vessel ∨ inp.taxInput.exemption.isSome = true) :
    evalInsurerWithholding inp = .noWithholdingRequired := by
  cases h with
  | inl hV => simp [evalInsurerWithholding, hV]
  | inr hE =>
    unfold evalInsurerWithholding
    cases h1 : inp.taxInput.assetKind <;>
    cases h2 : inp.isCompulsoryMotorInsurer <;>
    cases h3 : inp.collectingPremium <;>
    simp [hE]

/-- 具体算例一（第二条、第三条、第八条）：年税额 480.00 元（48,000 分，幅度 36,000 至 66,000 分）乘用车 1 月、7 月、12 月取得及免税、超幅度与缺失月份核验。 -/
theorem art2_art3_art8_tax_concrete :
    let br : AnnualTaxBracket := { minAnnualTaxFen := 36000, maxAnnualTaxFen := 66000 }
    let base (m : Option Nat) (ex : Option StatutoryExemptionCategory) (amt : Nat) : VehicleVesselTaxInput :=
      { assetKind := .vehicle, role := .owner, withinPrc := true, inTaxSchedule := true
      , exemption := ex, bracket := br, annualTaxFen := amt, acquisitionMonth := m }
    evalVehicleVesselTax (base (some 1) none 48000) =
      some { taxableMonths := 12, exactNumeratorFen := 576000, floorFen := 48000, remainderMod12 := 0 } ∧
    evalVehicleVesselTax (base (some 7) none 48000) =
      some { taxableMonths := 6, exactNumeratorFen := 288000, floorFen := 24000, remainderMod12 := 0 } ∧
    evalVehicleVesselTax (base (some 12) none 48000) =
      some { taxableMonths := 1, exactNumeratorFen := 48000, floorFen := 4000, remainderMod12 := 0 } ∧
    evalVehicleVesselTax (base (some 7) (some .policeUse) 48000) = some zeroTaxResult ∧
    evalVehicleVesselTax (base (some 7) none 70000) = none ∧
    evalVehicleVesselTax (base none none 48000) = none ∧
    evalVehicleVesselTax (base (some 0) none 48000) = none ∧
    evalVehicleVesselTax (base (some 13) none 48000) = none := by
  decide

/-- 具体算例二（第六条）：交强险保险机构对应税机动车代收代缴、对警用免税车辆及船舶不代收。 -/
theorem art6_withholding_concrete :
    let br : AnnualTaxBracket := { minAnnualTaxFen := 36000, maxAnnualTaxFen := 66000 }
    let taxableCar : VehicleVesselTaxInput :=
      { assetKind := .vehicle, role := .owner, withinPrc := true, inTaxSchedule := true
      , exemption := none, bracket := br, annualTaxFen := 48000, acquisitionMonth := some 7 }
    let policeCar : VehicleVesselTaxInput := { taxableCar with exemption := some .policeUse }
    let cargoVessel : VehicleVesselTaxInput := { taxableCar with assetKind := .vessel }
    evalInsurerWithholding { taxInput := taxableCar, isCompulsoryMotorInsurer := true, collectingPremium := true } =
      .collectAndIssueReceipt { taxableMonths := 6, exactNumeratorFen := 288000, floorFen := 24000, remainderMod12 := 0 } ∧
    evalInsurerWithholding { taxInput := policeCar, isCompulsoryMotorInsurer := true, collectingPremium := true } =
      .noWithholdingRequired ∧
    evalInsurerWithholding { taxInput := cargoVessel, isCompulsoryMotorInsurer := true, collectingPremium := true } =
      .noWithholdingRequired := by
  decide

/-- Main.lean 演示输出入口：展示车船税法免税项数、按月折算及交强险代收算例。 -/
def demoOutput : IO Unit := do
  let br : AnnualTaxBracket := { minAnnualTaxFen := 36000, maxAnnualTaxFen := 66000 }
  let julyCar : VehicleVesselTaxInput :=
    { assetKind := .vehicle, role := .owner, withinPrc := true, inTaxSchedule := true
    , exemption := none, bracket := br, annualTaxFen := 48000, acquisitionMonth := some 7 }
  let decCar : VehicleVesselTaxInput := { julyCar with acquisitionMonth := some 12 }
  IO.println ""
  IO.println "《中华人民共和国车船税法（2019）》纳税义务、法定免税与按月折算"
  IO.println s!"    - 第三条法定免税车船类别数: {allStatutoryExemptions.length}"
  IO.println s!"    - 年税额480元乘用车7月取得(6个月): {repr (evalVehicleVesselTax julyCar)}"
  IO.println s!"    - 年税额480元乘用车12月取得(1个月): {repr (evalVehicleVesselTax decCar)}"

end CnLaw.Semantics.VehicleVesselTax
