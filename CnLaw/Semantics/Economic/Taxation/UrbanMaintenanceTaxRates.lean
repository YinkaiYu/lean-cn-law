import Init

/-!
# CnLaw.Semantics.UrbanMaintenanceTaxRates — 《城市维护建设税法》计税依据、进口不征收与三档税率语义建模与精确算术证明

版本与外部官本声明：本模块依据《中华人民共和国城市维护建设税法（2020）》（中华人民共和国主席令第 51 号，
2021 年 9 月 1 日起施行；经聚法现行有效版本核对，暂未收录于仓库 `corpus/`，原文取自第五批交接包
`batch5_fulltexts/urban_maintenance_construction_tax_law.txt`）第二条、第三条、第四条与第五条，
对以实际缴纳增值税、消费税扣除期末留抵退税额为计税依据、进口及境外向境内销售不征收、
市区 7%／县城或镇 5%／其他地区 1% 三档税率以及应纳税额精确整数计算进行 Lean 4 正面核验。
关于原选题名称提及的教育费附加（3%）与地方教育附加（2%）：上述两项附加费所依行政规章及规范性文件
未纳入本次逐字官本，本模块明示将其排除于法定城市维护建设税主模型之外，仅提供外置附征费率参数
（`externalSurchargePct : Option Nat`）接口供按同一计税依据作可选合并测算，不编造任何未入库条文。

计量口径：货币金额统一以分（fen）为计量单位（1 元 = 100 分）；税率以百分数分子自然数表示（7、5、1，分母恒为 100），
所有比例关系均以精确整数交叉相乘验证（不引入浮点近似）；未核定的主税实缴税额以 `Option Nat` 承载（`none` 返回 `none`，
不静默归零）。

1. **计税依据与留抵退税扣除**（第 2 条）：“城市维护建设税以纳税人依法实际缴纳的增值税、消费税税额为计税依据。”
   “城市维护建设税的计税依据应当按照规定扣除期末留抵退税退还的增值税税额。”
   经证明：未核定实缴增值税或消费税税额（`none`）时返回 `none`（`art2_missing_main_tax_returns_none`）；
   留抵退税额不超过两税实缴合计额时，计税依据与留抵退税额之和恒等于实际缴纳增值税、消费税合计额
   （`art2_tax_base_conservation`）；留抵退税额达到或超过两税实缴合计额时，计税依据归零（`art2_excess_refund_zeroes_base`）。

2. **进口货物与境外向境内销售不征收**（第 3 条）：“对进口货物或者境外单位和个人向境内销售劳务、服务、无形资产缴纳的
   增值税、消费税税额，不征收城市维护建设税。”经证明：凡属进口货物或境外向境内销售劳务、服务、无形资产所缴两税，
   城市维护建设税应纳税额恒为 0，不受纳税人所在地税率档次影响（`art3_import_and_crossborder_exempt`）。

3. **三档税率有序性与应纳税额精确交叉相乘**（第 4 条、第 5 条）：“城市维护建设税税率如下：
   （一）纳税人所在地在市区的，税率为百分之七；
   （二）纳税人所在地在县城、镇的，税率为百分之五；
   （三）纳税人所在地不在市区、县城或者镇的，税率为百分之一。”
   “城市维护建设税的应纳税额按照计税依据乘以具体适用税率计算。”
   经证明：三档法定税率依次为 7%、5%、1% 且严格满足 1% < 5% < 7%（`art4_three_rate_tiers`、`art4_rate_tier_monotonicity`）；
   任意计税依据下，三档应纳税额严格满足其他地区 ≤ 县城或镇 ≤ 市区（`art5_tax_payable_monotonic_in_tier`）；
   当计税依据为 100 分的整数倍（整元）时，应纳税额满足精确整数交叉相乘等式 `tax * 100 = base * ratePct`
   （`art5_exact_cross_multiply_whole_yuan`）；对任意自然数计税依据（含非整元分值），
   商与余数恒满足 `tax * 100 + rem = base * ratePct ∧ rem < 100`（`art5_division_remainder_conservation`）。

4. **外置附征参数与具体算例**（第 2–5 条）：外置附征参数为 `none` 时仅计城建税（`external_surcharge_none_equals_umct`），
   给定外置附征百分比分子（如 3% + 2% = 5%）时，合并费率精确满足交叉相乘分配律（`external_surcharge_additive_exact`）。
   具体算例以实缴增值税 80,000 元、消费税 20,000 元、期末留抵退税 10,000 元（计税依据 90,000 元 = 9,000,000 分）核验：
   市区应纳 6,300 元（630,000 分）、县城或镇应纳 4,500 元（450,000 分）、其他地区应纳 900 元（90,000 分）；
   同额进口货物两税不征收，应纳税额为 0；若加计外置 5% 附征参数，市区合计 10,800 元（1,080,000 分）
   （`art2_art5_concrete_rates_and_exemption`、`external_surcharge_concrete`）。

建模边界：本模块不建模增值税与消费税主税计算，亦不建模第 4 条第 2 款各省级行政区关于纳税人所在地的具体认定规则、
第 6 条国务院专项减免以及未纳入本次逐字官本的教育费附加与地方教育附加法定征收规则。与仓库既有
`VatGeneralMainline.lean`、`VatCreditCarryforward.lean` 及 `TaxRecovery.lean` 条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.UrbanMaintenanceTaxRates

/-! ## 一、应税来源、纳税人所在地与三档法定税率（第 3 条、第 4 条） -/

/-- 第 3 条：增值税、消费税税额的业务来源分类。 -/
inductive TaxSourceKind where
  /-- 境内应税行为缴纳的增值税、消费税（计入城市维护建设税计税依据）。 -/
  | domesticTaxable
  /-- 进口货物缴纳的增值税、消费税（第 3 条不征收）。 -/
  | importedGoods
  /-- 境外单位和个人向境内销售劳务、服务、无形资产缴纳的增值税、消费税（第 3 条不征收）。 -/
  | overseasToDomesticSupply
  deriving Repr, DecidableEq

/-- 第 4 条第 1 款：纳税人所在地三档分类。 -/
inductive TaxpayerLocationTier where
  /-- 第 4 条第 1 项：纳税人所在地在市区，税率 7%。 -/
  | urbanDistrict
  /-- 第 4 条第 2 项：纳税人所在地在县城、镇，税率 5%。 -/
  | countyOrTown
  /-- 第 4 条第 3 项：纳税人所在地不在市区、县城或者镇，税率 1%。 -/
  | otherArea
  deriving Repr, DecidableEq

/-- 第 4 条第 1 款：三档税率百分数分子（分母恒为 100）。 -/
def statutoryRatePct : TaxpayerLocationTier → Nat
  | .urbanDistrict => 7
  | .countyOrTown  => 5
  | .otherArea     => 1

/-- 第 4 条第 1 款：三档税率档次完整列举。 -/
def allLocationTiers : List TaxpayerLocationTier :=
  [.urbanDistrict, .countyOrTown, .otherArea]

/-- 第 3 条：判断该项增值税、消费税来源是否属于城市维护建设税征收范围。 -/
def isSubjectToUmct : TaxSourceKind → Bool
  | .domesticTaxable          => true
  | .importedGoods            => false
  | .overseasToDomesticSupply => false

/-! ## 二、计税依据与应纳税额计算（第 2 条、第 5 条） -/

/-- 第 2–5 条：城市维护建设税计算输入（金额单位：分；未核定实缴两税以 `Option Nat` 承载）。 -/
structure UmctInput where
  sourceKind : TaxSourceKind
  locationTier : TaxpayerLocationTier
  vatPaidFen : Option Nat
  consumptionTaxPaidFen : Option Nat
  endPeriodRefundVatFen : Nat
  deriving Repr, DecidableEq

/-- 第 2–5 条：城市维护建设税核算结果（金额单位：分）。 -/
structure UmctResult where
  /-- 计税依据（分）：境内应税为 `(vat + ct) - refund`，进口/境外向境内销售为 0。 -/
  taxBaseFen : Nat
  /-- 适用税率百分数分子（7、5 或 1；不征收情形仍记录所在地法定档次或标明不征收）。 -/
  appliedRatePct : Nat
  /-- 应纳税额（分），按整数向下取整 `taxBaseFen * appliedRatePct / 100`。 -/
  taxPayableFen : Nat
  /-- 精确整数除法余数（分，恒小于 100）。 -/
  remainderFen : Nat
  /-- 是否适用第 3 条不征收规则。 -/
  isExemptUnderArt3 : Bool
  deriving Repr, DecidableEq

/-- 第 2 条：境内实际缴纳两税扣除期末留抵退税后的计税依据（分）。 -/
def domesticTaxBaseFen (vatFen ctFen refundFen : Nat) : Nat :=
  (vatFen + ctFen) - refundFen

/-- 第 5 条：依计税依据与百分数税率分子计算应纳税额（分）。 -/
def computeTaxFen (baseFen ratePct : Nat) : Nat :=
  (baseFen * ratePct) / 100

/-- 第 5 条：依计税依据与百分数税率分子计算精确除法余数（分）。 -/
def computeTaxRemainderFen (baseFen ratePct : Nat) : Nat :=
  (baseFen * ratePct) % 100

/-- 第 2–5 条：城市维护建设税完整核验入口；主税实缴额缺失时返回 `none`。 -/
def evalUmct (inp : UmctInput) : Option UmctResult :=
  match inp.vatPaidFen, inp.consumptionTaxPaidFen with
  | some vat, some ct =>
    let rate := statutoryRatePct inp.locationTier
    if !isSubjectToUmct inp.sourceKind then
      some
        { taxBaseFen := 0
        , appliedRatePct := rate
        , taxPayableFen := 0
        , remainderFen := 0
        , isExemptUnderArt3 := true
        }
    else
      let base := domesticTaxBaseFen vat ct inp.endPeriodRefundVatFen
      some
        { taxBaseFen := base
        , appliedRatePct := rate
        , taxPayableFen := computeTaxFen base rate
        , remainderFen := computeTaxRemainderFen base rate
        , isExemptUnderArt3 := false
        }
  | _, _ => none

/-! ## 三、外置附征参数可选测算接口（明示排除于本次逐字官本之外） -/

/-- 外置附征参数测算：仅在用户显式传入 `externalSurchargePct`（百分数分子，如 3 或 5）时，
按同一计税依据计算城市维护建设税与外置附征的合并应缴额（分）；传入 `none` 时仅返回城建税额。 -/
def evalUmctWithExternalSurcharge (inp : UmctInput) (externalSurchargePct : Option Nat) : Option Nat :=
  match evalUmct inp with
  | none => none
  | some res =>
    if res.isExemptUnderArt3 then
      some 0
    else
      match externalSurchargePct with
      | none => some res.taxPayableFen
      | some extPct => some (computeTaxFen res.taxBaseFen (res.appliedRatePct + extPct))

/-! ## 四、全称定理、精确算术证明与具体算例（第 2–5 条） -/

/-- 第 4 条：三档税率档次总数守恒为 3，法定百分数依次为 7%、5%、1%。 -/
theorem art4_three_rate_tiers :
    allLocationTiers.length = 3 ∧
    statutoryRatePct .urbanDistrict = 7 ∧
    statutoryRatePct .countyOrTown = 5 ∧
    statutoryRatePct .otherArea = 1 := by
  decide

/-- 第 4 条：三档税率呈严格递增序关系（其他地区 1% < 县城或镇 5% < 市区 7%）。 -/
theorem art4_rate_tier_monotonicity :
    statutoryRatePct .otherArea < statutoryRatePct .countyOrTown ∧
    statutoryRatePct .countyOrTown < statutoryRatePct .urbanDistrict := by
  decide

/-- 第 2 条：增值税或消费税实缴税额缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art2_missing_main_tax_returns_none (src : TaxSourceKind) (tier : TaxpayerLocationTier)
    (x : Option Nat) (ref : Nat) :
    evalUmct
      { sourceKind := src, locationTier := tier, vatPaidFen := none
      , consumptionTaxPaidFen := x, endPeriodRefundVatFen := ref } = none ∧
    evalUmct
      { sourceKind := src, locationTier := tier, vatPaidFen := x
      , consumptionTaxPaidFen := none, endPeriodRefundVatFen := ref } = none := by
  cases x <;> constructor <;> rfl

/-- 第 2 条计税依据守恒：期末留抵退税额不超过两税实缴合计额时，计税依据与留抵退税额之和恒等于两税实缴合计额。 -/
theorem art2_tax_base_conservation (vat ct refund : Nat) (h : refund ≤ vat + ct) :
    domesticTaxBaseFen vat ct refund + refund = vat + ct := by
  simp [domesticTaxBaseFen]
  omega

/-- 第 2 条：期末留抵退税额达到或超过两税实缴合计额时，计税依据为 0 且应纳税额为 0。 -/
theorem art2_excess_refund_zeroes_base (tier : TaxpayerLocationTier) (vat ct refund : Nat)
    (h : vat + ct ≤ refund) :
    ∃ r, evalUmct
      { sourceKind := .domesticTaxable, locationTier := tier
      , vatPaidFen := some vat, consumptionTaxPaidFen := some ct
      , endPeriodRefundVatFen := refund } = some r ∧
      r.taxBaseFen = 0 ∧ r.taxPayableFen = 0 := by
  refine ⟨_, rfl, ?_, ?_⟩
  · simp [domesticTaxBaseFen]; omega
  · have h0 : vat + ct - refund = 0 := by omega
    simp [domesticTaxBaseFen, computeTaxFen, h0]

/-- 第 3 条：进口货物及境外单位和个人向境内销售劳务、服务、无形资产所缴两税，不征收城市维护建设税。 -/
theorem art3_import_and_crossborder_exempt (src : TaxSourceKind)
    (hsrc : src = .importedGoods ∨ src = .overseasToDomesticSupply)
    (tier : TaxpayerLocationTier) (vat ct refund : Nat) :
    evalUmct
      { sourceKind := src, locationTier := tier
      , vatPaidFen := some vat, consumptionTaxPaidFen := some ct
      , endPeriodRefundVatFen := refund } =
      some
        { taxBaseFen := 0
        , appliedRatePct := statutoryRatePct tier
        , taxPayableFen := 0
        , remainderFen := 0
        , isExemptUnderArt3 := true
        } := by
  rcases hsrc with rfl | rfl <;> rfl

/-- 第 5 条精确整数除法守恒：对任意计税依据与税率分子，商乘 100 加余数恒等于精确分子积，且余数小于 100。 -/
theorem art5_division_remainder_conservation (baseFen ratePct : Nat) :
    computeTaxFen baseFen ratePct * 100 + computeTaxRemainderFen baseFen ratePct = baseFen * ratePct ∧
    computeTaxRemainderFen baseFen ratePct < 100 := by
  simp [computeTaxFen, computeTaxRemainderFen]
  omega

/-- 第 5 条整元精确交叉相乘：当计税依据为整元（100 分的整数倍 `100 * yuan`）时，
应纳税额无余数且精确满足 `tax * 100 = base * ratePct`。 -/
theorem art5_exact_cross_multiply_whole_yuan (yuan ratePct : Nat) :
    computeTaxFen (100 * yuan) ratePct * 100 = (100 * yuan) * ratePct ∧
    computeTaxRemainderFen (100 * yuan) ratePct = 0 := by
  have hmul : 100 * yuan * ratePct = 100 * (yuan * ratePct) := Nat.mul_assoc 100 yuan ratePct
  simp [computeTaxFen, computeTaxRemainderFen, hmul]
  omega

/-- 第 5 条档次单调性：同一计税依据下，应纳税额严格满足其他地区 ≤ 县城或镇 ≤ 市区。 -/
theorem art5_tax_payable_monotonic_in_tier (baseFen : Nat) :
    computeTaxFen baseFen (statutoryRatePct .otherArea) ≤
      computeTaxFen baseFen (statutoryRatePct .countyOrTown) ∧
    computeTaxFen baseFen (statutoryRatePct .countyOrTown) ≤
      computeTaxFen baseFen (statutoryRatePct .urbanDistrict) := by
  simp [computeTaxFen, statutoryRatePct]
  omega

/-- 第 5 条计税依据单调性：同一税率档次下，计税依据不减则应纳税额不减。 -/
theorem art5_tax_payable_monotonic_in_base (tier : TaxpayerLocationTier) (b1 b2 : Nat) (h : b1 ≤ b2) :
    computeTaxFen b1 (statutoryRatePct tier) ≤ computeTaxFen b2 (statutoryRatePct tier) := by
  cases tier <;> simp [computeTaxFen, statutoryRatePct] <;> omega

/-- 第 4–5 条整元比例精确校验：对整元计税依据，市区应纳税额与县城或镇应纳税额之比精确满足 5 × 市区税额 = 7 × 县城税额。 -/
theorem art4_art5_tier_ratio_cross_multiply (yuan : Nat) :
    5 * computeTaxFen (100 * yuan) (statutoryRatePct .urbanDistrict) =
      7 * computeTaxFen (100 * yuan) (statutoryRatePct .countyOrTown) ∧
    computeTaxFen (100 * yuan) (statutoryRatePct .urbanDistrict) =
      7 * computeTaxFen (100 * yuan) (statutoryRatePct .otherArea) := by
  simp [computeTaxFen, statutoryRatePct]
  omega

/-- 外置附征参数为 `none` 时，合并测算结果恒等于法定城市维护建设税应纳税额。 -/
theorem external_surcharge_none_equals_umct (inp : UmctInput) (res : UmctResult)
    (h : evalUmct inp = some res) :
    evalUmctWithExternalSurcharge inp none = some res.taxPayableFen := by
  simp [evalUmctWithExternalSurcharge, h]
  by_cases he : res.isExemptUnderArt3 = true
  · simp [he]
    cases hsrc : inp.sourceKind <;> cases hvat : inp.vatPaidFen <;> cases hct : inp.consumptionTaxPaidFen <;>
      simp [evalUmct, isSubjectToUmct, hsrc, hvat, hct] at h
    · rw [← h] at he; simp at he
    · rw [← h]
    · rw [← h]
  · simp [he]

/-- 外置附征参数整元可加性：计税依据为整元时，按合并百分数计算的结果精确等于城建税与外置附征分别计算之和。 -/
theorem external_surcharge_additive_exact (yuan ratePct extPct : Nat) :
    computeTaxFen (100 * yuan) (ratePct + extPct) =
      computeTaxFen (100 * yuan) ratePct + computeTaxFen (100 * yuan) extPct := by
  simp [computeTaxFen]
  have h1 : 100 * yuan * (ratePct + extPct) = 100 * (yuan * ratePct + yuan * extPct) := by
    rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add]
  have h2 : 100 * yuan * ratePct = 100 * (yuan * ratePct) := Nat.mul_assoc 100 yuan ratePct
  have h3 : 100 * yuan * extPct = 100 * (yuan * extPct) := Nat.mul_assoc 100 yuan extPct
  rw [h1, h2, h3]
  omega

/-- 第 2–5 条具体算例：境内实缴增值税 80,000 元、消费税 20,000 元、期末留抵退税 10,000 元
（计税依据 90,000 元 = 9,000,000 分），市区应纳 6,300 元、县城或镇应纳 4,500 元、其他地区应纳 900 元；
同额进口货物与境外向境内销售不征收（0 分）；主税缺失返回 `none`。 -/
theorem art2_art5_concrete_rates_and_exemption :
    let mk (src : TaxSourceKind) (tier : TaxpayerLocationTier) : UmctInput :=
      { sourceKind := src, locationTier := tier
      , vatPaidFen := some 8000000, consumptionTaxPaidFen := some 2000000
      , endPeriodRefundVatFen := 1000000
      }
    (evalUmct (mk .domesticTaxable .urbanDistrict)).map (·.taxPayableFen) = some 630000 ∧
    (evalUmct (mk .domesticTaxable .countyOrTown)).map (·.taxPayableFen) = some 450000 ∧
    (evalUmct (mk .domesticTaxable .otherArea)).map (·.taxPayableFen) = some 90000 ∧
    (evalUmct (mk .importedGoods .urbanDistrict)).map (·.taxPayableFen) = some 0 ∧
    (evalUmct (mk .overseasToDomesticSupply .urbanDistrict)).map (·.taxPayableFen) = some 0 ∧
    evalUmct
      { sourceKind := .domesticTaxable, locationTier := .urbanDistrict
      , vatPaidFen := none, consumptionTaxPaidFen := some 2000000
      , endPeriodRefundVatFen := 0 } = none := by
  decide

/-- 外置附征参数具体算例：同上 90,000 元计税依据，市区仅计城建税 6,300 元（630,000 分），
传入外置 5% 附征参数（例如 3% + 2%）时合并为 10,800 元（1,080,000 分），进口不征收情形仍为 0。 -/
theorem external_surcharge_concrete :
    let domUrban : UmctInput :=
      { sourceKind := .domesticTaxable, locationTier := .urbanDistrict
      , vatPaidFen := some 8000000, consumptionTaxPaidFen := some 2000000
      , endPeriodRefundVatFen := 1000000
      }
    let impUrban : UmctInput :=
      { domUrban with sourceKind := .importedGoods }
    evalUmctWithExternalSurcharge domUrban none = some 630000 ∧
    evalUmctWithExternalSurcharge domUrban (some 5) = some 1080000 ∧
    evalUmctWithExternalSurcharge impUrban (some 5) = some 0 := by
  decide

/-- Main.lean 演示输出入口：展示《城市维护建设税法》第 2–5 条三档税率与进口不征收算例。 -/
def demoOutput : IO Unit := do
  let mk (src : TaxSourceKind) (tier : TaxpayerLocationTier) : UmctInput :=
    { sourceKind := src, locationTier := tier
    , vatPaidFen := some 8000000, consumptionTaxPaidFen := some 2000000
    , endPeriodRefundVatFen := 1000000
    }
  IO.println ""
  IO.println "《城市维护建设税法》第2-5条计税依据、进口不征收与三档税率"
  IO.println s!"    - 计税依据90,000元(9,000,000分): 市区7%={repr ((evalUmct (mk .domesticTaxable .urbanDistrict)).map (·.taxPayableFen))}分, 县城/镇5%={repr ((evalUmct (mk .domesticTaxable .countyOrTown)).map (·.taxPayableFen))}分, 其他1%={repr ((evalUmct (mk .domesticTaxable .otherArea)).map (·.taxPayableFen))}分"
  IO.println s!"    - 进口货物两税(第3条不征收): {repr ((evalUmct (mk .importedGoods .urbanDistrict)).map (·.taxPayableFen))}分"

end CnLaw.Semantics.UrbanMaintenanceTaxRates
