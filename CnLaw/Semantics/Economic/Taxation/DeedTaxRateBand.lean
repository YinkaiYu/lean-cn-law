import Init.Omega

/-!
# CnLaw.Semantics.DeedTaxRateBand — 《契税法》幅度税率、三类计税依据、六项免税与登记前退税语义建模与核验

## 版本、外部官本与口径说明

- **外部官本声明**：本模块依据《中华人民共和国契税法（2020）》（中华人民共和国主席令第 52 号，2020 年 8 月 11 日全国人民代表大会常务委员会通过，2021-09-01 施行）。经聚法现行有效版本核对，全文暂未收录于仓库 `corpus/`，本模块注释内全部中文引号引文均逐字抄录自随批核对的官本全文 `deed_tax_law.txt`。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）。适用税率在 3% 至 5% 幅度内作为省级外置万分率参数 `rateBps`（3% 对应 300，5% 对应 500，支持区间内任意百分之一百分点精度如 3.5% = 350），应纳税额统一以万分之一分（`1/10000` 分）计，零除法、零舍入。未核定价格或未知已缴税额以 `Option Nat` 承载，缺失时不作静默归零而返回 `none`。

## 核心规范与机器核验结论

1. **百分之三至百分之五幅度税率**（第 3 条、第 5 条）：契税税率为 3% 至 5%，应纳税额按照计税依据乘以具体适用税率计算。经证明：省级适用税率合法当且仅当 `300 ≤ rateBps ∧ rateBps ≤ 500`，超出该幅度返回 `none`；合法税率下非免税应纳税额恒落于计税依据 3% 至 5% 闭区间内，且随计税依据与适用税率单调不减。
2. **三类计税依据**（第 4 条）：出让、出售、买卖以合同确定的成交价格（含货币、实物及其他经济利益对应价款）计税；互换以所互换土地使用权、房屋价格的差额计税；赠与及其他无价格权属转移以税务机关依法核定的市场价格计税。经证明：买卖成交价格等于三类对价之和；互换差额满足对称性且等值互换计税依据为 0、应纳税额恒为 `some 0`；赠与尚未核定价格（`none`）时返回 `none`。
3. **六项法定免征契税情形**（第 6 条）：国家机关等办公科研设施、非营利学校医院福利机构、荒山荒地荒滩农林牧渔生产、夫妻更名、法定继承及外国驻华使领馆等六项情形免征契税。经证明：六项法定免税编号一一对应 1 至 6 且彼此互斥；凡属任一法定免税情形（且税率参数合法）时，应纳税额恒为 `some 0`。
4. **权属登记前合同失效退税**（第 12 条）：在依法办理土地、房屋权属登记前，权属转移合同或合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可申请退还已缴税款。经证明：四类合同失效事由编号覆盖 1 至 4；未办理权属登记且具备任一失效事由时可申请全额退还已缴税款；已办理登记或合同未失效时不触发第 12 条退税（返回 `some 0`）；已缴税额缺失（`none`）返回 `none`。具体算例：成交价 2,000,000 元房屋在 3% 与 5% 税率下应纳税 60,000 元与 100,000 元；登记前合同被解除可全额退还 60,000 元，登记后解除则不适用第 12 条退税。

## 建模边界

建模边界：适用税率在 3%–5% 区间内作为省级外置参数，本模块不建模第 3 条第 3 款各省对不同主体、地区、住房类型的差别税率、第 4 条第 2 款成交价格明显偏低时的税务机关核定、第 6 条第 2 款国务院专项减免、第 7 条省级减免审批及第 8 条改变用途补税。
-/

namespace CnLaw.Semantics.DeedTaxRateBand

/-! ## 一、六项法定免税情形与四类登记前合同失效事由（第 6 条、第 12 条） -/

/-- 法定免征契税情形（第 6 条第 1 款）：
“有下列情形之一的，免征契税：”
“（一）国家机关、事业单位、社会团体、军事单位承受土地、房屋权属用于办公、教学、医疗、科研、军事设施；”
“（二）非营利性的学校、医疗机构、社会福利机构承受土地、房屋权属用于办公、教学、医疗、科研、养老、救助；”
“（三）承受荒山、荒地、荒滩土地使用权用于农、林、牧、渔业生产；”
“（四）婚姻关系存续期间夫妻之间变更土地、房屋权属；”
“（五）法定继承人通过继承承受土地、房屋权属；”
“（六）依照法律规定应当予以免税的外国驻华使馆、领事馆和国际组织驻华代表机构承受土地、房屋权属。” -/
inductive DeedExemptionCategory where
  | publicInstitutionFacility
  | nonprofitEducationMedicalWelfare
  | wastelandAgriculture
  | spousalTransferDuringMarriage
  | statutoryInheritance
  | diplomaticMission
  deriving DecidableEq, Repr

/-- 六项法定免税情形对应的法定项号（1 至 6）。 -/
def exemptionNumber : DeedExemptionCategory → Nat
  | .publicInstitutionFacility => 1
  | .nonprofitEducationMedicalWelfare => 2
  | .wastelandAgriculture => 3
  | .spousalTransferDuringMarriage => 4
  | .statutoryInheritance => 5
  | .diplomaticMission => 6

/-- 第 6 条第 1 款明文列举的全部六项法定免税情形清单。 -/
def allExemptions : List DeedExemptionCategory :=
  [ .publicInstitutionFacility
  , .nonprofitEducationMedicalWelfare
  , .wastelandAgriculture
  , .spousalTransferDuringMarriage
  , .statutoryInheritance
  , .diplomaticMission
  ]

/-- 定理 1（第 6 条）：六项法定免征契税情形总数恒为 6，且法定项号依次覆盖 1 至 6。 -/
theorem art6_six_exempt_categories_conserved :
    allExemptions.length = 6 ∧
      allExemptions.map exemptionNumber = [1, 2, 3, 4, 5, 6] := by
  decide

/-- 定理 2（第 6 条）：六项法定免征契税情形的项号彼此互斥（单射）。 -/
theorem art6_exempt_category_number_injective (a b : DeedExemptionCategory)
    (h : exemptionNumber a = exemptionNumber b) : a = b := by
  cases a <;> cases b <;> simp [exemptionNumber] at h <;> rfl

/-- 权属登记前合同失效退税的四类法定事由（第 12 条）：
“在依法办理土地、房屋权属登记前，权属转移合同、权属转移合同性质凭证不生效、无效、被撤销或者被解除的，纳税人可以向税务机关申请退还已缴纳的税款，税务机关应当依法办理。” -/
inductive ContractInvalidationGround where
  | notEffective
  | voidContract
  | revoked
  | rescinded
  deriving DecidableEq, Repr

/-- 四类合同失效事由编号（1 至 4）。 -/
def invalidationGroundNumber : ContractInvalidationGround → Nat
  | .notEffective => 1
  | .voidContract => 2
  | .revoked => 3
  | .rescinded => 4

/-- 第 12 条明文列举的全部四类合同失效事由清单。 -/
def allInvalidationGrounds : List ContractInvalidationGround :=
  [.notEffective, .voidContract, .revoked, .rescinded]

/-- 定理 3（第 12 条）：登记前合同失效退税的四类法定事由总数恒为 4，编号覆盖 1 至 4。 -/
theorem art12_four_invalidation_grounds_conserved :
    allInvalidationGrounds.length = 4 ∧
      allInvalidationGrounds.map invalidationGroundNumber = [1, 2, 3, 4] := by
  decide

/-! ## 二、幅度税率与三类计税依据（第 3 条、第 4 条、第 5 条、第 6 条） -/

/-- 省级适用税率（万分率）法定幅度校验（第 3 条第 1 款）：
“契税税率为百分之三至百分之五。” -/
def isValidRateBps (rateBps : Nat) : Bool :=
  300 ≤ rateBps && rateBps ≤ 500

/-- 互换价格差额（分，第 4 条第 1 款第 2 项）：
“（二）土地使用权互换、房屋互换，为所互换的土地使用权、房屋价格的差额；” -/
def exchangePriceDiff (priceAFen priceBFen : Nat) : Nat :=
  if priceAFen ≥ priceBFen then priceAFen - priceBFen else priceBFen - priceAFen

/-- 三类计税依据输入（第 4 条第 1 款）：
“契税的计税依据：”
“（一）土地使用权出让、出售，房屋买卖，为土地、房屋权属转移合同确定的成交价格，包括应交付的货币以及实物、其他经济利益对应的价款；”
“（三）土地使用权赠与、房屋赠与以及其他没有价格的转移土地、房屋权属行为，为税务机关参照土地使用权出售、房屋买卖的市场价格依法核定的价格。” -/
inductive DeedBasisInput where
  | sale (moneyFen inKindFen otherBenefitFen : Nat)
  | exchange (priceAFen priceBFen : Nat)
  | giftOrUnpriced (assessedPriceFen : Option Nat)
  deriving DecidableEq, Repr

/-- 由交易类型确定计税依据（分，第 4 条）。赠与等无价格行为尚未核定价格（`none`）时返回 `none`。 -/
def deedTaxBaseFen : DeedBasisInput → Option Nat
  | .sale m k o => some (m + k + o)
  | .exchange a b => some (exchangePriceDiff a b)
  | .giftOrUnpriced assessed => assessed

/-- 契税应纳税额（以 `1/10000` 分计，零舍入，第 5 条）：
“契税的应纳税额按照计税依据乘以具体适用税率计算。” -/
def computeDeedTaxTenThousandthFen (taxBaseFen rateBps : Nat) : Nat :=
  taxBaseFen * rateBps

/-- 契税申报评估输入（第 3 条至第 6 条）。 -/
structure DeedTaxInput where
  basis : DeedBasisInput
  rateBps : Nat
  exemption : Option DeedExemptionCategory
  deriving DecidableEq, Repr

/-- 统一契税应纳税额核算（以 `1/10000` 分计，零舍入）。
省级税率越出 3%–5% 幅度返回 `none`；符合第 6 条免税情形返回 `some 0`；计税依据缺失返回 `none`。 -/
def evalDeedTaxTenThousandthFen (inp : DeedTaxInput) : Option Nat :=
  if !isValidRateBps inp.rateBps then
    none
  else
    match inp.exemption with
    | some _ => some 0
    | none =>
      match deedTaxBaseFen inp.basis with
      | none => none
      | some base => some (computeDeedTaxTenThousandthFen base inp.rateBps)

/-- 定理 4（第 3 条）：省级适用税率（万分率）合法当且仅当位于 300（3%）至 500（5%）闭区间内。 -/
theorem art3_valid_rate_band_iff (rateBps : Nat) :
    isValidRateBps rateBps = true ↔ (300 ≤ rateBps ∧ rateBps ≤ 500) := by
  simp [isValidRateBps]

/-- 定理 5（第 3 条）：适用税率低于 3%（300）或高于 5%（500）时，契税核算返回 `none`。 -/
theorem art3_invalid_rate_returns_none (basis : DeedBasisInput) (rateBps : Nat)
    (ex : Option DeedExemptionCategory) (h : rateBps < 300 ∨ rateBps > 500) :
    evalDeedTaxTenThousandthFen { basis := basis, rateBps := rateBps, exemption := ex } = none := by
  simp only [evalDeedTaxTenThousandthFen, isValidRateBps]
  have hf : (decide (300 ≤ rateBps) && decide (rateBps ≤ 500)) = false := by
    cases h with
    | inl hlt =>
      have h1 : decide (300 ≤ rateBps) = false := decide_eq_false (by omega)
      simp [h1]
    | inr hgt =>
      have h2 : decide (rateBps ≤ 500) = false := decide_eq_false (by omega)
      simp [h2]
  simp [hf]

/-- 定理 6（第 4 条第 1 项）：土地使用权出让、出售及房屋买卖的计税依据等于货币、实物与其他经济利益三项价款之和。 -/
theorem art4_sale_base_conserved (m k o : Nat) :
    deedTaxBaseFen (.sale m k o) = some (m + k + o) := by
  rfl

/-- 定理 7（第 4 条第 2 项）：土地使用权或房屋互换的价格差额满足对称性。 -/
theorem art4_exchange_diff_symmetric (a b : Nat) :
    exchangePriceDiff a b = exchangePriceDiff b a := by
  unfold exchangePriceDiff
  repeat' (split <;> try omega)

/-- 定理 8（第 4 条第 2 项、第 5 条）：等值互换时价格差额为 0，合法税率下非免税应纳税额恒为 `some 0`。 -/
theorem art4_exchange_equal_price_zero_base (p rateBps : Nat)
    (hr : isValidRateBps rateBps = true) :
    deedTaxBaseFen (.exchange p p) = some 0 ∧
      evalDeedTaxTenThousandthFen
        { basis := .exchange p p, rateBps := rateBps, exemption := none } = some 0 := by
  constructor
  · simp [deedTaxBaseFen, exchangePriceDiff]
  · simp [evalDeedTaxTenThousandthFen, hr, deedTaxBaseFen, exchangePriceDiff,
          computeDeedTaxTenThousandthFen]

/-- 定理 9（第 4 条第 3 项）：赠与及其他无价格权属转移尚未经税务机关核定价格（`none`）时，非免税核算返回 `none`。 -/
theorem art4_missing_assessed_price_returns_none (rateBps : Nat) :
    evalDeedTaxTenThousandthFen
      { basis := .giftOrUnpriced none, rateBps := rateBps, exemption := none } = none := by
  unfold evalDeedTaxTenThousandthFen
  cases isValidRateBps rateBps <;> rfl

/-- 定理 10（第 3 条、第 5 条）：在 3% 至 5% 法定税率幅度内，应纳税额（`1/10000` 分）恒落于 `300 × 计税依据` 与 `500 × 计税依据` 之间。 -/
theorem art5_tax_within_three_to_five_percent_band (base rateBps : Nat)
    (hr : isValidRateBps rateBps = true) :
    300 * base ≤ computeDeedTaxTenThousandthFen base rateBps ∧
      computeDeedTaxTenThousandthFen base rateBps ≤ 500 * base := by
  have hbounds : 300 ≤ rateBps ∧ rateBps ≤ 500 := (art3_valid_rate_band_iff rateBps).mp hr
  unfold computeDeedTaxTenThousandthFen
  constructor
  · calc
      300 * base = base * 300 := Nat.mul_comm 300 base
      _ ≤ base * rateBps := Nat.mul_le_mul_left base hbounds.1
  · calc
      base * rateBps ≤ base * 500 := Nat.mul_le_mul_left base hbounds.2
      _ = 500 * base := Nat.mul_comm base 500

/-- 定理 11（第 5 条）：契税应纳税额随计税依据及具体适用税率均单调不减。 -/
theorem art5_tax_monotone_in_base_and_rate (b1 b2 r1 r2 : Nat)
    (hb : b1 ≤ b2) (hr : r1 ≤ r2) :
    computeDeedTaxTenThousandthFen b1 r1 ≤ computeDeedTaxTenThousandthFen b2 r2 := by
  unfold computeDeedTaxTenThousandthFen
  exact Nat.mul_le_mul hb hr

/-- 定理 12（第 6 条）：符合第 6 条六项法定免税情形之一且税率参数合法的，应纳税额恒为 `some 0`。 -/
theorem art6_statutory_exempt_zero_tax (basis : DeedBasisInput) (rateBps : Nat)
    (cat : DeedExemptionCategory) (hr : isValidRateBps rateBps = true) :
    evalDeedTaxTenThousandthFen
      { basis := basis, rateBps := rateBps, exemption := some cat } = some 0 := by
  simp [evalDeedTaxTenThousandthFen, hr]

/-! ## 三、依法办理权属登记前合同失效申请退税（第 12 条） -/

/-- 登记前退税申请输入（第 12 条）。
`paidTaxFen` 为 `Option Nat`，缺失时返回 `none` 不静默归零。 -/
structure RefundClaimInput where
  ownershipRegistered : Bool
  invalidationGround : Option ContractInvalidationGround
  paidTaxFen : Option Nat
  deriving DecidableEq, Repr

/-- 第 12 条可申请退还税额（分）：
未办理权属登记且存在四类合同失效事由之一的，全额退还已缴税款；已办理登记或无失效事由的不触发第 12 条退税（返回 `some 0`）；已缴税额缺失返回 `none`。 -/
def evalPreRegistrationRefundFen (inp : RefundClaimInput) : Option Nat :=
  match inp.paidTaxFen with
  | none => none
  | some paid =>
    if !inp.ownershipRegistered then
      match inp.invalidationGround with
      | some _ => some paid
      | none => some 0
    else
      some 0

/-- 定理 13（第 12 条）：在依法办理权属登记前，合同不生效、无效、被撤销或者被解除的，纳税人可申请退还全部已缴税款。 -/
theorem art12_refund_before_registration_full (g : ContractInvalidationGround) (paid : Nat) :
    evalPreRegistrationRefundFen
      { ownershipRegistered := false, invalidationGround := some g, paidTaxFen := some paid } =
      some paid := by
  rfl

/-- 定理 14（第 12 条）：已办理权属登记或者合同不存在失效事由的，不触发第 12 条退税（返回 `some 0`）；已缴税额缺失时返回 `none`。 -/
theorem art12_no_refund_after_registration_or_valid_contract
    (g : Option ContractInvalidationGround) (reg : Bool) (paid : Nat) :
    evalPreRegistrationRefundFen
      { ownershipRegistered := true, invalidationGround := g, paidTaxFen := some paid } = some 0 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := reg, invalidationGround := none, paidTaxFen := some paid } = some 0 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := reg, invalidationGround := g, paidTaxFen := none } = none := by
  refine ⟨rfl, ?_, rfl⟩
  cases reg <;> rfl

/-! ## 四、具体算例核验（第 3 条至第 6 条、第 12 条） -/

/-- 定理 15（第 3 条至第 6 条具体算例）：
- 房屋买卖成交价 2,000,000 元（200,000,000 分）：3%（300）税额 60,000 元，5%（500）税额 100,000 元，2.99%（299）与 5.01%（501）越界均返回 `none`；
- 房屋互换 3,000,000 元与 2,200,000 元按差额 800,000 元适用 3% 应纳税 24,000 元；等值互换 2,000,000 元税额为 0；
- 赠与未核定价格返回 `none`；夫妻变更与法定继承免征返回 `some 0`。 -/
theorem art3_art4_art5_art6_tax_concrete :
    evalDeedTaxTenThousandthFen
      { basis := .sale 200000000 0 0, rateBps := 300, exemption := none } = some 60000000000 ∧
    evalDeedTaxTenThousandthFen
      { basis := .sale 200000000 0 0, rateBps := 500, exemption := none } = some 100000000000 ∧
    evalDeedTaxTenThousandthFen
      { basis := .sale 200000000 0 0, rateBps := 299, exemption := none } = none ∧
    evalDeedTaxTenThousandthFen
      { basis := .sale 200000000 0 0, rateBps := 501, exemption := none } = none ∧
    evalDeedTaxTenThousandthFen
      { basis := .exchange 300000000 220000000, rateBps := 300, exemption := none } = some 24000000000 ∧
    evalDeedTaxTenThousandthFen
      { basis := .exchange 200000000 200000000, rateBps := 400, exemption := none } = some 0 ∧
    evalDeedTaxTenThousandthFen
      { basis := .giftOrUnpriced none, rateBps := 300, exemption := none } = none ∧
    evalDeedTaxTenThousandthFen
      { basis := .sale 200000000 0 0, rateBps := 300, exemption := some .spousalTransferDuringMarriage } = some 0 ∧
    evalDeedTaxTenThousandthFen
      { basis := .sale 200000000 0 0, rateBps := 500, exemption := some .statutoryInheritance } = some 0 := by
  decide

/-- 定理 16（第 12 条退税具体算例）：
已缴契税 60,000 元（6,000,000 分）：
- 登记前合同无效、被撤销、被解除或不生效均全额退还 60,000 元；
- 已办理权属登记后合同被解除返回 `some 0`；
- 合同有效（无失效事由）返回 `some 0`；
- 已缴税额缺失（`none`）返回 `none`。 -/
theorem art12_refund_concrete :
    evalPreRegistrationRefundFen
      { ownershipRegistered := false, invalidationGround := some .voidContract, paidTaxFen := some 6000000 } = some 6000000 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := false, invalidationGround := some .revoked, paidTaxFen := some 6000000 } = some 6000000 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := false, invalidationGround := some .rescinded, paidTaxFen := some 6000000 } = some 6000000 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := false, invalidationGround := some .notEffective, paidTaxFen := some 6000000 } = some 6000000 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := true, invalidationGround := some .rescinded, paidTaxFen := some 6000000 } = some 0 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := false, invalidationGround := none, paidTaxFen := some 6000000 } = some 0 ∧
    evalPreRegistrationRefundFen
      { ownershipRegistered := false, invalidationGround := some .rescinded, paidTaxFen := none } = none := by
  decide

/-- 演示输出摘要，供 `Main.lean` 汇总打印。 -/
def demoOutput : String :=
  "DeedTaxRateBand: 3%-5% rate band, 3 tax bases, 6 statutory exemptions, and pre-registration refund verified (16 theorems)."

end CnLaw.Semantics.DeedTaxRateBand
