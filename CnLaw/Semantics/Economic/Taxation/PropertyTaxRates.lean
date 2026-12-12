import Init.Omega

/-!
# CnLaw.Semantics.PropertyTaxRates — 《房产税暂行条例》税率、计税依据与免税房产语义建模与核验

## 版本、外部官本与口径说明

- **外部官本声明**：本模块依据《中华人民共和国房产税暂行条例（2011 修订）》（1986 年 9 月 15 日国务院国发〔1986〕90 号发布，2011 年 1 月 8 日《国务院关于废止和修改部分行政法规的决定》国务院令第 588 号修订，2011-01-08 施行）。经聚法现行有效版本核对，全文暂未收录于仓库 `corpus/`，本模块注释内全部中文引号引文均逐字抄录自随批核对的官本全文 `property_tax_regulation.txt`。
- **计量口径**：统一以分（fen）为货币计量单位（1 元 = 100 分）。为避免中间除法舍入误差，从房产余值与从房产租金收入计算应纳税额统一采用万分之一分（`1/10000` 分，1.2% 对应乘数 120，12% 对应乘数 1200）；从房产原值结合省级减除比例（10% 至 30%）一步精确计算时采用十万分之一分（`1/100000` 分，即原值 × (100 - 减除比例) × 12），并在原值为整元（100 分倍数）时证明其与万分之一分口径零余数精确换算。未知原值或未知租金收入以 `Option Nat` 承载，缺失时不作推定，以 `none` 表示。

## 核心规范与机器核验结论

1. **房产原值一次减除与余值**（第 3 条）：房产税依照房产原值一次减除 10% 至 30% 后的余值计算缴纳，没有房产原值作为依据的由税务机关参考同类房产核定。经证明：法定减除比例范围等价于 `10 ≤ r ∧ r ≤ 30`；已减除部分与余值之和恒等于原值；余值随减除比例单调不增；无房产原值（`none`）或减除比例越出 10%–30% 范围时，不作推定，留待有权机关核定或者当事人另行主张后认定。
2. **从价 1.2% 与从租 12% 精确税率**（第 4 条）：依照房产余值计算缴纳的税率为 1.2%，依照房产租金收入计算缴纳的税率为 12%。经证明：相同计税基数下从租税额恒为从余值税额的 10 倍；在法定 10%–30% 减除范围内，从价税额恒落在原值 0.84%（减除 30%）至 1.08%（减除 10%）之间。具体算例：以原值 10,000,000 元房产为例，减除 10% 时应纳税 108,000 元，减除 30% 时应纳税 84,000 元，减除 9% 或 31% 均因超出法定幅度不作推定，留待有权机关核定或者当事人另行主张后认定；以年租金 500,000 元为例，按 12% 应纳税 60,000 元。
3. **五类法定免税房产**（第 5 条）：国家机关、人民团体、军队自用房产等五类房产免纳房产税。经证明：五类免税情形编号一一对应 1 至 5 且彼此互斥，凡属任一免税类别的房产应纳税额恒为 `some 0`。

## 建模边界

建模边界：减除比例在 10%–30% 区间内作为省级人民政府外置参数，本模块不建模各省、自治区、直辖市具体减除幅度；亦不建模第 3 条第 2 款税务机关参考同类房产核定原值的裁量评估、第 5 条第 5 项财政部个案免税批准及第 6 条纳税确有困难的定期减免审批。
-/

namespace CnLaw.Semantics.PropertyTaxRates

/-! ## 一、五类法定免税房产（第 5 条） -/

/-- 法定免税房产类别（第 5 条）：
“下列房产免纳房产税：”
“一、国家机关、人民团体、军队自用的房产；”
“二、由国家财政部门拨付事业经费的单位自用的房产；”
“三、宗教寺庙、公园、名胜古迹自用的房产；”
“四、个人所有非营业用的房产；”
“五、经财政部批准免税的其他房产。” -/
inductive ExemptCategory where
  | stateOrganOrMilitarySelfUse
  | treasuryFundedPublicInstitutionSelfUse
  | religiousParkHeritageSelfUse
  | individualNonBusiness
  | mofApprovedOther
  deriving DecidableEq, Repr

/-- 免税房产类别对应的法定项号（1 至 5）。 -/
def exemptCategoryNumber : ExemptCategory → Nat
  | .stateOrganOrMilitarySelfUse => 1
  | .treasuryFundedPublicInstitutionSelfUse => 2
  | .religiousParkHeritageSelfUse => 3
  | .individualNonBusiness => 4
  | .mofApprovedOther => 5

/-- 第 5 条明文列举的全部五类免税房产清单。 -/
def allExemptCategories : List ExemptCategory :=
  [ .stateOrganOrMilitarySelfUse
  , .treasuryFundedPublicInstitutionSelfUse
  , .religiousParkHeritageSelfUse
  , .individualNonBusiness
  , .mofApprovedOther
  ]

/-- 定理 1（第 5 条）：五类法定免税房产总数恒为 5，且法定项号依次覆盖 1 至 5。 -/
theorem art5_five_exempt_categories_conserved :
    allExemptCategories.length = 5 ∧
      allExemptCategories.map exemptCategoryNumber = [1, 2, 3, 4, 5] := by
  decide

/-- 定理 2（第 5 条）：五类免税房产的法定项号彼此互斥（单射）。 -/
theorem art5_exempt_category_number_injective (a b : ExemptCategory)
    (h : exemptCategoryNumber a = exemptCategoryNumber b) : a = b := by
  cases a <;> cases b <;> simp [exemptCategoryNumber] at h <;> rfl

/-! ## 二、计税依据与减除比例（第 3 条） -/

/-- 省级减除比例法定范围检验（第 3 条）：
“房产税依照房产原值一次减除10%至30%后的余值计算缴纳。具体减除幅度，由省、自治区、直辖市人民政府规定。” -/
def isValidDeductionPct (deductionPct : Nat) : Bool :=
  10 ≤ deductionPct && deductionPct ≤ 30

/-- 房产余值（以 `1/100` 分计，避免除法舍入，第 3 条）：原值 × (100 - 减除比例)。 -/
def residualHundredthFen (originalValueFen deductionPct : Nat) : Nat :=
  originalValueFen * (100 - deductionPct)

/-- 一次减除金额（以 `1/100` 分计，第 3 条）：原值 × 减除比例。 -/
def deductedHundredthFen (originalValueFen deductionPct : Nat) : Nat :=
  originalValueFen * deductionPct

/-- 定理 3（第 3 条）：省级减除比例合法当且仅当位于 10% 至 30% 闭区间内。 -/
theorem art3_valid_deduction_pct_bounds (r : Nat) :
    isValidDeductionPct r = true ↔ (10 ≤ r ∧ r ≤ 30) := by
  simp [isValidDeductionPct]

/-- 定理 4（第 3 条）：在合法减除比例下，一次减除金额与房产余值之和恒等于房产原值（`1/100` 分口径下恒等）。 -/
theorem art3_residual_plus_deducted_conserved (orig r : Nat) (hr : r ≤ 100) :
    deductedHundredthFen orig r + residualHundredthFen orig r = orig * 100 := by
  unfold deductedHundredthFen residualHundredthFen
  rw [← Nat.mul_add]
  have h100 : r + (100 - r) = 100 := by omega
  rw [h100]

/-- 定理 5（第 3 条）：同一房产原值下，减除比例越高，房产余值越低（单调不增）。 -/
theorem art3_residual_monotone_in_deduction (orig r1 r2 : Nat) (h : r1 ≤ r2) :
    residualHundredthFen orig r2 ≤ residualHundredthFen orig r1 := by
  unfold residualHundredthFen
  exact Nat.mul_le_mul_left orig (by omega)

/-! ## 三、从价 1.2% 与从租 12% 精确计税（第 3 条、第 4 条、第 5 条） -/

/-- 从房产余值计算应纳税额（以 `1/10000` 分计，第 4 条）：
“房产税的税率，依照房产余值计算缴纳的，税率为1.2%；依照房产租金收入计算缴纳的，税率为12%。”
1.2% = 120 / 10000，零舍入。 -/
def taxFromResidualTenThousandthFen (residualFen : Nat) : Nat :=
  residualFen * 120

/-- 从房产租金收入计算应纳税额（以 `1/10000` 分计，第 4 条）：
“房产出租的，以房产租金收入为房产税的计税依据。”
12% = 1200 / 10000，零舍入。 -/
def taxFromRentTenThousandthFen (rentIncomeFen : Nat) : Nat :=
  rentIncomeFen * 1200

/-- 从房产原值结合减除比例一步精确计算应纳税额（以 `1/100000` 分计，零舍入，第 3 条、第 4 条）。 -/
def taxFromOriginalHundredThousandthFen (originalValueFen deductionPct : Nat) : Nat :=
  residualHundredthFen originalValueFen deductionPct * 12

/-- 房产税计征方式（第 3 条、第 4 条）：从价计征（原值 + 省级减除比例）或从租计征（租金收入）。
“没有房产原值作为依据的，由房产所在地税务机关参考同类房产核定。”
未知原值或未知租金收入以 `Option Nat` 承载，不作推定。 -/
inductive TaxBasis where
  | adValorem (originalValueFen : Option Nat) (deductionPct : Nat)
  | rental (rentIncomeFen : Option Nat)
  deriving DecidableEq, Repr

/-- 房产税申报评估输入（第 3 条、第 4 条、第 5 条）。 -/
structure PropertyTaxInput where
  basis : TaxBasis
  exemption : Option ExemptCategory
  deriving DecidableEq, Repr

/-- 统一房产税应纳税额核算（以 `1/100000` 分计，零舍入；缺失原值/租金或减除比例越界时不作推定，留待有权机关核定或者当事人另行主张后认定）。
从租计征换算为 `1/100000` 分即 `10 * taxFromRentTenThousandthFen rent = rent * 12000`。 -/
def evalPropertyTaxHundredThousandthFen (inp : PropertyTaxInput) : Option Nat :=
  match inp.exemption with
  | some _ => some 0
  | none =>
    match inp.basis with
    | .adValorem none _ => none
    | .adValorem (some orig) r =>
      if isValidDeductionPct r then
        some (taxFromOriginalHundredThousandthFen orig r)
      else
        none
    | .rental none => none
    | .rental (some rent) => some (10 * taxFromRentTenThousandthFen rent)

/-- 定理 6（第 3 条第 2 款）：非免税从价计征且缺少房产原值（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art3_missing_original_returns_none (r : Nat) :
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem none r, exemption := none } = none := by
  rfl

/-- 定理 7（第 3 条第 1 款）：非免税从价计征时，减除比例超出 10% 至 30% 范围的不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art3_invalid_deduction_pct_returns_none (orig r : Nat)
    (h : r < 10 ∨ r > 30) :
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem (some orig) r, exemption := none } = none := by
  simp only [evalPropertyTaxHundredThousandthFen, isValidDeductionPct]
  have hf : (decide (10 ≤ r) && decide (r ≤ 30)) = false := by
    cases h with
    | inl hlt =>
      have h1 : decide (10 ≤ r) = false := decide_eq_false (by omega)
      simp [h1]
    | inr hgt =>
      have h2 : decide (r ≤ 30) = false := decide_eq_false (by omega)
      simp [h2]
  simp [hf]

/-- 定理 8（第 3 条第 3 款）：非免税从租计征且缺少租金收入（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art3_missing_rent_returns_none :
    evalPropertyTaxHundredThousandthFen
      { basis := .rental none, exemption := none } = none := by
  rfl

/-- 定理 9（第 4 条）：相同计税基数下，从租计征（12%）应纳税额恒为从余值计征（1.2%）应纳税额的 10 倍。 -/
theorem art4_rent_rate_is_ten_times_residual_rate (baseFen : Nat) :
    taxFromRentTenThousandthFen baseFen = 10 * taxFromResidualTenThousandthFen baseFen := by
  unfold taxFromRentTenThousandthFen taxFromResidualTenThousandthFen
  omega

/-- 定理 10（第 3 条、第 4 条）：法定 10%–30% 减除比例范围内，从价税额恒不超过减除 10% 时的税额（原值的 1.08%）。 -/
theorem art4_from_original_ten_percent_upper_bound (orig r : Nat)
    (hr : isValidDeductionPct r = true) :
    taxFromOriginalHundredThousandthFen orig r ≤ orig * 1080 := by
  have hbounds : 10 ≤ r ∧ r ≤ 30 := (art3_valid_deduction_pct_bounds r).mp hr
  unfold taxFromOriginalHundredThousandthFen residualHundredthFen
  have h1 : orig * (100 - r) ≤ orig * 90 := Nat.mul_le_mul_left orig (by omega)
  have h2 : orig * (100 - r) * 12 ≤ orig * 90 * 12 := Nat.mul_le_mul_right 12 h1
  omega

/-- 定理 11（第 3 条、第 4 条）：法定 10%–30% 减除比例范围内，从价税额恒不低于减除 30% 时的税额（原值的 0.84%）。 -/
theorem art4_from_original_thirty_percent_lower_bound (orig r : Nat)
    (hr : isValidDeductionPct r = true) :
    orig * 840 ≤ taxFromOriginalHundredThousandthFen orig r := by
  have hbounds : 10 ≤ r ∧ r ≤ 30 := (art3_valid_deduction_pct_bounds r).mp hr
  unfold taxFromOriginalHundredThousandthFen residualHundredthFen
  have h1 : orig * 70 ≤ orig * (100 - r) := Nat.mul_le_mul_left orig (by omega)
  have h2 : orig * 70 * 12 ≤ orig * (100 - r) * 12 := Nat.mul_le_mul_right 12 h1
  omega

/-- 定理 12（第 3 条、第 4 条）：原值为整元（100 分倍数）时，一步精确计算的 `1/100000` 分税额精确等于按整数余值计算的 `1/10000` 分税额的 10 倍，零余数。 -/
theorem art4_exact_conversion_for_yuan_original (yuan r : Nat) :
    taxFromOriginalHundredThousandthFen (yuan * 100) r =
      10 * taxFromResidualTenThousandthFen (yuan * (100 - r)) := by
  unfold taxFromOriginalHundredThousandthFen residualHundredthFen taxFromResidualTenThousandthFen
  have h1 : yuan * 100 * (100 - r) * 12 = yuan * (100 - r) * 1200 := by
    calc
      yuan * 100 * (100 - r) * 12
          = (yuan * (100 * (100 - r))) * 12 := by rw [Nat.mul_assoc yuan 100 (100 - r)]
      _   = (yuan * ((100 - r) * 100)) * 12 := by rw [Nat.mul_comm 100 (100 - r)]
      _   = (yuan * (100 - r) * 100) * 12 := by rw [← Nat.mul_assoc yuan (100 - r) 100]
      _   = yuan * (100 - r) * (100 * 12) := by rw [Nat.mul_assoc (yuan * (100 - r)) 100 12]
      _   = yuan * (100 - r) * 1200 := by rfl
  rw [h1]
  omega

/-- 定理 13（第 5 条）：属于第 5 条五类法定免税房产之一的，无论计征方式与金额如何，应纳税额恒为 `some 0`。 -/
theorem art5_exempt_property_zero_tax (basis : TaxBasis) (cat : ExemptCategory) :
    evalPropertyTaxHundredThousandthFen { basis := basis, exemption := some cat } = some 0 := by
  rfl

/-- 定理 14（第 3 条、第 4 条）：从价税额随房产原值单调不减，从租税额随房产租金收入单调不减。 -/
theorem art3_art4_taxable_nonneg_monotone (o1 o2 r rent1 rent2 : Nat)
    (ho : o1 ≤ o2) (hr : rent1 ≤ rent2) :
    taxFromOriginalHundredThousandthFen o1 r ≤ taxFromOriginalHundredThousandthFen o2 r ∧
      taxFromRentTenThousandthFen rent1 ≤ taxFromRentTenThousandthFen rent2 := by
  constructor
  · unfold taxFromOriginalHundredThousandthFen residualHundredthFen
    exact Nat.mul_le_mul_right 12 (Nat.mul_le_mul_right (100 - r) ho)
  · unfold taxFromRentTenThousandthFen
    exact Nat.mul_le_mul_right 1200 hr

/-! ## 四、具体算例核验（第 3 条、第 4 条、第 5 条） -/

/-- 定理 15（第 3 条、第 4 条具体算例）：
原值 10,000,000 元（1,000,000,000 分）的应税房产：
- 减除 10% 时应纳税 108,000 元（1,080,000,000,000 × 1/100000 分）；
- 减除 30% 时应纳税 84,000 元（840,000,000,000 × 1/100000 分）；
- 减除 9% 或 31% 超出法定幅度，均不作推定，留待有权机关核定或者当事人另行主张后认定；
- 年租金收入 500,000 元（50,000,000 分）按 12% 应纳税 60,000 元（600,000,000,000 × 1/100000 分）；
- 无原值与无租金均不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art3_art4_ad_valorem_and_rental_concrete :
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem (some 1000000000) 10, exemption := none } = some 1080000000000 ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem (some 1000000000) 30, exemption := none } = some 840000000000 ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem (some 1000000000) 9, exemption := none } = none ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem (some 1000000000) 31, exemption := none } = none ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .rental (some 50000000), exemption := none } = some 600000000000 ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem none 20, exemption := none } = none ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .rental none, exemption := none } = none := by
  decide

/-- 定理 16（第 4 条、第 5 条具体算例）：
五类法定免税房产应纳税额均为零；同为 100,000 元（10,000,000 分）基数时，
从余值税额为 1,200 元（1,200,000,000 × 1/10000 分），从租税额为 12,000 元（12,000,000,000 × 1/10000 分），
恰好为 10 倍关系。 -/
theorem art5_exemption_and_comparison_concrete :
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem (some 1000000000) 20, exemption := some .stateOrganOrMilitarySelfUse } = some 0 ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .adValorem (some 1000000000) 20, exemption := some .individualNonBusiness } = some 0 ∧
    evalPropertyTaxHundredThousandthFen
      { basis := .rental (some 50000000), exemption := some .mofApprovedOther } = some 0 ∧
    taxFromResidualTenThousandthFen 10000000 = 1200000000 ∧
    taxFromRentTenThousandthFen 10000000 = 12000000000 := by
  decide

/-- 演示输出摘要，供 `Main.lean` 汇总打印。 -/
def demoOutput : String :=
  "PropertyTaxRates: ad-valorem 1.2% (10%-30% deduction), rental 12%, 5 statutory exemptions verified (16 theorems)."

end CnLaw.Semantics.PropertyTaxRates
