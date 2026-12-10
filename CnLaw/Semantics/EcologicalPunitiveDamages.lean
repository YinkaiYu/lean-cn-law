import Init.Omega

/-!
# 生态环境侵权惩罚性赔偿：基数、二倍上限与责任顺位

本模块对《最高人民法院关于审理生态环境侵权纠纷案件适用惩罚性赔偿的解释》
（法释〔2026〕16号修改决定）第 8、9、10、11 条中可确定的部分作整数语义建模，
金额统一以**分**表示（`1 元 = 100 分`），不做任何浮点或取整近似。

覆盖范围：

1. **第8条基数**：惩罚性赔偿金的计算基数为“人身损害赔偿金 + 财产损失数额”。
2. **第9条二倍上限**：惩罚性赔偿金一般不超过基数的二倍。此处只把“不超过二倍”
   作为可核验的原则性上限；条文中的“一般”意味着存在外部裁量例外，本模块
   不自动放宽上限，也不推断任何具体例外。
3. **第9条第2款**：同一行为已受行政罚款或刑事罚金，不因此免除惩罚性赔偿；
   但在确定数额时可以综合考虑。模型只表达“不免除”与“可考虑”，不虚构折抵公式。
4. **第10条责任顺位**：财产不足以支付时，先承担民事责任，后承担行政、刑事责任；
   民事责任内部，先承担惩罚性赔偿以外的其他民事责任，惩罚性赔偿最后受偿。
5. **第11条公益诉讼基数**：机关或组织作为被侵权人代表时，基数为
   “服务功能丧失损失 + 生态环境功能永久性损害损失”，仍适用二倍上限。
6. 防御入口、零基数边界与单调性。

明确**未建模**：责任是否成立（违法性、故意、严重后果）、具体数额认定、
“财产”的范围与查明、执行程序、破产分配、行政机关与刑事司法机关内部的
罚款/罚金分配，以及任何需要法官个案裁量的事项。第8条第2款所称人身损害赔偿金、
财产损失数额应依《民法典》第1179条、第1184条确定；本模块把两项金额作为外部
法律判断与事实输入，不内化该判断，也不处理“法律另有规定的，依照其规定”的特别法优先。
条文中的原则性措辞（“一般”“可以”“综合考虑”）不被模型改写成确定性算术规则。

本模块验证现行规则的实现边界，不主张相关条款存在立法漏洞。
-/

namespace CnLaw.Semantics.EcologicalPunitiveDamages

/-! ## 一、第8条：惩罚性赔偿金的计算基数 -/

/--
第8条第1款：以环境污染、生态破坏造成的人身损害赔偿金与财产损失数额之和
作为惩罚性赔偿金的计算基数（单位：分）。
-/
def baseFen (personalInjuryFen propertyLossFen : Nat) : Nat :=
  personalInjuryFen + propertyLossFen

/-- 基数对两个分项的加法顺序不敏感。 -/
theorem baseFen_comm (personalInjuryFen propertyLossFen : Nat) :
    baseFen personalInjuryFen propertyLossFen = baseFen propertyLossFen personalInjuryFen := by
  unfold baseFen
  omega

/-- 多个分项合并计算时结合方式不影响基数。 -/
theorem baseFen_assoc (a b c : Nat) :
    baseFen (baseFen a b) c = baseFen a (baseFen b c) := by
  unfold baseFen
  omega

/-- 任一分项增加不会减少基数。 -/
theorem baseFen_monotone (a₁ a₂ b₁ b₂ : Nat) (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    baseFen a₁ b₁ ≤ baseFen a₂ b₂ := by
  unfold baseFen
  omega

/-- 每个分项都不超过其合计基数。 -/
theorem baseFen_component_le (personalInjuryFen propertyLossFen : Nat) :
    personalInjuryFen ≤ baseFen personalInjuryFen propertyLossFen ∧
    propertyLossFen ≤ baseFen personalInjuryFen propertyLossFen := by
  unfold baseFen
  omega

/-- 基数为零当且仅当两个分项均为零。 -/
theorem baseFen_eq_zero_iff (personalInjuryFen propertyLossFen : Nat) :
    baseFen personalInjuryFen propertyLossFen = 0 ↔
      personalInjuryFen = 0 ∧ propertyLossFen = 0 := by
  constructor
  · intro h
    unfold baseFen at h
    omega
  · rintro ⟨rfl, rfl⟩
    simp [baseFen]

/-! ## 二、第9条：二倍上限与“一般”措辞 -/

/-- 第9条第1款的原则性上限：惩罚性赔偿金一般不超过基数的二倍（单位：分）。 -/
def punitiveCapFen (baseFen : Nat) : Nat :=
  2 * baseFen

/-- 基数越大，二倍上限越高。 -/
theorem punitiveCapFen_monotone (a b : Nat) (h : a ≤ b) :
    punitiveCapFen a ≤ punitiveCapFen b := by
  unfold punitiveCapFen
  omega

/-- 判断拟定的惩罚性赔偿金是否落在二倍上限之内。 -/
def punitiveWithinCapFen (punitiveFen baseFen : Nat) : Bool :=
  decide (punitiveFen ≤ punitiveCapFen baseFen)

/-- 布尔判定与算术不等式等价。 -/
theorem punitiveWithinCapFen_iff (punitiveFen baseFen : Nat) :
    punitiveWithinCapFen punitiveFen baseFen = true ↔ punitiveFen ≤ punitiveCapFen baseFen := by
  unfold punitiveWithinCapFen
  simp

/-- 恰好等于基数二倍的数额仍在上限之内（边界可取）。 -/
theorem punitiveWithinCapFen_at_cap (baseFen : Nat) :
    punitiveWithinCapFen (2 * baseFen) baseFen = true := by
  unfold punitiveWithinCapFen punitiveCapFen
  simp

/-- 比基数二倍多一分的数额即超出上限（边界之外）。 -/
theorem punitiveWithinCapFen_one_fen_over (baseFen : Nat) :
    punitiveWithinCapFen (2 * baseFen + 1) baseFen = false := by
  unfold punitiveWithinCapFen punitiveCapFen
  simp only [decide_eq_false_iff_not]
  omega

/-! ## 三、第9条第2款：罚款、罚金与惩罚性赔偿的关系 -/

/--
同一行为已受行政罚款或刑事罚金的状态。四种取值覆盖“无”“仅罚款”“仅罚金”
与“两者兼有”；不区分罚款、罚金的数额、作出机关与生效时间。
-/
inductive FineOrPenaltyStatus where
  | none
  | administrativeFine
  | criminalFine
  | administrativeAndCriminal
  deriving DecidableEq, Repr

/--
第9条第2款前半句：已受罚款或罚金不产生“免除惩罚性赔偿责任”的效果。
本函数恒为 `false`，即模型不认可任何免除；责任是否成立仍由外部要件判断。
-/
def excusedByPriorFineOrPenalty (_status : FineOrPenaltyStatus) : Bool :=
  false

/-- 任何罚款、罚金状态都不导致惩罚性赔偿责任的免除。 -/
theorem prior_fine_or_penalty_does_not_excuse (status : FineOrPenaltyStatus) :
    excusedByPriorFineOrPenalty status = false := rfl

/--
第9条第2款后半句的“可考虑”入口：存在罚款或罚金时，法院可以将其纳入
确定惩罚性赔偿金数额时的综合考量。此门只表示“可以进入裁量”，
不表示自动折抵、按比例调减或任何具体计算公式。
-/
def considerationGate (status : FineOrPenaltyStatus) : Bool :=
  match status with
  | .none => false
  | .administrativeFine => true
  | .criminalFine => true
  | .administrativeAndCriminal => true

/-- 只有在存在罚款或罚金时才开启综合考量入口。 -/
theorem considerationGate_iff (status : FineOrPenaltyStatus) :
    considerationGate status = true ↔ status ≠ .none := by
  cases status <;> simp [considerationGate]

/-- 不存在罚款或罚金时，综合考量入口关闭。 -/
theorem considerationGate_none (status : FineOrPenaltyStatus) :
    considerationGate status = false ↔ status = .none := by
  cases status <;> simp [considerationGate]

/-- 已受罚款或罚金不改变第9条的法定二倍上限。 -/
def punitiveCapAfterPriorPenalty (_status : FineOrPenaltyStatus) (baseFen : Nat) : Nat :=
  punitiveCapFen baseFen

/-- 罚款、罚金状态与二倍上限无关。 -/
theorem prior_penalty_does_not_change_cap (status : FineOrPenaltyStatus) (baseFen : Nat) :
    punitiveCapAfterPriorPenalty status baseFen = punitiveCapFen baseFen := rfl

/-- 罚款、罚金状态不改变二倍上限这一数额边界；具体数额仍可在上限内综合考量。 -/
theorem prior_penalty_does_not_change_cap_boundary (status : FineOrPenaltyStatus)
    (punitiveFen baseFen : Nat) :
    punitiveFen ≤ punitiveCapAfterPriorPenalty status baseFen ↔
      punitiveFen ≤ punitiveCapFen baseFen := Iff.rfl

/-! ## 四、第10条：民事责任、行政责任与刑事责任的责任顺位 -/

/-- 同一行为可能引发的四类金钱责任（单位：分）。 -/
structure LiabilityClaims where
  /-- 惩罚性赔偿以外的民事责任。第10条第2款原文为“惩罚性赔偿以外的其他责任”；
      结合第1款语境，本模型将其解释为其他民事责任。 -/
  nonPunitiveCivilFen : Nat
  /-- 惩罚性赔偿。 -/
  punitiveCivilFen : Nat
  /-- 行政罚款。 -/
  administrativeFen : Nat
  /-- 刑事罚金。 -/
  criminalFen : Nat
  deriving DecidableEq, Repr

def LiabilityClaims.civilFen (c : LiabilityClaims) : Nat :=
  c.nonPunitiveCivilFen + c.punitiveCivilFen

def LiabilityClaims.publicFen (c : LiabilityClaims) : Nat :=
  c.administrativeFen + c.criminalFen

def LiabilityClaims.totalFen (c : LiabilityClaims) : Nat :=
  c.civilFen + c.publicFen

/-- 上述四类金钱责任的实际受偿（单位：分）。 -/
structure LiabilityDistribution where
  nonPunitiveCivilFen : Nat
  punitiveCivilFen : Nat
  administrativeFen : Nat
  criminalFen : Nat
  deriving DecidableEq, Repr

def LiabilityDistribution.civilFen (d : LiabilityDistribution) : Nat :=
  d.nonPunitiveCivilFen + d.punitiveCivilFen

def LiabilityDistribution.publicFen (d : LiabilityDistribution) : Nat :=
  d.administrativeFen + d.criminalFen

def LiabilityDistribution.totalFen (d : LiabilityDistribution) : Nat :=
  d.civilFen + d.publicFen

/--
第10条的财产不足分配瀑布：

1. 先支付**惩罚性赔偿以外的民事责任**（第10条第2款）；
2. 再支付**惩罚性赔偿**（第10条第2款“惩罚性赔偿最后受偿”）；
3. 民事责任全部满足后，才轮到行政罚款与刑事罚金（第10条第1款）。

行政责任与刑事责任之间，条文未规定彼此顺位。此处“先罚款、后罚金”
只是记账占位，不构成法律结论；`allocateArt10_public_order_irrelevant`
证明民事部分与公法责任受偿总额不依赖这一占位顺序。

本函数只做已确定数额之间的分配，不判断责任是否成立、数额如何认定、
“财产”范围如何查明，也不模拟执行程序或破产分配。
-/
def allocateArt10 (assetsFen : Nat) (c : LiabilityClaims) : LiabilityDistribution :=
  let pNon := min assetsFen c.nonPunitiveCivilFen
  let r1 := assetsFen - pNon
  let pPun := min r1 c.punitiveCivilFen
  let r2 := r1 - pPun
  let pAdmin := min r2 c.administrativeFen
  let r3 := r2 - pAdmin
  let pCrim := min r3 c.criminalFen
  { nonPunitiveCivilFen := pNon
    punitiveCivilFen := pPun
    administrativeFen := pAdmin
    criminalFen := pCrim }

/-- 分配守恒：受偿总额恰为“可供支付财产”与“责任总额”的较小者。 -/
theorem allocateArt10_totalFen (assetsFen : Nat) (c : LiabilityClaims) :
    (allocateArt10 assetsFen c).totalFen = min assetsFen c.totalFen := by
  simp only [allocateArt10, LiabilityDistribution.totalFen, LiabilityDistribution.civilFen,
    LiabilityDistribution.publicFen, LiabilityClaims.totalFen, LiabilityClaims.civilFen,
    LiabilityClaims.publicFen]
  omega

/-- 任何一项责任的受偿额都不超过其应承担数额。 -/
theorem allocateArt10_no_overpayment (assetsFen : Nat) (c : LiabilityClaims) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen ≤ c.nonPunitiveCivilFen ∧
    (allocateArt10 assetsFen c).punitiveCivilFen ≤ c.punitiveCivilFen ∧
    (allocateArt10 assetsFen c).administrativeFen ≤ c.administrativeFen ∧
    (allocateArt10 assetsFen c).criminalFen ≤ c.criminalFen := by
  simp only [allocateArt10]
  omega

/--
第10条第2款：惩罚性赔偿只要受偿一分钱，惩罚性赔偿以外的民事责任必已全额清偿，
即惩罚性赔偿不先于其他民事责任。
-/
theorem allocateArt10_nonpunitive_before_punitive (assetsFen : Nat) (c : LiabilityClaims)
    (h : 0 < (allocateArt10 assetsFen c).punitiveCivilFen) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen = c.nonPunitiveCivilFen := by
  simp only [allocateArt10] at h ⊢
  omega

/--
第10条第1款、第2款合并：行政罚款或刑事罚金只要受偿一分钱，民事责任
（含惩罚性赔偿）必已全额清偿，即公法责任不先于民事责任。
-/
theorem allocateArt10_punitive_before_public (assetsFen : Nat) (c : LiabilityClaims)
    (h : 0 < (allocateArt10 assetsFen c).administrativeFen +
              (allocateArt10 assetsFen c).criminalFen) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen = c.nonPunitiveCivilFen ∧
    (allocateArt10 assetsFen c).punitiveCivilFen = c.punitiveCivilFen := by
  simp only [allocateArt10] at h ⊢
  omega

/-- 行政罚款受偿为正时，民事责任总额必已全额清偿。 -/
theorem allocateArt10_administrative_not_before_civil (assetsFen : Nat) (c : LiabilityClaims)
    (h : 0 < (allocateArt10 assetsFen c).administrativeFen) :
    (allocateArt10 assetsFen c).civilFen = c.civilFen := by
  simp only [allocateArt10, LiabilityDistribution.civilFen, LiabilityClaims.civilFen] at h ⊢
  omega

/-- 刑事罚金受偿为正时，民事责任总额必已全额清偿。 -/
theorem allocateArt10_criminal_not_before_civil (assetsFen : Nat) (c : LiabilityClaims)
    (h : 0 < (allocateArt10 assetsFen c).criminalFen) :
    (allocateArt10 assetsFen c).civilFen = c.civilFen := by
  simp only [allocateArt10, LiabilityDistribution.civilFen, LiabilityClaims.civilFen] at h ⊢
  omega

/-- 财产恰好等于惩罚性赔偿以外的民事责任时，全部用于该项，惩罚性赔偿与公法责任均为零。 -/
theorem allocateArt10_exact_nonpunitive (c : LiabilityClaims) :
    let d := allocateArt10 c.nonPunitiveCivilFen c
    d.nonPunitiveCivilFen = c.nonPunitiveCivilFen ∧
    d.punitiveCivilFen = 0 ∧
    d.administrativeFen = 0 ∧
    d.criminalFen = 0 := by
  simp only [allocateArt10]
  omega

/-- 财产比惩罚性赔偿以外的民事责任少一分时，仍全部用于该项，后续责任均为零。 -/
theorem allocateArt10_short_by_one (c : LiabilityClaims) :
    let d := allocateArt10 (c.nonPunitiveCivilFen - 1) c
    d.nonPunitiveCivilFen = c.nonPunitiveCivilFen - 1 ∧
    d.punitiveCivilFen = 0 ∧
    d.administrativeFen = 0 ∧
    d.criminalFen = 0 := by
  simp only [allocateArt10]
  omega

/-- 惩罚性赔偿为零时，非惩罚性民事责任仍然先于行政、刑事责任受偿。 -/
theorem allocateArt10_punitive_zero (assetsFen : Nat) (c : LiabilityClaims)
    (h : c.punitiveCivilFen = 0) :
    (allocateArt10 assetsFen c).punitiveCivilFen = 0 ∧
    (0 < (allocateArt10 assetsFen c).administrativeFen +
          (allocateArt10 assetsFen c).criminalFen →
      (allocateArt10 assetsFen c).nonPunitiveCivilFen = c.nonPunitiveCivilFen) := by
  constructor
  · simp only [allocateArt10, h]
    omega
  · intro hp
    simp only [allocateArt10, h] at hp ⊢
    omega

/-- 交换行政罚款与刑事罚金的应承担数额（不改变民事责任）。 -/
def LiabilityClaims.swapPublic (c : LiabilityClaims) : LiabilityClaims :=
  { nonPunitiveCivilFen := c.nonPunitiveCivilFen
    punitiveCivilFen := c.punitiveCivilFen
    administrativeFen := c.criminalFen
    criminalFen := c.administrativeFen }

/--
本解释未规定行政罚款与刑事罚金之间的顺位；交换二者的应承担数额后，
民事部分的受偿额与公法责任的受偿总额都保持不变。外部法可能另有规则，
不在本模块建模范围。
-/
theorem allocateArt10_public_order_irrelevant (assetsFen : Nat) (c : LiabilityClaims) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen =
      (allocateArt10 assetsFen c.swapPublic).nonPunitiveCivilFen ∧
    (allocateArt10 assetsFen c).punitiveCivilFen =
      (allocateArt10 assetsFen c.swapPublic).punitiveCivilFen ∧
    (allocateArt10 assetsFen c).publicFen =
      (allocateArt10 assetsFen c.swapPublic).publicFen := by
  simp [allocateArt10, LiabilityDistribution.publicFen, LiabilityClaims.swapPublic]
  omega

/-- 财产足以覆盖全部责任时，每一类责任均获全额清偿，顺位规则不再产生短缺。 -/
theorem allocateArt10_full_when_sufficient (assetsFen : Nat) (c : LiabilityClaims)
    (h : c.totalFen ≤ assetsFen) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen = c.nonPunitiveCivilFen ∧
    (allocateArt10 assetsFen c).punitiveCivilFen = c.punitiveCivilFen ∧
    (allocateArt10 assetsFen c).administrativeFen = c.administrativeFen ∧
    (allocateArt10 assetsFen c).criminalFen = c.criminalFen := by
  simp only [allocateArt10, LiabilityClaims.totalFen, LiabilityClaims.civilFen,
    LiabilityClaims.publicFen] at h ⊢
  omega

/-- 财产不超过（≤）民事责任总额时，行政罚款与刑事罚金均不得受偿。 -/
theorem allocateArt10_public_unpaid_when_civil_exhausts (assetsFen : Nat) (c : LiabilityClaims)
    (h : assetsFen ≤ c.civilFen) :
    (allocateArt10 assetsFen c).administrativeFen = 0 ∧
    (allocateArt10 assetsFen c).criminalFen = 0 := by
  simp only [allocateArt10, LiabilityClaims.civilFen] at h ⊢
  omega

/-- 具体算例：财产 150 分，非惩罚性民事责任 100 分、惩罚性赔偿 100 分、
    行政罚款 50 分、刑事罚金 50 分；先足额支付 100 分非惩罚性民事责任，
    余 50 分支付惩罚性赔偿，公法责任无受偿。 -/
theorem allocateArt10_concrete_shortfall :
    allocateArt10 150
        { nonPunitiveCivilFen := 100, punitiveCivilFen := 100
          administrativeFen := 50, criminalFen := 50 } =
      { nonPunitiveCivilFen := 100, punitiveCivilFen := 50
        administrativeFen := 0, criminalFen := 0 } := by
  decide

/-! ## 五、第11条：公益诉讼的基数与二倍上限 -/

/--
第11条：国家规定的机关或者法律规定的组织作为被侵权人代表时，以
“生态环境受到损害至修复完成期间服务功能丧失导致的损失”与
“生态环境功能永久性损害造成的损失”之和为计算基数（单位：分）。
-/
def publicInterestBaseFen (serviceFunctionLossFen permanentDamageFen : Nat) : Nat :=
  serviceFunctionLossFen + permanentDamageFen

/-- 公益诉讼基数与第8条普通基数采用相同的加法结构；两项分项的法律含义不同，
    公益诉讼并未沿用第8条的人身损害/财产损失基数。 -/
theorem publicInterestBaseFen_eq_baseFen (serviceFunctionLossFen permanentDamageFen : Nat) :
    publicInterestBaseFen serviceFunctionLossFen permanentDamageFen =
      baseFen serviceFunctionLossFen permanentDamageFen := by
  unfold publicInterestBaseFen baseFen
  rfl

/-- 公益诉讼基数的任一分项增加不会减少基数。 -/
theorem publicInterestBaseFen_monotone (a₁ a₂ b₁ b₂ : Nat)
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    publicInterestBaseFen a₁ b₁ ≤ publicInterestBaseFen a₂ b₂ := by
  unfold publicInterestBaseFen
  omega

/-- 公益诉讼基数的每个分项都不超过其合计基数。 -/
theorem publicInterestBaseFen_component_le (serviceFunctionLossFen permanentDamageFen : Nat) :
    serviceFunctionLossFen ≤
      publicInterestBaseFen serviceFunctionLossFen permanentDamageFen ∧
    permanentDamageFen ≤
      publicInterestBaseFen serviceFunctionLossFen permanentDamageFen := by
  unfold publicInterestBaseFen
  omega

/-- 第11条“参照前述规定”：公益诉讼惩罚性赔偿同样受二倍上限约束。 -/
theorem publicInterest_punitive_le_cap
    (punitiveFen serviceFunctionLossFen permanentDamageFen : Nat) :
    punitiveFen ≤ punitiveCapFen
        (publicInterestBaseFen serviceFunctionLossFen permanentDamageFen) ↔
      punitiveFen ≤ 2 * (serviceFunctionLossFen + permanentDamageFen) := by
  unfold punitiveCapFen publicInterestBaseFen
  rfl

/-- 公益诉讼基数下，恰为二倍可取，二倍加一分即超出。 -/
theorem publicInterest_cap_boundary (serviceFunctionLossFen permanentDamageFen : Nat) :
    punitiveWithinCapFen
        (2 * publicInterestBaseFen serviceFunctionLossFen permanentDamageFen)
        (publicInterestBaseFen serviceFunctionLossFen permanentDamageFen) = true ∧
    punitiveWithinCapFen
        (2 * publicInterestBaseFen serviceFunctionLossFen permanentDamageFen + 1)
        (publicInterestBaseFen serviceFunctionLossFen permanentDamageFen) = false := by
  exact ⟨punitiveWithinCapFen_at_cap _,
    punitiveWithinCapFen_one_fen_over _⟩

/-! ## 六、防御性入口与零基数边界 -/

/--
默认上限校验入口：给定基数分项与拟确定的惩罚性赔偿金，若未超过基数二倍则返回该数额，
否则返回 `none`。第9条使用“一般不超过”，返回 `none` 仅表示超出默认二倍上限、
需要外部例外裁量，**不代表法律禁止**；它不判断责任是否成立。
-/
def punitiveCheckDefaultCap (personalInjuryFen propertyLossFen punitiveFen : Nat) : Option Nat :=
  if punitiveFen ≤ punitiveCapFen (baseFen personalInjuryFen propertyLossFen) then
    some punitiveFen
  else
    none

/-- 返回 `some` 当且仅当拟定额未超过二倍上限。 -/
theorem punitiveCheckDefaultCap_isSome_iff (personalInjuryFen propertyLossFen punitiveFen : Nat) :
    (punitiveCheckDefaultCap personalInjuryFen propertyLossFen punitiveFen).isSome = true ↔
      punitiveFen ≤ punitiveCapFen (baseFen personalInjuryFen propertyLossFen) := by
  unfold punitiveCheckDefaultCap
  by_cases h : punitiveFen ≤ punitiveCapFen (baseFen personalInjuryFen propertyLossFen)
  · simp [h]
  · simp [h]

/-- 返回 `none` 当且仅当拟定额超过默认二倍上限；超出时须由外部判断是否存在“一般”的例外，
    不表示该数额在法律上无效。 -/
theorem punitiveCheckDefaultCap_none_iff (personalInjuryFen propertyLossFen punitiveFen : Nat) :
    punitiveCheckDefaultCap personalInjuryFen propertyLossFen punitiveFen = none ↔
      punitiveCapFen (baseFen personalInjuryFen propertyLossFen) < punitiveFen := by
  unfold punitiveCheckDefaultCap
  by_cases h : punitiveFen ≤ punitiveCapFen (baseFen personalInjuryFen propertyLossFen)
  · have hn : ¬ punitiveCapFen (baseFen personalInjuryFen propertyLossFen) < punitiveFen := by
      omega
    simp [h, hn]
  · have hlt : punitiveCapFen (baseFen personalInjuryFen propertyLossFen) < punitiveFen := by
      omega
    simp [h, hlt]

/-- 基数为零时，任何落在二倍上限内的惩罚性赔偿金只能为零。 -/
theorem punitive_zero_when_base_zero (punitiveFen personalInjuryFen propertyLossFen : Nat)
    (hbase : baseFen personalInjuryFen propertyLossFen = 0)
    (hcap : punitiveFen ≤ punitiveCapFen (baseFen personalInjuryFen propertyLossFen)) :
    punitiveFen = 0 := by
  unfold punitiveCapFen at hcap
  rw [hbase] at hcap
  omega

/-- 基数为零时，防御入口返回零当且仅当拟定额为零。 -/
theorem punitiveCheckDefaultCap_base_zero (personalInjuryFen propertyLossFen punitiveFen : Nat)
    (hbase : baseFen personalInjuryFen propertyLossFen = 0) :
    punitiveCheckDefaultCap personalInjuryFen propertyLossFen punitiveFen = some 0 ↔
      punitiveFen = 0 := by
  unfold punitiveCheckDefaultCap
  rw [hbase]
  unfold punitiveCapFen
  by_cases h : punitiveFen = 0
  · subst h
    simp
  · have hnot : ¬ punitiveFen ≤ 2 * 0 := by omega
    simp [hnot, h]

end CnLaw.Semantics.EcologicalPunitiveDamages
