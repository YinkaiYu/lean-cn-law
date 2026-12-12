import Init.Omega

/-!
# CnLaw.Semantics.EcologicalPunitiveDamages — 《民法典》第 1232 条与《生态环境侵权惩罚性赔偿解释》语义建模与守恒证明

本模块对《中华人民共和国民法典》（2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行）第一千二百三十二条，
以及《最高人民法院关于审理生态环境侵权纠纷案件适用惩罚性赔偿的解释》（法释〔2026〕16 号修改决定，
2026 年 7 月 27 日发布，2026 年 8 月 15 日生效；原规定自 2022 年 1 月 20 日起施行）中
构成要件、另行起诉限制、私益与公益计算基数、二倍一般上限、行政罚款与刑事罚金不免责规则及财产不足时的清偿顺位
进行形式化建模。
计量口径：统一以分（fen）为货币计量单位（1 元 = 100 分）；未核定金额以 `Option Nat` 表示，不静默归零。

1. **另行起诉不予受理与三项实体要件**（《民法典》第 1232 条，《解释》第 3 条第 2 款、第 4 条）：
   被侵权人在生态环境侵权纠纷案件中未提出惩罚性赔偿请求、诉讼终结后基于同一事实另行起诉的，不予受理；
   主张惩罚性赔偿须同时证明违反法律规定、具有故意、造成严重后果三项要件，缺一不成立。
2. **私益与公益双轨计算基数及未核定保留**（《解释》第 8 条第 1 款、第 11 条）：
   私益纠纷以人身损害赔偿金与财产损失数额之和为计算基数；国家规定的机关或者法律规定的组织提起诉讼的，
   以期间服务功能丧失损失与生态环境功能永久性损害损失之和为计算基数；任一项未核定时保持待核定状态。
3. **二倍一般上限与行政罚款、刑事罚金不免责**（《解释》第 9 条第 1 款、第 2 款）：
   惩罚性赔偿金数额一般不超过计算基数的二倍；因同一行为已被行政机关给予罚款或者被人民法院判处罚金的，
   侵权人主张免除惩罚性赔偿责任不予支持，但确定数额时可以综合考虑。
   具体算例：人身损害 200,000 元、财产损失 300,000 元，计算基数 500,000 元，二倍一般上限为 1,000,000 元——
   1,000,000.00 元处于一般上限内，多出 1 分即 1,000,000.01 元超出一般上限；即便已受行政罚款 200,000 元亦不得免责。
4. **财产不足清偿时的双层顺位瀑布与金额守恒**（《解释》第 10 条第 1 款、第 2 款）：
   侵权人财产不足以支付全部民事责任、行政责任和刑事责任时，优先承担民事责任；
   在民事责任内部，优先承担惩罚性赔偿以外的其他责任，再清偿惩罚性赔偿，最后清偿行政罚款或刑事罚金。
   经证明三段实付额与余款之和恒等于可供执行财产总额，且后顺位获偿时前顺位必已足额。
   具体算例：可供执行财产 800,000 元，其他民事责任 500,000 元、惩罚性赔偿 400,000 元、行政罚款 300,000 元时，
   其他民事责任全额受偿 500,000 元，惩罚性赔偿受偿 300,000 元，行政罚款受偿 0 元；
   财产增至 1,000,000 元时，民事两项全额受偿 900,000 元，行政罚款受偿 100,000 元。

建模边界：本模块不建模生态环境修复费用评估与鉴定事实，不建模《解释》第 5 条法律、法规与规章的规范检索、
第 6 条故意与第 7 条严重后果的个案综合判断、第 9 条二倍一般上限以内的酌定倍数与罚金综合考量幅度，
亦不建模第 12 条海洋生态环境侵权纠纷案件的另行规定——上述裁量事实由审理者认定。
-/

namespace CnLaw.Semantics.EcologicalPunitiveDamages

/-! ## 一、诉讼轨道、构成要件与计算基数（民法典第 1232 条；解释第 3、4、8、11 条） -/

/-- 诉讼轨道（解释第 8 条、第 11 条）：民事主体私益诉讼与国家规定机关或法律规定组织代表诉讼。 -/
inductive ClaimTrack where
  | privateTort
  | publicInterest
  deriving Repr, DecidableEq

/-- 惩罚性赔偿实体与程序要件（民法典第 1232 条；解释第 3 条第 2 款、第 4 条）：
    “侵权人违反法律规定故意污染环境、破坏生态造成严重后果的，被侵权人有权请求相应的惩罚性赔偿。”
    “被侵权人在生态环境侵权纠纷案件中没有提出惩罚性赔偿的诉讼请求，诉讼终结后又基于同一污染环境、破坏生态事实另行起诉请求惩罚性赔偿的，人民法院不予受理。”
    “（一）侵权人污染环境、破坏生态的行为违反法律规定；”
    “（二）侵权人具有污染环境、破坏生态的故意；”
    “（三）侵权人污染环境、破坏生态的行为造成严重后果。” -/
structure PunitiveElements where
  claimedInOriginalSuit : Bool
  violatedLaw : Bool
  actedIntentionally : Bool
  seriousConsequence : Bool
  deriving Repr, DecidableEq

/-- 构成要件综合核验（解释第 3 条第 2 款、第 4 条）：起诉程序合规且三项实体要件全部成立。 -/
def elementsSatisfied (e : PunitiveElements) : Bool :=
  e.claimedInOriginalSuit && e.violatedLaw && e.actedIntentionally && e.seriousConsequence

/-- 计算基数输入（解释第 8 条第 1 款、第 11 条）：各项金额单位为分，未核定时为 `none`。 -/
structure BaseLoss where
  personalInjuryFen : Option Nat
  propertyLossFen : Option Nat
  serviceLossFen : Option Nat
  permanentEcoLossFen : Option Nat
  deriving Repr, DecidableEq

/-- 惩罚性赔偿计算基数（解释第 8 条第 1 款、第 11 条）：
    私益轨道“应当以环境污染、生态破坏造成的人身损害赔偿金、财产损失数额作为计算基数”；
    公益代表轨道“应当以生态环境受到损害至修复完成期间服务功能丧失导致的损失、生态环境功能永久性损害造成的损失数额作为计算基数”。
    任一组成项未核定时返回 `none`，不静默归零。 -/
def calcBaseFen (track : ClaimTrack) (b : BaseLoss) : Option Nat :=
  match track with
  | .privateTort =>
    match b.personalInjuryFen, b.propertyLossFen with
    | some p, some prop => some (p + prop)
    | _, _ => none
  | .publicInterest =>
    match b.serviceLossFen, b.permanentEcoLossFen with
    | some s, some perm => some (s + perm)
    | _, _ => none

/-! ## 二、二倍一般上限与行政罚款、刑事罚金不免责（解释第 9 条） -/

/-- 一般上限数额（解释第 9 条第 1 款）：“但一般不超过人身损害赔偿金、财产损失数额的二倍。” -/
def generalCapFen (baseFen : Nat) : Nat :=
  2 * baseFen

/-- 核验拟定惩罚性赔偿金是否处于二倍一般上限内（解释第 9 条第 1 款）。 -/
def withinGeneralCap (punitiveFen baseFen : Nat) : Bool :=
  decide (punitiveFen ≤ generalCapFen baseFen)

/-- 行政罚款或刑事罚金是否免除惩罚性赔偿责任（解释第 9 条第 2 款）：
    “因同一污染环境、破坏生态行为已经被行政机关给予罚款或者被人民法院判处罚金，侵权人主张免除惩罚性赔偿责任的，人民法院不予支持，但在确定惩罚性赔偿金数额时可以综合考虑。” -/
def adminOrCriminalFineExempts (_hasAdminFine _hasCriminalFine : Bool) : Bool :=
  false

/-- 确定惩罚性赔偿金数额时是否存在可综合考虑的行政罚款或刑事罚金（解释第 9 条第 2 款）。 -/
def canConsiderPriorFine (hasAdminFine hasCriminalFine : Bool) : Bool :=
  hasAdminFine || hasCriminalFine

/-- 惩罚性赔偿审查结果。 -/
inductive PunitiveOutcome where
  | inadmissibleSubsequentSuit
  | notEligible
  | pendingValuation
  | awarded (baseFen punitiveFen : Nat) (exceedsGeneralCap fineConsidered : Bool)
  deriving Repr, DecidableEq

/-- 惩罚性赔偿全流程审查（民法典第 1232 条；解释第 3、4、8、9、11 条）：
    先审另行起诉限制，再审三项实体要件，再核定基数与拟定赔偿额，最后标记是否超出二倍一般上限及是否存在可综合考虑的罚款罚金。 -/
def evaluatePunitive
    (e : PunitiveElements)
    (track : ClaimTrack)
    (b : BaseLoss)
    (proposedPunitiveFen : Option Nat)
    (hasAdminFine hasCriminalFine : Bool) : PunitiveOutcome :=
  if !e.claimedInOriginalSuit then
    .inadmissibleSubsequentSuit
  else if !(e.violatedLaw && e.actedIntentionally && e.seriousConsequence) then
    .notEligible
  else
    match calcBaseFen track b, proposedPunitiveFen with
    | some baseFen, some pFen =>
      .awarded baseFen pFen (!withinGeneralCap pFen baseFen) (canConsiderPriorFine hasAdminFine hasCriminalFine)
    | _, _ => .pendingValuation

/-! ## 三、财产不足清偿时的双层顺位瀑布（解释第 10 条） -/

/-- 清偿顺位分配结果（解释第 10 条第 1 款、第 2 款）：
    “侵权人因同一污染环境、破坏生态行为,应当承担包括惩罚性赔偿在内的民事责任、行政责任和刑事责任，其财产不足以支付的，应当优先用于承担民事责任。”
    “侵权人因同一污染环境、破坏生态行为,应当承担包括惩罚性赔偿在内的民事责任，其财产不足以支付的，应当优先用于承担惩罚性赔偿以外的其他责任。” -/
structure WaterfallResult where
  paidOtherCivilFen : Nat
  paidPunitiveFen : Nat
  paidAdminCriminalFen : Nat
  leftoverAssetFen : Nat
  deriving Repr, DecidableEq

/-- 按法定三段顺位分配可供执行财产（解释第 10 条）：
    第一顺位为惩罚性赔偿以外的其他民事责任，第二顺位为惩罚性赔偿，第三顺位为行政罚款与刑事罚金。 -/
def allocateExecutionAssets
    (availableAssetFen otherCivilFen punitiveCivilFen adminCriminalFineFen : Nat) : WaterfallResult :=
  let paidOther := min availableAssetFen otherCivilFen
  let rem1 := availableAssetFen - paidOther
  let paidPunitive := min rem1 punitiveCivilFen
  let rem2 := rem1 - paidPunitive
  let paidFine := min rem2 adminCriminalFineFen
  let leftover := rem2 - paidFine
  { paidOtherCivilFen := paidOther
    paidPunitiveFen := paidPunitive
    paidAdminCriminalFen := paidFine
    leftoverAssetFen := leftover }

/-! ## 四、公开定理 -/

/-- 第 3 条第 2 款：前案未提请求而诉讼终结后另行起诉的，一律不予受理。 -/
theorem art3_subsequent_suit_inadmissible
    (e : PunitiveElements) (track : ClaimTrack) (b : BaseLoss)
    (p : Option Nat) (af cf : Bool) (h : e.claimedInOriginalSuit = false) :
    evaluatePunitive e track b p af cf = .inadmissibleSubsequentSuit := by
  simp [evaluatePunitive, h]

/-- 第 4 条：惩罚性赔偿要件全部成立，当且仅当原诉提出且违法、故意、严重后果三项均成立。 -/
theorem art4_all_three_elements_required (e : PunitiveElements) :
    elementsSatisfied e = true ↔
      e.claimedInOriginalSuit = true ∧
      e.violatedLaw = true ∧
      e.actedIntentionally = true ∧
      e.seriousConsequence = true := by
  cases e with
  | mk c v i s =>
    cases c <;> cases v <;> cases i <;> cases s <;> decide

/-- 第 4 条：原诉已提请求但三项实体要件任缺其一的，不成立惩罚性赔偿责任。 -/
theorem art4_missing_any_element_not_eligible
    (e : PunitiveElements) (track : ClaimTrack) (b : BaseLoss)
    (p : Option Nat) (af cf : Bool)
    (hc : e.claimedInOriginalSuit = true)
    (hmiss : e.violatedLaw = false ∨ e.actedIntentionally = false ∨ e.seriousConsequence = false) :
    evaluatePunitive e track b p af cf = .notEligible := by
  rcases hmiss with h | h | h <;> simp [evaluatePunitive, hc, h]

/-- 第 8 条第 1 款：私益轨道计算基数精确等于人身损害赔偿金与财产损失数额之和。 -/
theorem art8_private_base_exact (p prop : Nat) (s perm : Option Nat) :
    calcBaseFen .privateTort ⟨some p, some prop, s, perm⟩ = some (p + prop) := by
  rfl

/-- 第 8 条第 1 款：私益轨道人身损害赔偿金或财产损失任一项未核定时，计算基数保持 `none` 且审查结果为待核定。 -/
theorem art8_private_missing_loss_pending
    (e : PunitiveElements) (b : BaseLoss) (p : Option Nat) (af cf : Bool)
    (he : elementsSatisfied e = true)
    (hnone : b.personalInjuryFen = none ∨ b.propertyLossFen = none) :
    evaluatePunitive e .privateTort b p af cf = .pendingValuation := by
  have ⟨hc, hv, hi, hs⟩ := (art4_all_three_elements_required e).mp he
  rcases hnone with h | h <;> simp [evaluatePunitive, calcBaseFen, hc, hv, hi, hs, h]

/-- 第 11 条：公益代表轨道计算基数精确等于期间服务功能丧失损失与永久性损害损失之和。 -/
theorem art11_public_interest_base_exact (p prop : Option Nat) (s perm : Nat) :
    calcBaseFen .publicInterest ⟨p, prop, some s, some perm⟩ = some (s + perm) := by
  rfl

/-- 第 9 条第 1 款：惩罚性赔偿金处于一般上限内，当且仅当不超过计算基数的二倍。 -/
theorem art9_general_cap_is_double_base (punitiveFen baseFen : Nat) :
    withinGeneralCap punitiveFen baseFen = true ↔ punitiveFen ≤ 2 * baseFen := by
  unfold withinGeneralCap generalCapFen
  exact decide_eq_true_iff

/-- 第 9 条第 2 款：已受行政罚款或刑事罚金绝不免除惩罚性赔偿责任，要件齐备且数额已核定时仍判予惩罚性赔偿。 -/
theorem art9_fine_never_exempts_punitive
    (e : PunitiveElements) (track : ClaimTrack) (b : BaseLoss)
    (baseFen pFen : Nat) (af cf : Bool)
    (he : elementsSatisfied e = true)
    (hb : calcBaseFen track b = some baseFen) :
    adminOrCriminalFineExempts af cf = false ∧
    evaluatePunitive e track b (some pFen) af cf =
      .awarded baseFen pFen (!withinGeneralCap pFen baseFen) (canConsiderPriorFine af cf) := by
  have ⟨hc, hv, hi, hs⟩ := (art4_all_three_elements_required e).mp he
  refine ⟨rfl, ?_⟩
  simp [evaluatePunitive, hc, hv, hi, hs, hb]

/-- 第 9 条第 2 款：存在行政罚款或刑事罚金时，综合考量标记恒为真。 -/
theorem art9_fine_recorded_for_consideration (af cf : Bool) (h : af = true ∨ cf = true) :
    canConsiderPriorFine af cf = true := by
  rcases h with rfl | rfl <;> simp [canConsiderPriorFine]

/-- 第 10 条：可供执行财产经三段顺位分配后的实付总额与余款之和恒等于可供执行财产总额。 -/
theorem art10_waterfall_asset_conservation (asset otherCivil punitive fine : Nat) :
    let r := allocateExecutionAssets asset otherCivil punitive fine
    r.paidOtherCivilFen + r.paidPunitiveFen + r.paidAdminCriminalFen + r.leftoverAssetFen = asset := by
  simp [allocateExecutionAssets]
  omega

/-- 第 10 条第 2 款：惩罚性赔偿获得清偿（大于 0 分）时，其他民事责任必已足额清偿。 -/
theorem art10_other_civil_priority_over_punitive (asset otherCivil punitive fine : Nat)
    (h : (allocateExecutionAssets asset otherCivil punitive fine).paidPunitiveFen > 0) :
    (allocateExecutionAssets asset otherCivil punitive fine).paidOtherCivilFen = otherCivil := by
  simp [allocateExecutionAssets] at h ⊢
  omega

/-- 第 10 条第 1 款：行政罚款或刑事罚金获得清偿（大于 0 分）时，其他民事责任与惩罚性赔偿必已全部足额清偿。 -/
theorem art10_civil_priority_over_admin_criminal (asset otherCivil punitive fine : Nat)
    (h : (allocateExecutionAssets asset otherCivil punitive fine).paidAdminCriminalFen > 0) :
    (allocateExecutionAssets asset otherCivil punitive fine).paidOtherCivilFen = otherCivil ∧
    (allocateExecutionAssets asset otherCivil punitive fine).paidPunitiveFen = punitive := by
  simp [allocateExecutionAssets] at h ⊢
  omega

/-- 第 10 条：各顺位实付金额均不超过各自法定应承担数额，不发生超额清偿。 -/
theorem art10_waterfall_no_overpayment (asset otherCivil punitive fine : Nat) :
    let r := allocateExecutionAssets asset otherCivil punitive fine
    r.paidOtherCivilFen ≤ otherCivil ∧
    r.paidPunitiveFen ≤ punitive ∧
    r.paidAdminCriminalFen ≤ fine := by
  simp [allocateExecutionAssets]
  omega

/-- 第 10 条：可供执行财产足以覆盖全部三项责任时，三项责任全部足额清偿。 -/
theorem art10_sufficient_assets_full_satisfaction (asset otherCivil punitive fine : Nat)
    (h : otherCivil + punitive + fine ≤ asset) :
    let r := allocateExecutionAssets asset otherCivil punitive fine
    r.paidOtherCivilFen = otherCivil ∧
    r.paidPunitiveFen = punitive ∧
    r.paidAdminCriminalFen = fine ∧
    r.leftoverAssetFen = asset - (otherCivil + punitive + fine) := by
  simp [allocateExecutionAssets]
  omega

/-- 具体算例（第 3、4、8、9 条）：基数 500,000 元（50,000,000 分），二倍上限 1,000,000 元（100,000,000 分）两侧相差 1 分结果分化；
    已受行政罚款不得免责；缺故意不成立；另行起诉不予受理；未核定损失保持待核定。 -/
theorem art9_cap_and_fine_concrete :
    let fullElem : PunitiveElements := ⟨true, true, true, true⟩
    let noIntent : PunitiveElements := ⟨true, true, false, true⟩
    let lateSuit : PunitiveElements := ⟨false, true, true, true⟩
    let base : BaseLoss := ⟨some 20000000, some 30000000, none, none⟩
    let missingBase : BaseLoss := ⟨some 20000000, none, none, none⟩
    evaluatePunitive fullElem .privateTort base (some 100000000) true false =
      .awarded 50000000 100000000 false true ∧
    evaluatePunitive fullElem .privateTort base (some 100000001) true false =
      .awarded 50000000 100000001 true true ∧
    evaluatePunitive noIntent .privateTort base (some 50000000) false false = .notEligible ∧
    evaluatePunitive lateSuit .privateTort base (some 50000000) false false = .inadmissibleSubsequentSuit ∧
    evaluatePunitive fullElem .privateTort missingBase (some 50000000) false false = .pendingValuation := by
  decide

/-- 具体算例（第 10 条）：其他民事责任 500,000 元、惩罚性赔偿 400,000 元、行政罚款 300,000 元；
    财产 800,000 元时民事普通全额受偿 500,000 元、惩罚性受偿 300,000 元、罚款 0 元；
    财产 1,000,000 元时民事两项全额受偿 900,000 元、罚款受偿 100,000 元。 -/
theorem art10_waterfall_priority_concrete :
    allocateExecutionAssets 80000000 50000000 40000000 30000000 =
      ⟨50000000, 30000000, 0, 0⟩ ∧
    allocateExecutionAssets 100000000 50000000 40000000 30000000 =
      ⟨50000000, 40000000, 10000000, 0⟩ := by
  decide

/-- 演示输出。 -/
def demoOutput : IO Unit := do
  IO.println "=== 生态环境侵权惩罚性赔偿（民法典第 1232 条；解释第 3–4、8–11 条） ==="
  let r1 := allocateExecutionAssets 80000000 50000000 40000000 30000000
  IO.println s!"财产 800,000 元清偿结果（分）: 其他民事={r1.paidOtherCivilFen}, 惩罚性={r1.paidPunitiveFen}, 行政刑事={r1.paidAdminCriminalFen}"

/-! ## 补充核验：第 8 条基数、第 9 条上限与第 10 条责任顺位

以下定理为 v3 增量提交的独立核验，与上文模型共享同一法源（《民法典》第 1232 条及法释〔2026〕16 号修改决定第 3、4、8–11 条），仅符号与证明组织方式不同，用于交叉核验基数、二倍上限、罚款罚金不免除规则与清偿顺位。
-/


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

/-- 上述四类金钱责任的实际受偿（单位：分）。行政罚款与刑事罚金合并为“公法责任”
受偿总额；本条未规定二者之间的顺位，模型不拆分罚款与罚金各自受偿额。 -/
structure LiabilityDistribution where
  nonPunitiveCivilFen : Nat
  punitiveCivilFen : Nat
  publicFen : Nat
  deriving DecidableEq, Repr

def LiabilityDistribution.civilFen (d : LiabilityDistribution) : Nat :=
  d.nonPunitiveCivilFen + d.punitiveCivilFen

def LiabilityDistribution.totalFen (d : LiabilityDistribution) : Nat :=
  d.civilFen + d.publicFen

/--
第10条的财产不足分配瀑布：

1. 先支付**惩罚性赔偿以外的民事责任**（第10条第2款）；
2. 再支付**惩罚性赔偿**（第10条第2款“惩罚性赔偿最后受偿”）；
3. 民事责任全部满足后，剩余财产支付行政罚款与刑事罚金（第10条第1款）。
   本条未规定行政罚款与刑事罚金之间的顺位，模型只输出二者合计的公法责任受偿额；
   若需要分别受偿额，必须由外部提供经核实的分配依据，本模型不作推定。

本函数只做已确定数额之间的分配，不判断责任是否成立、数额如何认定、
“财产”范围如何查明，也不模拟执行程序或破产分配。
-/
def allocateArt10 (assetsFen : Nat) (c : LiabilityClaims) : LiabilityDistribution :=
  let pNon := min assetsFen c.nonPunitiveCivilFen
  let r1 := assetsFen - pNon
  let pPun := min r1 c.punitiveCivilFen
  let r2 := r1 - pPun
  let pPub := min r2 c.publicFen
  { nonPunitiveCivilFen := pNon
    punitiveCivilFen := pPun
    publicFen := pPub }

/-- 分配守恒：受偿总额恰为“可供支付财产”与“责任总额”的较小者。 -/
theorem allocateArt10_totalFen (assetsFen : Nat) (c : LiabilityClaims) :
    (allocateArt10 assetsFen c).totalFen = min assetsFen c.totalFen := by
  simp only [allocateArt10, LiabilityDistribution.totalFen, LiabilityDistribution.civilFen,
    LiabilityClaims.totalFen, LiabilityClaims.civilFen, LiabilityClaims.publicFen]
  omega

/-- 任何一项责任的受偿额都不超过其应承担数额。 -/
theorem allocateArt10_no_overpayment (assetsFen : Nat) (c : LiabilityClaims) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen ≤ c.nonPunitiveCivilFen ∧
    (allocateArt10 assetsFen c).punitiveCivilFen ≤ c.punitiveCivilFen ∧
    (allocateArt10 assetsFen c).publicFen ≤ c.publicFen := by
  simp only [allocateArt10, LiabilityClaims.publicFen]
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
第10条第1款、第2款合并：公法责任只要受偿一分钱，民事责任（含惩罚性赔偿）必已全额清偿，
即公法责任不先于民事责任。
-/
theorem allocateArt10_punitive_before_public (assetsFen : Nat) (c : LiabilityClaims)
    (h : 0 < (allocateArt10 assetsFen c).publicFen) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen = c.nonPunitiveCivilFen ∧
    (allocateArt10 assetsFen c).punitiveCivilFen = c.punitiveCivilFen := by
  simp only [allocateArt10] at h ⊢
  omega

/-- 公法责任受偿为正时，民事责任总额必已全额清偿。 -/
theorem allocateArt10_public_not_before_civil (assetsFen : Nat) (c : LiabilityClaims)
    (h : 0 < (allocateArt10 assetsFen c).publicFen) :
    (allocateArt10 assetsFen c).civilFen = c.civilFen := by
  simp only [allocateArt10, LiabilityDistribution.civilFen, LiabilityClaims.civilFen] at h ⊢
  omega

/-- 财产恰好等于惩罚性赔偿以外的民事责任时，全部用于该项，惩罚性赔偿与公法责任均为零。 -/
theorem allocateArt10_exact_nonpunitive (c : LiabilityClaims) :
    let d := allocateArt10 c.nonPunitiveCivilFen c
    d.nonPunitiveCivilFen = c.nonPunitiveCivilFen ∧
    d.punitiveCivilFen = 0 ∧
    d.publicFen = 0 := by
  simp only [allocateArt10]
  omega

/-- 财产比惩罚性赔偿以外的民事责任少一分时，仍全部用于该项，后续责任均为零。 -/
theorem allocateArt10_short_by_one (c : LiabilityClaims) :
    let d := allocateArt10 (c.nonPunitiveCivilFen - 1) c
    d.nonPunitiveCivilFen = c.nonPunitiveCivilFen - 1 ∧
    d.punitiveCivilFen = 0 ∧
    d.publicFen = 0 := by
  simp only [allocateArt10]
  omega

/-- 惩罚性赔偿为零时，非惩罚性民事责任仍然先于公法责任受偿。 -/
theorem allocateArt10_punitive_zero (assetsFen : Nat) (c : LiabilityClaims)
    (h : c.punitiveCivilFen = 0) :
    (allocateArt10 assetsFen c).punitiveCivilFen = 0 ∧
    (0 < (allocateArt10 assetsFen c).publicFen →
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
民事部分与公法责任受偿总额都保持不变。外部法可能另有规则，不在本模块建模范围。
-/
theorem allocateArt10_public_order_irrelevant (assetsFen : Nat) (c : LiabilityClaims) :
    allocateArt10 assetsFen c = allocateArt10 assetsFen c.swapPublic := by
  simp only [allocateArt10, LiabilityClaims.swapPublic, LiabilityClaims.publicFen]
  rw [Nat.add_comm]

/-- 财产足以覆盖全部责任时，每一类责任均获全额清偿，顺位规则不再产生短缺。 -/
theorem allocateArt10_full_when_sufficient (assetsFen : Nat) (c : LiabilityClaims)
    (h : c.totalFen ≤ assetsFen) :
    (allocateArt10 assetsFen c).nonPunitiveCivilFen = c.nonPunitiveCivilFen ∧
    (allocateArt10 assetsFen c).punitiveCivilFen = c.punitiveCivilFen ∧
    (allocateArt10 assetsFen c).publicFen = c.publicFen := by
  simp only [allocateArt10, LiabilityClaims.totalFen, LiabilityClaims.civilFen,
    LiabilityClaims.publicFen] at h ⊢
  omega

/-- 财产不超过（≤）民事责任总额时，公法责任不得受偿。 -/
theorem allocateArt10_public_unpaid_when_civil_exhausts (assetsFen : Nat) (c : LiabilityClaims)
    (h : assetsFen ≤ c.civilFen) :
    (allocateArt10 assetsFen c).publicFen = 0 := by
  simp only [allocateArt10, LiabilityClaims.civilFen] at h ⊢
  omega

/-- 具体算例：财产 150 分，非惩罚性民事责任 100 分、惩罚性赔偿 100 分、
    行政罚款 50 分、刑事罚金 50 分；先足额支付 100 分非惩罚性民事责任，
    余 50 分支付惩罚性赔偿，公法责任无受偿。 -/
theorem allocateArt10_concrete_shortfall :
    allocateArt10 150
        { nonPunitiveCivilFen := 100, punitiveCivilFen := 100
          administrativeFen := 50, criminalFen := 50 } =
      { nonPunitiveCivilFen := 100, punitiveCivilFen := 50, publicFen := 0 } := by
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
