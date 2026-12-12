import Init

/-!
# CnLaw.Semantics.IpPunitiveDamages — 侵害知识产权民事纠纷惩罚性赔偿司法解释全链条核验（法释〔2026〕7 号）

本模块基于仓库已收录并锁定 SHA-256 的 `corpus/ip_punitive_interp.md`
（《最高人民法院关于审理侵害知识产权民事纠纷案件适用惩罚性赔偿的解释》，法释〔2026〕7 号，
版本日期 2026-04-07，2026-05-01 起施行，同时废止法释〔2021〕4 号），
对其第 1–8、11–14 条的核心程序边界、基数顺位、法定赔偿绝对排除、非整数有理数倍数、
5 倍总额上限、合理开支外置以及时间效力规则进行纯 Lean 4 正面核验。

## 计量口径与建模约束
- **金额单位**：统一采用整数“分”（`Nat`，1 元 = 100 分），杜绝浮点误差；
- **非整数倍数（第 11 条）**：采用精确正分母有理数 `RatMultiplier`（`num / den`），防御性拦截
  `den = 0` 或小于 `1` 倍的非法输入（返回 `none`），金额运算以精确分数 `ExactFen` 与交叉相乘不等式刻画，
  仅在可整除时提供精确整分值 `exactWholeFen`；
- **日期口径（第 14 条）**：以 `YYYYMMDD` 整数日期表达，施行日固定为 `20260501`，缺失前诉生效裁判日期时返回
  `none`，不静默推定生效前后。

## 核验要点与对应条文
1. **时间效力与再审不溯及（第 14 条）**：2026-05-01 起施行并同时废止法释〔2021〕4 号；施行前已作生效裁判的案件，
   施行后申请再审或依审判监督程序决定再审的，不适用本解释。
2. **主体客体与一般不正当竞争排除（第 1、2、5 条）**：须同时满足原告主张、明确数额/计算方法/事实理由、故意且情节严重；
   针对侵犯商业秘密以外的不正当竞争行为请求惩罚性赔偿的，除法律另有规定外不予支持。
3. **程序时点与另诉不予受理四要件（第 3、4 条）**：一审法庭辩论终结前增加请求应当准许；二审增加请求仅可自愿调解，
   调解不成不予支持；前诉请求赔偿损失但未请求惩罚性赔偿、**经法院释明**仍未请求、诉讼终结后基于**同一侵权事实**另行起诉的，
   不予受理（欠缺法院释明或属新侵权事实的，不触发第 4 条阻断）。
4. **故意推定可反驳 vs 情节严重应当认定（第 6、7 条）**：第 6 条第 2 款 8 项法定情形系“可以认定”且允许相反证据反驳；
   第 7 条第 2 款 7 项法定情形系“应当认定”且无反证但书。
5. **基数顺位、合理开支剔除与法定赔偿绝对排除（第 8 条）**：实际损失/违法所得/侵权获利优先，仅三者均难以计算时方可参照许可使用费；
   **法定赔偿数额绝对不能作为惩罚性赔偿计算基数**；已查明基数为 0 时既不触发正额惩罚性赔偿，亦不得跳过顺位转用许可使用费。
6. **非整数倍数、总额 5 倍上限、合理开支外置与防放大守恒（第 8、11、12 条）**：
   - 倍数可非整数（如 1.5 倍 = `3/2`）；
   - 适用惩罚性赔偿确定的赔偿数额总额最高为计算基数的 **5 倍**（亦覆盖“1 倍补偿 + 5 倍惩罚 = 6 倍”的传统口径分歧，
     强制截断至 5 倍总额上限）；
   - 维权合理开支既不计入计算基数，亦在 5 倍总额上限之外另行计算；全称证明若错误将正数合理开支混入基数再乘以大于 1 的倍数，
     必然严格多算赔偿总额（防放大定理）。
7. **行政罚款/刑事罚金执行完毕考量门控（第 13 条）**：须同时满足“同一侵权行为 + 已处以罚款或罚金 + **执行完毕**”，
   方可触发确定倍数时应予考虑之法定义务，且该因素作用于倍数裁量而非自动免除惩罚性赔偿适用资格。

## 建模边界（未建模事项）
- 第 6 条第 1 款与第 7 条第 1 款的综合裁量事实认定（知名度、持续时间、地域规模等）；
- 第 9 条营业利润/销售利润率及同行业平均利润率的具体财务核算；
- 第 10 条证据妨碍与民事诉讼法第 114 条法律责任的个案事实认定；
- 各单行知识产权法（著作权法、商标法、专利法、反不正当竞争法、种子法）在特别法另有规定时对基数、合理开支或法定赔偿上限的个案特别规则。
-/

namespace CnLaw.Semantics.IpPunitiveDamages

/-! ## 一、时间效力与再审不溯及（第 14 条） -/

/-- 法释〔2026〕7 号施行日期：2026 年 5 月 1 日（YYYYMMDD）。 -/
def effectiveDate : Nat := 20260501

/-- 第 14 条时间效力判定结果。 -/
inductive TimeEffectStatus where
  /-- 尚未施行（早于 2026-05-01），旧解释法释〔2021〕4 号尚未因本条废止。 -/
  | notYetInForce
  /-- 施行前已作生效裁判的案件，施行后申请再审或审判监督再审，不适用本解释。 -/
  | excludedPreEffectiveFinalRetrial
  /-- 2026-05-01 起适用法释〔2026〕7 号，且法释〔2021〕4 号同时废止。 -/
  | applicable
  deriving DecidableEq, Repr

/--
第 14 条时间效力判定：
- `adjudicationDate`：案件审理/裁判适用基准日（YYYYMMDD）；
- `isRetrial`：是否为当事人申请再审或者按照审判监督程序决定再审的案件；
- `priorEffectiveJudgmentDate`：再审案件原生效裁判作出日期（非再审案件忽略；再审案件缺省时返回 `none`，不静默推定）。
-/
def evaluateTimeEffect (adjudicationDate : Nat) (isRetrial : Bool)
    (priorEffectiveJudgmentDate : Option Nat) : Option TimeEffectStatus :=
  if adjudicationDate < effectiveDate then
    some .notYetInForce
  else if !isRetrial then
    some .applicable
  else
    match priorEffectiveJudgmentDate with
    | none => none
    | some d =>
      if d < effectiveDate then
        some .excludedPreEffectiveFinalRetrial
      else
        some .applicable

/-- 第 14 条：2026-05-01 之前，本解释尚未施行。 -/
theorem art14_not_in_force_before_effective (d : Nat) (isRetrial : Bool)
    (priorDate : Option Nat) (h : d < effectiveDate) :
    evaluateTimeEffect d isRetrial priorDate = some .notYetInForce := by
  simp [evaluateTimeEffect, h]

/-- 第 14 条防御性校验：施行后的再审案件若缺少原生效裁判日期，返回 `none` 而不静默归入适用或排除。 -/
theorem art14_retrial_missing_prior_date_none (d : Nat) (h : d ≥ effectiveDate) :
    evaluateTimeEffect d true none = none := by
  have hlt : ¬ d < effectiveDate := by omega
  simp [evaluateTimeEffect, hlt]

/-- 第 14 条第 3 款充要定理：施行后进入再审且原生效裁判早于 2026-05-01 的，排除适用本解释。 -/
theorem art14_pre_effective_final_retrial_excluded_iff (d priorD : Nat) :
    evaluateTimeEffect d true (some priorD) = some .excludedPreEffectiveFinalRetrial ↔
      d ≥ effectiveDate ∧ priorD < effectiveDate := by
  unfold evaluateTimeEffect
  by_cases hd : d < effectiveDate
  · simp [hd]
    omega
  · by_cases hp : priorD < effectiveDate
    · simp [hd, hp]
      omega
    · simp [hd, hp]

/-- 第 14 条：施行日及之后，非再审案件恒适用本解释。 -/
theorem art14_non_retrial_applicable (d : Nat) (priorDate : Option Nat) (h : d ≥ effectiveDate) :
    evaluateTimeEffect d false priorDate = some .applicable := by
  have hlt : ¬ d < effectiveDate := by omega
  simp [evaluateTimeEffect, hlt]

/-- 第 14 条临界日期算例锚：2026-04-30 未施行，2026-05-01 施行；原裁判 2026-04-30 生效后再审不适用，2026-05-01 生效后再审适用。 -/
theorem art14_cliff_concrete :
    evaluateTimeEffect 20260430 false none = some .notYetInForce ∧
    evaluateTimeEffect 20260501 false none = some .applicable ∧
    evaluateTimeEffect 20260601 true (some 20260430) = some .excludedPreEffectiveFinalRetrial ∧
    evaluateTimeEffect 20260601 true (some 20260501) = some .applicable ∧
    evaluateTimeEffect 20260601 true none = none := by
  decide

/-! ## 二、适用客体边界与实质请求要件（第 1、2、5 条） -/

/-- 第 1 条与第 5 条所涉侵权客体类型。 -/
inductive InfringementSubject where
  | copyright
  | trademark
  | patent
  | plantVariety
  | tradeSecret
  | otherIp
  /-- 侵犯商业秘密以外的不正当竞争行为（`specialLawAllows` 表示法律是否另有规定）。 -/
  | otherUnfairCompetition (specialLawAllows : Bool)
  deriving DecidableEq, Repr

/-- 第 5 条客体适格判定：知识产权及商业秘密侵权均适格；其余不正当竞争行为仅在法律另有规定时适格。 -/
def subjectEligible : InfringementSubject → Bool
  | .otherUnfairCompetition specialLawAllows => specialLawAllows
  | _ => true

/-- 第 1、2、5 条实质与起诉要件输入。 -/
structure SubstantiveElements where
  plaintiffClaims : Bool
  validIpRight : Bool
  subject : InfringementSubject
  explicitAmount : Bool
  explicitMethod : Bool
  factsAndReasons : Bool
  intentional : Bool
  seriousCircumstances : Bool
  deriving DecidableEq, Repr

/-- 第 1、2、5 条实质准入门控：请求、权利基础、适格客体、明确数额/方法/事实理由、故意、情节严重齐备。 -/
def substantiveGateOk (e : SubstantiveElements) : Bool :=
  e.plaintiffClaims && e.validIpRight && subjectEligible e.subject &&
  e.explicitAmount && e.explicitMethod && e.factsAndReasons &&
  e.intentional && e.seriousCircumstances

/-- 第 5 条：侵犯商业秘密以外的不正当竞争行为，无法律另有规定时，不予支持。 -/
theorem art5_other_unfair_competition_barred :
    subjectEligible (.otherUnfairCompetition false) = false := by
  rfl

/-- 第 5 条但书：法律另有规定的，商业秘密以外的不正当竞争行为可落入适格范围。 -/
theorem art5_other_unfair_competition_special_law_exception :
    subjectEligible (.otherUnfairCompetition true) = true := by
  rfl

/-- 第 5 条对照：侵犯商业秘密属于适格客体。 -/
theorem art5_trade_secret_eligible :
    subjectEligible .tradeSecret = true := by
  rfl

/-- 第 1、2、5 条实质准入门控充要定理。 -/
theorem art1_art2_art5_substantive_gate_iff (e : SubstantiveElements) :
    substantiveGateOk e = true ↔
      e.plaintiffClaims = true ∧ e.validIpRight = true ∧ subjectEligible e.subject = true ∧
      e.explicitAmount = true ∧ e.explicitMethod = true ∧ e.factsAndReasons = true ∧
      e.intentional = true ∧ e.seriousCircumstances = true := by
  unfold substantiveGateOk
  simp [Bool.and_eq_true, and_assoc]

/-! ## 三、程序时点与另诉不予受理四要件（第 3、4 条） -/

/-- 第 3、4 条请求提出阶段与前诉背景。 -/
inductive ProceduralRequest where
  /-- 起诉时即已提出惩罚性赔偿请求。 -/
  | initialComplaint
  /-- 一审法庭辩论终结前增加惩罚性赔偿请求（第 3 条前句）。 -/
  | addedFirstInstanceBeforeDebateEnd
  /-- 一审法庭辩论终结后增加请求（超出第 3 条前句强制准许窗口）。 -/
  | addedFirstInstanceAfterDebateEnd
  /-- 二审中增加惩罚性赔偿请求（第 3 条后句，`mediationSucceeded` 表示自愿调解是否成功）。 -/
  | addedSecondInstance (mediationSucceeded : Bool)
  /-- 诉讼终结后另行起诉请求惩罚性赔偿（第 4 条）。 -/
  | separateSuitAfterConclusion
      (priorClaimedDamages priorClaimedPunitive courtClarified sameInfringementFact : Bool)
  deriving DecidableEq, Repr

/-- 第 3、4 条程序处置结果。 -/
inductive ProceduralDisposition where
  /-- 依法审理 / 应当准许。 -/
  | proceed
  /-- 超出一审辩论终结前，不在第 3 条强制准许范围内。 -/
  | outsideArt3MandatoryWindow
  /-- 二审中经自愿调解达成协议。 -/
  | mediatedInSecondInstance
  /-- 二审增加请求调解不成，不予支持（第 3 条后句）。 -/
  | unsupportedInSecondInstance
  /-- 触发第 4 条四要件，人民法院不予受理。 -/
  | inadmissibleBarredByArt4
  /-- 未触发第 4 条阻断（不因第 4 条不予受理）。 -/
  | notBarredByArt4
  deriving DecidableEq, Repr

/-- 第 3、4 条程序处置规则函数。 -/
def evaluateProcedure : ProceduralRequest → ProceduralDisposition
  | .initialComplaint => .proceed
  | .addedFirstInstanceBeforeDebateEnd => .proceed
  | .addedFirstInstanceAfterDebateEnd => .outsideArt3MandatoryWindow
  | .addedSecondInstance true => .mediatedInSecondInstance
  | .addedSecondInstance false => .unsupportedInSecondInstance
  | .separateSuitAfterConclusion priorDamages priorPunitive clarified sameFact =>
    if priorDamages && !priorPunitive && clarified && sameFact then
      .inadmissibleBarredByArt4
    else
      .notBarredByArt4

/-- 第 3 条前句：一审法庭辩论终结前增加请求，人民法院应当准许。 -/
theorem art3_first_instance_before_debate_mandatory :
    evaluateProcedure .addedFirstInstanceBeforeDebateEnd = .proceed := by
  rfl

/-- 第 3 条后句：二审中增加请求且调解不成的，不予支持。 -/
theorem art3_second_instance_mediation_failed_unsupported :
    evaluateProcedure (.addedSecondInstance false) = .unsupportedInSecondInstance := by
  rfl

/-- 第 4 条充要定理：另行起诉不予受理，当且仅当同时满足前诉请求赔偿损失、未请求惩罚性赔偿、经法院释明、基于同一侵权事实四要件。 -/
theorem art4_separate_suit_barred_iff
    (priorDamages priorPunitive clarified sameFact : Bool) :
    evaluateProcedure (.separateSuitAfterConclusion priorDamages priorPunitive clarified sameFact) =
      .inadmissibleBarredByArt4 ↔
        priorDamages = true ∧ priorPunitive = false ∧ clarified = true ∧ sameFact = true := by
  cases priorDamages <;> cases priorPunitive <;> cases clarified <;> cases sameFact <;>
    simp [evaluateProcedure]

/-- 第 4 条关键实务边界：前诉未经人民法院释明的，不触发第 4 条不予受理阻断。 -/
theorem art4_without_court_clarification_not_barred
    (priorDamages priorPunitive sameFact : Bool) :
    evaluateProcedure (.separateSuitAfterConclusion priorDamages priorPunitive false sameFact) =
      .notBarredByArt4 := by
  cases priorDamages <;> cases priorPunitive <;> cases sameFact <;> rfl

/-- 第 4 条关键实务边界：另诉系基于不同侵权事实的，不触发第 4 条不予受理阻断。 -/
theorem art4_different_fact_not_barred
    (priorDamages priorPunitive clarified : Bool) :
    evaluateProcedure (.separateSuitAfterConclusion priorDamages priorPunitive clarified false) =
      .notBarredByArt4 := by
  cases priorDamages <;> cases priorPunitive <;> cases clarified <;> rfl

/-- 第 3、4 条程序时点与四要件算例锚。 -/
theorem art3_art4_cliffs_concrete :
    evaluateProcedure .addedFirstInstanceBeforeDebateEnd = .proceed ∧
    evaluateProcedure .addedFirstInstanceAfterDebateEnd = .outsideArt3MandatoryWindow ∧
    evaluateProcedure (.addedSecondInstance true) = .mediatedInSecondInstance ∧
    evaluateProcedure (.addedSecondInstance false) = .unsupportedInSecondInstance ∧
    evaluateProcedure (.separateSuitAfterConclusion true false true true) = .inadmissibleBarredByArt4 ∧
    evaluateProcedure (.separateSuitAfterConclusion true false false true) = .notBarredByArt4 ∧
    evaluateProcedure (.separateSuitAfterConclusion true false true false) = .notBarredByArt4 := by
  decide

/-! ## 四、故意可反驳推定与情节严重强制认定之规范强度对比（第 6、7 条） -/

/-- 第 6 条故意认定结论（第 2 款系“可以认定”且允许相反证据反驳）。 -/
inductive IntentEvaluation where
  | mayFindIntent
  | presumptionRebutted
  | assessTotality
  deriving DecidableEq, Repr

/-- 第 7 条情节严重认定结论（第 2 款系“应当认定”且无反证但书）。 -/
inductive SeriousnessEvaluation where
  | shallFindSerious
  | assessTotality
  deriving DecidableEq, Repr

/-- 第 6 条第 2 款：具备八项法定情形之一且无足以反驳的相反证据时，可以认定故意；有相反证据反驳时，推定被推翻。 -/
def evaluateArt6Intent (clause2Matched rebuttalSufficient : Bool) : IntentEvaluation :=
  if clause2Matched then
    if rebuttalSufficient then .presumptionRebutted else .mayFindIntent
  else
    .assessTotality

/-- 第 7 条第 2 款：具备七项法定情形之一时，应当认定为情节严重；否则依第 1 款综合考虑。 -/
def evaluateArt7Seriousness (clause2Matched : Bool) : SeriousnessEvaluation :=
  if clause2Matched then .shallFindSerious else .assessTotality

/-- 第 6 条第 2 款但书：存在足以反驳的相反证据时，法定故意推定被推翻。 -/
theorem art6_rebuttal_defeats_presumption :
    evaluateArt6Intent true true = .presumptionRebutted := by
  rfl

/-- 第 6 条第 2 款充要定理：适用“可以认定具有故意”，当且仅当命中法定情形且未被相反证据反驳。 -/
theorem art6_may_find_iff (matched rebuttal : Bool) :
    evaluateArt6Intent matched rebuttal = .mayFindIntent ↔
      matched = true ∧ rebuttal = false := by
  cases matched <;> cases rebuttal <;> simp [evaluateArt6Intent]

/-- 第 7 条第 2 款充要定理：适用“应当认定为情节严重”，当且仅当命中第 7 条第 2 款法定情形。 -/
theorem art7_shall_find_iff (matched : Bool) :
    evaluateArt7Seriousness matched = .shallFindSerious ↔ matched = true := by
  cases matched <;> simp [evaluateArt7Seriousness]

/-! ## 五、计算基数顺位、合理开支剔除与法定赔偿绝对排除（第 8 条） -/

/--
第 8 条第 1 款主基数查明状态（已剔除维权合理开支）：
- `ascertained amountFen`：原告实际损失、被告违法所得或侵权获利已查明（单位：分）；
- `hardToCompute`：前三项均难以计算，允许进入第 8 条第 2 款参照许可使用费。
-/
inductive PrimaryBaseState where
  | ascertained (amountFen : Nat)
  | hardToCompute
  deriving DecidableEq, Repr

/-- 第 8 条已确定的合法计算基数来源（绝对不含法定赔偿）。 -/
inductive DeterminedBase where
  | fromPrimary (amountFen : Nat)
  | fromLicenseReference (amountFen : Nat)
  deriving DecidableEq, Repr

/-- 读取合法计算基数金额（分）。 -/
def DeterminedBase.amountFen : DeterminedBase → Nat
  | .fromPrimary a => a
  | .fromLicenseReference a => a

/--
第 8 条基数确定规则：
1. 若主基数（实际损失/违法所得/侵权获利，不含合理开支）已查明且为正，优先采用主基数；
2. 若主基数已查明为 0，则无正额惩罚性赔偿基数，返回 `none`（不得越过第 1 款转用许可使用费）；
3. 仅在主基数三项均难以计算时，方可参照权利许可使用费合理确定正额基数（第 8 条第 2 款）；
4. **法定赔偿数额（`statutoryDamagesFen`）在任何情形下均不得作为惩罚性赔偿的计算基数（第 8 条第 3 款）**。
-/
def determineBase (primary : PrimaryBaseState) (licenseRefFen : Option Nat)
    (_statutoryDamagesFen : Option Nat) : Option DeterminedBase :=
  match primary with
  | .ascertained amt =>
    if amt > 0 then some (.fromPrimary amt) else none
  | .hardToCompute =>
    match licenseRefFen with
    | some ref => if ref > 0 then some (.fromLicenseReference ref) else none
    | none => none

/-- 第 8 条第 3 款不变性定理：无论法定赔偿数额是否存在或取何值，对惩罚性赔偿计算基数的确定毫无影响。 -/
theorem art8_statutory_damages_invariant (primary : PrimaryBaseState)
    (licenseRef : Option Nat) (s1 s2 : Option Nat) :
    determineBase primary licenseRef s1 = determineBase primary licenseRef s2 := by
  rfl

/-- 第 8 条第 3 款隔离定理：主基数难以计算且无许可使用费参照时，即便法定赔偿数额任意高，仍不得产生惩罚性赔偿基数。 -/
theorem art8_statutory_only_returns_none (s : Nat) :
    determineBase .hardToCompute none (some s) = none := by
  rfl

/-- 第 8 条第 1 款优先性定理：已查明正额主基数时，直接采用主基数，不受许可使用费或法定赔偿影响。 -/
theorem art8_primary_precedes_license (amt : Nat) (h : amt > 0)
    (licenseRef statutory : Option Nat) :
    determineBase (.ascertained amt) licenseRef statutory = some (.fromPrimary amt) := by
  simp [determineBase, h]

/-- 第 8 条防御性边界：已查明主基数为 0 时返回 `none`，不得静默回退至许可使用费。 -/
theorem art8_zero_ascertained_no_fallback (licenseRef statutory : Option Nat) :
    determineBase (.ascertained 0) licenseRef statutory = none := by
  rfl

/-- 第 8 条第 2 款充要定理：参照许可使用费确定基数，当且仅当主基数均难以计算且许可使用费参照基数为正。 -/
theorem art8_license_fallback_iff (primary : PrimaryBaseState)
    (licenseRef statutory : Option Nat) (r : Nat) :
    determineBase primary licenseRef statutory = some (.fromLicenseReference r) ↔
      primary = .hardToCompute ∧ licenseRef = some r ∧ r > 0 := by
  cases primary with
  | ascertained amt =>
    by_cases h : amt > 0 <;> simp [determineBase, h]
  | hardToCompute =>
    cases licenseRef with
    | none => simp [determineBase]
    | some ref =>
      by_cases h : ref > 0
      · simp [determineBase, h]
        intro heq; subst heq; exact h
      · simp [determineBase, h]
        intro heq; subst heq; omega

/-- 第 8 条基数合法输出恒为正数。 -/
theorem art8_determined_base_pos (primary : PrimaryBaseState)
    (licenseRef statutory : Option Nat) (b : DeterminedBase)
    (h : determineBase primary licenseRef statutory = some b) :
    b.amountFen > 0 := by
  cases primary with
  | ascertained amt =>
    by_cases hp : amt > 0
    · simp [determineBase, hp] at h
      subst h
      exact hp
    · simp [determineBase, hp] at h
  | hardToCompute =>
    cases licenseRef with
    | none => simp [determineBase] at h
    | some ref =>
      by_cases hp : ref > 0
      · simp [determineBase, hp] at h
        subst h
        exact hp
      · simp [determineBase, hp] at h

/-! ## 六、非整数有理数倍数、总额 5 倍上限、合理开支外置与防放大定理（第 8、11、12、13 条） -/

/--
精确非负有理数倍数 `num / den`（第 11 条：“惩罚性赔偿的倍数在法定范围内确定，可以不是整数”）。
例如 1.5 倍表示为 `⟨3, 2⟩`，2.5 倍表示为 `⟨5, 2⟩`，5 倍表示为 `⟨5, 1⟩`。
-/
structure RatMultiplier where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- 合法总倍数前提：分母为正，且赔偿总额倍数至少为 1 倍基数（`num ≥ den`）。 -/
def RatMultiplier.validTotal (m : RatMultiplier) : Bool :=
  m.den > 0 && m.num ≥ m.den

/-- 是否未超过第 12 条 5 倍总额上限（精确整数交叉相乘：`num ≤ 5 * den`）。 -/
def RatMultiplier.withinFiveCap (m : RatMultiplier) : Bool :=
  m.den > 0 && m.num ≤ 5 * m.den

/--
按第 12 条对赔偿总额倍数施加 5 倍法定封顶：
- 分母为 0 或总额倍数小于 1 倍时返回 `none`（防御性拦截）；
- 未超过 5 倍时保持原非整数/整数倍数；
- 超过 5 倍时严格截断为 `5/1`。
-/
def capTotalMultiplierAtFive (m : RatMultiplier) : Option RatMultiplier :=
  if m.den == 0 || m.num < m.den then
    none
  else if m.num ≤ 5 * m.den then
    some m
  else
    some ⟨5, 1⟩

/--
将“1 倍填平补偿 + 附加惩罚倍数 `p`”换算为赔偿总额倍数 `1 + p`（供对照传统“1 + 5 = 6 倍”争议口径与第 12 条 5 倍总额封顶）。
若 `p.den = 0` 则返回 `none`。
-/
def totalMultiplierFromAdditive (punitiveIncrement : RatMultiplier) : Option RatMultiplier :=
  if punitiveIncrement.den == 0 then
    none
  else
    some ⟨punitiveIncrement.den + punitiveIncrement.num, punitiveIncrement.den⟩

/-- 精确有理数金额（单位：分，代表 `num / den` 分，零浮点、零隐式截断）。 -/
structure ExactFen where
  num : Nat
  den : Nat
  deriving DecidableEq, Repr

/-- 整数分转精确有理数金额。 -/
def ExactFen.ofNat (fen : Nat) : ExactFen := ⟨fen, 1⟩

/-- 在精确有理数金额之外另行加上整数分（用于第 12 条在 5 倍总额之外另行计算合理开支）。 -/
def ExactFen.addNat (a : ExactFen) (extraFen : Nat) : ExactFen :=
  ⟨a.num + extraFen * a.den, a.den⟩

/-- 精确有理数金额 `≤` 关系（要求双方分母为正，以交叉相乘定义，零误差）。 -/
def ExactFen.le (a b : ExactFen) : Prop :=
  a.den > 0 ∧ b.den > 0 ∧ a.num * b.den ≤ b.num * a.den

/-- 精确有理数金额 `<` 关系（要求双方分母为正，以交叉相乘定义，零误差）。 -/
def ExactFen.lt (a b : ExactFen) : Prop :=
  a.den > 0 ∧ b.den > 0 ∧ a.num * b.den < b.num * a.den

/-- 当且仅当 `den > 0` 且分子可被分母整除时，返回精确整分金额；不可整除时显式返回 `none` 而不静默取整。 -/
def ExactFen.exactWholeFen (a : ExactFen) : Option Nat :=
  if a.den > 0 && a.num % a.den == 0 then
    some (a.num / a.den)
  else
    none

/-- 第 8、11、12 条综合判赔计算结果。 -/
structure PunitiveAward where
  /-- 实际适用的封顶后总倍数（`1 ≤ effectiveMultiplier ≤ 5`）。 -/
  effectiveMultiplier : RatMultiplier
  /-- 适用惩罚性赔偿确定的赔偿数额总额（第 12 条前句，最高为 `5 × 基数`，不含合理开支）。 -/
  cappedDamages : ExactFen
  /-- 权利人为制止侵权行为所支付的合理开支（第 8 条第 1 款、第 12 条后句，在总额之外另行计算）。 -/
  reasonableExpensesFen : Nat
  /-- 最终判赔合计：`cappedDamages + reasonableExpensesFen`。 -/
  grandTotal : ExactFen
  /-- 是否因请求/拟定倍数超过 5 倍而触发第 12 条封顶截断。 -/
  cappedByArt12 : Bool
  deriving DecidableEq, Repr

/--
第 8、11、12 条判赔核心计算函数：
- 若基数为 0 或倍数不合法（`den = 0` 或 `< 1` 倍），返回 `none`；
- 否则先按第 12 条前句将赔偿数额总额封顶于 `5 × 基数`，再按第 12 条后句将 `reasonableExpensesFen` 另行计入总判赔。
-/
def computePunitiveAward (baseFen : Nat) (m : RatMultiplier)
    (reasonableExpensesFen : Nat) : Option PunitiveAward :=
  if baseFen == 0 then
    none
  else
    match capTotalMultiplierAtFive m with
    | none => none
    | some cm =>
      let damages : ExactFen := ⟨baseFen * cm.num, cm.den⟩
      let total : ExactFen := damages.addNat reasonableExpensesFen
      some {
        effectiveMultiplier := cm
        cappedDamages := damages
        reasonableExpensesFen := reasonableExpensesFen
        grandTotal := total
        cappedByArt12 := decide (m.num > 5 * m.den)
      }

/-- 错误对照函数：若违反第 8 条第 1 款将合理开支混入基数后再乘以倍数 `m`（未超 5 倍）所得总额。 -/
def erroneousFoldedTotal (baseFen reasonableExpensesFen : Nat) (m : RatMultiplier) : ExactFen :=
  ⟨(baseFen + reasonableExpensesFen) * m.num, m.den⟩

/-- 第 11 条防御性定理：分母为 0 的非法倍数恒被拒绝。 -/
theorem art11_zero_den_rejected (baseFen num exp : Nat) :
    computePunitiveAward baseFen ⟨num, 0⟩ exp = none := by
  by_cases hb : baseFen == 0 <;> simp [computePunitiveAward, capTotalMultiplierAtFive, hb]

/-- 防御性定理：总倍数严格小于 1 倍（`num < den`）时恒被拒绝。 -/
theorem art11_sub_unit_multiplier_rejected (baseFen : Nat) (m : RatMultiplier) (exp : Nat)
    (hlt : m.num < m.den) :
    computePunitiveAward baseFen m exp = none := by
  by_cases hb : baseFen == 0
  · simp [computePunitiveAward, hb]
  · simp [computePunitiveAward, capTotalMultiplierAtFive, hb, hlt]

/-- 防御性定理：计算基数为 0 时恒返回 `none`，不产生正额惩罚性赔偿。 -/
theorem art12_zero_base_rejected (m : RatMultiplier) (exp : Nat) :
    computePunitiveAward 0 m exp = none := by
  rfl

/-- 第 12 条核心全称上限守恒定理：任意合法输入下，赔偿数额总额恒不超过计算基数的 5 倍（精确有理数不等式）。 -/
theorem art12_capped_damages_le_five_base (baseFen : Nat) (m : RatMultiplier) (exp : Nat)
    (aw : PunitiveAward) (h : computePunitiveAward baseFen m exp = some aw) :
    ExactFen.le aw.cappedDamages (ExactFen.ofNat (5 * baseFen)) := by
  unfold computePunitiveAward at h
  by_cases hb : baseFen == 0
  · simp [hb] at h
  · simp [hb] at h
    unfold capTotalMultiplierAtFive at h
    by_cases hbad : m.den == 0 || m.num < m.den
    · simp [hbad] at h
    · simp [hbad] at h
      have hden_pos : m.den > 0 := by
        cases hzd : (m.den == 0)
        · simp [beq_eq_false_iff_ne] at hzd; omega
        · simp [hzd] at hbad
      by_cases hcap : m.num ≤ 5 * m.den
      · simp [hcap] at h
        subst h
        refine ⟨hden_pos, Nat.zero_lt_one, ?_⟩
        simp only [ExactFen.ofNat, Nat.mul_one]
        have hmul : baseFen * m.num ≤ baseFen * (5 * m.den) := Nat.mul_le_mul_left baseFen hcap
        have hassoc : baseFen * (5 * m.den) = 5 * baseFen * m.den := by
          rw [← Nat.mul_assoc, Nat.mul_comm baseFen 5]
        omega
      · simp [hcap] at h
        subst h
        refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
        simp only [ExactFen.ofNat, Nat.mul_one]
        rw [Nat.mul_comm]
        exact Nat.le_refl _

/-- 第 12 条下界定理：任意合法输入下，赔偿数额总额恒不低于 1 倍计算基数。 -/
theorem art12_capped_damages_ge_one_base (baseFen : Nat) (m : RatMultiplier) (exp : Nat)
    (aw : PunitiveAward) (h : computePunitiveAward baseFen m exp = some aw) :
    ExactFen.le (ExactFen.ofNat baseFen) aw.cappedDamages := by
  unfold computePunitiveAward at h
  by_cases hb : baseFen == 0
  · simp [hb] at h
  · simp [hb] at h
    unfold capTotalMultiplierAtFive at h
    by_cases hbad : m.den == 0 || m.num < m.den
    · simp [hbad] at h
    · simp [hbad] at h
      have hden_pos : m.den > 0 := by
        cases hzd : (m.den == 0)
        · simp [beq_eq_false_iff_ne] at hzd; omega
        · simp [hzd] at hbad
      have hge : m.den ≤ m.num := by
        have hnotlt : ¬ m.num < m.den := by
          intro hlt
          have : (m.den == 0 || m.num < m.den) = true := by simp [hlt]
          exact hbad this
        omega
      by_cases hcap : m.num ≤ 5 * m.den
      · simp [hcap] at h
        subst h
        refine ⟨Nat.zero_lt_one, hden_pos, ?_⟩
        simp only [ExactFen.ofNat, Nat.mul_one]
        exact Nat.mul_le_mul_left baseFen hge
      · simp [hcap] at h
        subst h
        refine ⟨Nat.zero_lt_one, Nat.zero_lt_one, ?_⟩
        simp only [ExactFen.ofNat, Nat.mul_one]
        omega

/-- 第 12 条后句合理开支外置定理：满 5 倍封顶时，最终判赔合计严格高于 5 倍基数，当且仅当维权合理开支为正。 -/
theorem art12_grand_total_exceeds_five_base_at_cap_iff
    (baseFen exp : Nat) (m : RatMultiplier) (aw : PunitiveAward)
    (h : computePunitiveAward baseFen m exp = some aw)
    (hat : m.num ≥ 5 * m.den) :
    ExactFen.lt (ExactFen.ofNat (5 * baseFen)) aw.grandTotal ↔ exp > 0 := by
  unfold computePunitiveAward at h
  by_cases hb : baseFen == 0
  · simp [hb] at h
  · simp [hb] at h
    unfold capTotalMultiplierAtFive at h
    by_cases hbad : m.den == 0 || m.num < m.den
    · simp [hbad] at h
    · simp [hbad] at h
      have hden_pos : m.den > 0 := by
        cases hzd : (m.den == 0)
        · simp [beq_eq_false_iff_ne] at hzd; omega
        · simp [hzd] at hbad
      by_cases hcap : m.num ≤ 5 * m.den
      · have heq : m.num = 5 * m.den := by omega
        simp [hcap] at h
        subst h
        simp only [ExactFen.lt, ExactFen.ofNat, ExactFen.addNat, Nat.mul_one]
        constructor
        · rintro ⟨_, _, hlt⟩
          have hbase : baseFen * m.num = 5 * baseFen * m.den := by
            rw [heq, ← Nat.mul_assoc, Nat.mul_comm baseFen 5]
          rw [hbase] at hlt
          have : exp * m.den > 0 := by omega
          exact Nat.pos_of_mul_pos_right this
        · intro hexp
          refine ⟨Nat.zero_lt_one, hden_pos, ?_⟩
          have hbase : baseFen * m.num = 5 * baseFen * m.den := by
            rw [heq, ← Nat.mul_assoc, Nat.mul_comm baseFen 5]
          rw [hbase]
          have hprod : exp * m.den > 0 := Nat.mul_pos hexp hden_pos
          omega
      · simp [hcap] at h
        subst h
        simp only [ExactFen.lt, ExactFen.ofNat, ExactFen.addNat, Nat.mul_one]
        constructor
        · rintro ⟨_, _, hlt⟩
          rw [Nat.mul_comm baseFen 5] at hlt
          omega
        · intro hexp
          refine ⟨by omega, by omega, ?_⟩
          rw [Nat.mul_comm baseFen 5]
          omega

/--
第 8 条第 1 款 × 第 12 条防放大核心全称定理：
对任意正基数 `baseFen > 0`、正合理开支 `exp > 0` 及严格大于 1 倍且未超 5 倍的任意合法倍数 `m`（可非整数），
若错误地将合理开支混入基数再乘以倍数，所得总额严格大于依法外置合理开支的合法总额（多算 `(m - 1) × exp`）。
-/
theorem art8_art12_expenses_anti_amplification
    (baseFen exp : Nat) (m : RatMultiplier) (aw : PunitiveAward)
    (hbase : baseFen > 0) (hexp : exp > 0)
    (hden : m.den > 0) (hgt1 : m.num > m.den) (hle5 : m.num ≤ 5 * m.den)
    (h : computePunitiveAward baseFen m exp = some aw) :
    ExactFen.lt aw.grandTotal (erroneousFoldedTotal baseFen exp m) := by
  have hbne : (baseFen == 0) = false := by
    simp [beq_eq_false_iff_ne]
    omega
  have hdenne : (m.den == 0) = false := by
    simp [beq_eq_false_iff_ne]
    omega
  have hnotlt : ¬ m.num < m.den := by omega
  simp [computePunitiveAward, capTotalMultiplierAtFive, hbne, hdenne, hnotlt, hle5] at h
  subst h
  refine ⟨hden, hden, ?_⟩
  simp only [ExactFen.addNat, erroneousFoldedTotal]
  rw [Nat.add_mul baseFen exp m.num]
  have hdiff : exp * m.den < exp * m.num := Nat.mul_lt_mul_of_pos_left hgt1 hexp
  have hlt1 : baseFen * m.num + exp * m.den < baseFen * m.num + exp * m.num := by omega
  exact Nat.mul_lt_mul_of_pos_right hlt1 hden

/-- 第 12 条消解“1 倍补偿 + 5 倍惩罚 = 6 倍”口径分歧全称定理：任何附加惩罚倍数 `p > 4`（如 4.5 倍或 5 倍）换算为总额 `1 + p` 后均触发第 12 条 5 倍封顶截断。 -/
theorem art12_additive_gt_four_capped_to_five (p : RatMultiplier) (hden : p.den > 0)
    (hgt4 : p.num > 4 * p.den) :
    ∃ tm, totalMultiplierFromAdditive p = some tm ∧
      capTotalMultiplierAtFive tm = some ⟨5, 1⟩ := by
  have hdenne : (p.den == 0) = false := by
    simp [beq_eq_false_iff_ne]
    omega
  refine ⟨⟨p.den + p.num, p.den⟩, ?_, ?_⟩
  · simp [totalMultiplierFromAdditive, hdenne]
  · have hnotlt : ¬ p.den + p.num < p.den := by omega
    have hgt5 : ¬ p.den + p.num ≤ 5 * p.den := by omega
    simp [capTotalMultiplierAtFive, hdenne, hnotlt, hgt5]

/-- 第 11 条精确整分守恒：不可整除的非整数倍数（如 100 分 × `4/3`）显式保留分数表示，`exactWholeFen` 返回 `none` 而不静默截断。 -/
theorem art11_indivisible_exact_whole_fen_none :
    ExactFen.exactWholeFen ⟨400, 3⟩ = none := by
  decide

/-! ## 七、行政罚款或刑事罚金执行完毕的倍数考量门控（第 13 条） -/

/-- 第 13 条行政罚款或刑事罚金考量结论。 -/
inductive FineConsideration where
  /-- 符合“同一侵权行为 + 已处以罚款或罚金 + 执行完毕”，确定惩罚性赔偿倍数时应予考虑（但不免除惩罚性赔偿适用资格）。 -/
  | mustConsiderInMultiplier
  /-- 未齐备第 13 条三项前提（非同一行为、未处以罚金/罚款、或尚未执行完毕），不触发本条强制考量义务。 -/
  | notTriggered
  deriving DecidableEq, Repr

/-- 第 13 条判定函数：“因同一侵权行为已经被处以罚款或者罚金且执行完毕的，人民法院在确定惩罚性赔偿的倍数时应予考虑。” -/
def evaluateArt13Fine (sameInfringementAct fineOrPenaltyImposed fineExecutedInFull : Bool) :
    FineConsideration :=
  if sameInfringementAct && fineOrPenaltyImposed && fineExecutedInFull then
    .mustConsiderInMultiplier
  else
    .notTriggered

/-- 第 13 条充要定理：触发确定倍数时应予考虑之义务，当且仅当同时满足同一侵权行为、已处以罚款或罚金、且执行完毕。 -/
theorem art13_fine_consideration_iff (sameAct imposed executed : Bool) :
    evaluateArt13Fine sameAct imposed executed = .mustConsiderInMultiplier ↔
      sameAct = true ∧ imposed = true ∧ executed = true := by
  cases sameAct <;> cases imposed <;> cases executed <;> simp [evaluateArt13Fine]

/-- 第 13 条关键边界：虽已处以罚款或罚金但尚未执行完毕的，不触发第 13 条强制考量义务。 -/
theorem art13_unexecuted_fine_not_triggered (sameAct imposed : Bool) :
    evaluateArt13Fine sameAct imposed false = .notTriggered := by
  cases sameAct <;> cases imposed <;> rfl

/-! ## 八、端到端综合核验与反空洞具体算例锚 -/

/-- 全链条综合请求输入（汇总第 1–8、11–14 条）。 -/
structure IpPunitiveCase where
  adjudicationDate : Nat
  isRetrial : Bool
  priorEffectiveJudgmentDate : Option Nat
  substantive : SubstantiveElements
  procedure : ProceduralRequest
  primaryBase : PrimaryBaseState
  licenseRefFen : Option Nat
  statutoryDamagesFen : Option Nat
  requestedMultiplier : RatMultiplier
  reasonableExpensesFen : Nat
  sameActFined : Bool
  fineImposed : Bool
  fineExecutedInFull : Bool
  deriving DecidableEq, Repr

/-- 全链条核验综合结果。 -/
inductive IpPunitiveVerdict where
  | timeEffectUndetermined
  | interpNotApplicable (status : TimeEffectStatus)
  | proceduralBlocked (disp : ProceduralDisposition)
  | substantiveRejected
  | noLawfulBase
  | invalidMultiplier
  | awarded (base : DeterminedBase) (award : PunitiveAward) (fineFactor : FineConsideration)
  deriving DecidableEq, Repr

/-- 端到端全链条核验入口（严格按时间效力 → 程序时点 → 实质要件 → 基数顺位 → 倍数封顶与合理开支外置 → 第 13 条罚款考量顺序执行）。 -/
def evaluateIpPunitiveCase (c : IpPunitiveCase) : IpPunitiveVerdict :=
  match evaluateTimeEffect c.adjudicationDate c.isRetrial c.priorEffectiveJudgmentDate with
  | none => .timeEffectUndetermined
  | some .notYetInForce => .interpNotApplicable .notYetInForce
  | some .excludedPreEffectiveFinalRetrial => .interpNotApplicable .excludedPreEffectiveFinalRetrial
  | some .applicable =>
    match evaluateProcedure c.procedure with
    | .proceed | .notBarredByArt4 =>
      if !substantiveGateOk c.substantive then
        .substantiveRejected
      else
        match determineBase c.primaryBase c.licenseRefFen c.statutoryDamagesFen with
        | none => .noLawfulBase
        | some base =>
          match computePunitiveAward base.amountFen c.requestedMultiplier c.reasonableExpensesFen with
          | none => .invalidMultiplier
          | some aw =>
            let fineFactor := evaluateArt13Fine c.sameActFined c.fineImposed c.fineExecutedInFull
            .awarded base aw fineFactor
    | otherDisp => .proceduralBlocked otherDisp

/-- 端到端守恒定理：凡经全链条核验作出 `awarded` 结论的案件，其赔偿总额恒不超过 5 倍基数且法定赔偿数额未介入基数确定。 -/
theorem end_to_end_award_respects_five_cap (c : IpPunitiveCase)
    (b : DeterminedBase) (aw : PunitiveAward) (ff : FineConsideration)
    (h : evaluateIpPunitiveCase c = .awarded b aw ff) :
    ExactFen.le aw.cappedDamages (ExactFen.ofNat (5 * b.amountFen)) := by
  unfold evaluateIpPunitiveCase at h
  cases hte : evaluateTimeEffect c.adjudicationDate c.isRetrial c.priorEffectiveJudgmentDate with
  | none => simp [hte] at h
  | some st =>
    cases st with
    | notYetInForce => simp [hte] at h
    | excludedPreEffectiveFinalRetrial => simp [hte] at h
    | applicable =>
      simp [hte] at h
      cases hp : evaluateProcedure c.procedure <;> simp [hp] at h
      · cases hs : substantiveGateOk c.substantive <;> simp [hs] at h
        cases hb : determineBase c.primaryBase c.licenseRefFen c.statutoryDamagesFen with
        | none => simp [hb] at h
        | some base =>
          simp [hb] at h
          cases ha : computePunitiveAward base.amountFen c.requestedMultiplier c.reasonableExpensesFen with
          | none => simp [ha] at h
          | some award =>
            simp [ha] at h
            rcases h with ⟨rfl, rfl, _⟩
            exact art12_capped_damages_le_five_base base.amountFen c.requestedMultiplier c.reasonableExpensesFen award ha
      · cases hs : substantiveGateOk c.substantive <;> simp [hs] at h
        cases hb : determineBase c.primaryBase c.licenseRefFen c.statutoryDamagesFen with
        | none => simp [hb] at h
        | some base =>
          simp [hb] at h
          cases ha : computePunitiveAward base.amountFen c.requestedMultiplier c.reasonableExpensesFen with
          | none => simp [ha] at h
          | some award =>
            simp [ha] at h
            rcases h with ⟨rfl, rfl, _⟩
            exact art12_capped_damages_le_five_base base.amountFen c.requestedMultiplier c.reasonableExpensesFen award ha

/-- 反空洞具体算例锚 #1（第 8、11、12 条）：基数 100,000 元（10,000,000 分）、非整数倍数 1.5 倍（3/2）、合理开支 20,000 元（2,000,000 分），
合法赔偿总额 150,000 元、总判赔 170,000 元；错误将合理开支混入基数将虚增至 180,000 元（多算 10,000 元）。 -/
theorem art11_non_integer_multiplier_concrete :
    (computePunitiveAward 10_000_000 ⟨3, 2⟩ 2_000_000).map (fun a => a.cappedDamages.exactWholeFen) = some (some 15_000_000) ∧
    (computePunitiveAward 10_000_000 ⟨3, 2⟩ 2_000_000).map (fun a => a.grandTotal.exactWholeFen) = some (some 17_000_000) ∧
    (computePunitiveAward 10_000_000 ⟨3, 2⟩ 2_000_000).map (fun a => a.cappedByArt12) = some false ∧
    (erroneousFoldedTotal 10_000_000 2_000_000 ⟨3, 2⟩).exactWholeFen = some 18_000_000 := by
  decide

/-- 反空洞具体算例锚 #2（第 12 条 5 倍封顶与“1+5=6 倍”消解）：基数 100,000 元 + 合理开支 20,000 元，
5 倍不截断、5.5 倍截断至 5 倍、传统“1+5=6 倍”截断至 5 倍，三者总判赔均为 520,000 元（52,000,000 分）。 -/
theorem art12_five_cap_and_additive_cliff_concrete :
    (computePunitiveAward 10_000_000 ⟨5, 1⟩ 2_000_000).map (fun a => (a.cappedByArt12, a.grandTotal.exactWholeFen)) =
      some (false, some 52_000_000) ∧
    (computePunitiveAward 10_000_000 ⟨11, 2⟩ 2_000_000).map (fun a => (a.cappedByArt12, a.grandTotal.exactWholeFen)) =
      some (true, some 52_000_000) ∧
    (totalMultiplierFromAdditive ⟨5, 1⟩ >>= fun tm =>
      computePunitiveAward 10_000_000 tm 2_000_000).map (fun a => (a.cappedByArt12, a.grandTotal.exactWholeFen)) =
      some (true, some 52_000_000) ∧
    computePunitiveAward 10_000_000 ⟨3, 0⟩ 2_000_000 = none ∧
    computePunitiveAward 10_000_000 ⟨1, 2⟩ 2_000_000 = none ∧
    computePunitiveAward 0 ⟨3, 2⟩ 2_000_000 = none := by
  decide

/-- 反空洞具体算例锚 #3（第 8 条基数顺位与法定赔偿隔离）：法定赔偿 500 万元无法作为基数；主基数为 0 不回退至许可使用费；三项均难计算时参照许可使用费成立。 -/
theorem art8_base_hierarchy_concrete :
    determineBase (.ascertained 10_000_000) (some 8_000_000) (some 500_000_000) = some (.fromPrimary 10_000_000) ∧
    determineBase (.ascertained 0) (some 8_000_000) (some 500_000_000) = none ∧
    determineBase .hardToCompute (some 8_000_000) (some 500_000_000) = some (.fromLicenseReference 8_000_000) ∧
    determineBase .hardToCompute none (some 500_000_000) = none := by
  decide

/-- 反空洞具体算例锚 #4（第 6、7、13 条与全链条端到端对照）。 -/
theorem art6_art7_art13_and_pipeline_concrete :
    evaluateArt6Intent true false = .mayFindIntent ∧
    evaluateArt6Intent true true = .presumptionRebutted ∧
    evaluateArt7Seriousness true = .shallFindSerious ∧
    evaluateArt13Fine true true false = .notTriggered ∧
    evaluateArt13Fine true true true = .mustConsiderInMultiplier ∧
    evaluateIpPunitiveCase {
      adjudicationDate := 20260515
      isRetrial := false
      priorEffectiveJudgmentDate := none
      substantive := ⟨true, true, .tradeSecret, true, true, true, true, true⟩
      procedure := .addedFirstInstanceBeforeDebateEnd
      primaryBase := .ascertained 10_000_000
      licenseRefFen := none
      statutoryDamagesFen := some 500_000_000
      requestedMultiplier := ⟨5, 2⟩
      reasonableExpensesFen := 2_000_000
      sameActFined := true
      fineImposed := true
      fineExecutedInFull := true
    } = .awarded (.fromPrimary 10_000_000) {
      effectiveMultiplier := ⟨5, 2⟩
      cappedDamages := ⟨50_000_000, 2⟩
      reasonableExpensesFen := 2_000_000
      grandTotal := ⟨54_000_000, 2⟩
      cappedByArt12 := false
    } .mustConsiderInMultiplier := by
  decide

/-- 审计可执行入口示范输出（供 `lake exe cnlaw-audit` 调用）。 -/
def demoOutput : IO Unit := do
  let aw15 := computePunitiveAward 10_000_000 ⟨3, 2⟩ 2_000_000
  let aw60 := totalMultiplierFromAdditive ⟨5, 1⟩ >>= fun tm =>
    computePunitiveAward 10_000_000 tm 2_000_000
  let noStatBase := determineBase .hardToCompute none (some 500_000_000)
  IO.println "【知识产权惩罚性赔偿司法解释（法释〔2026〕7 号）核验】"
  IO.println s!"  基数 100,000 元 × 1.5 倍（3/2）+ 合理开支 20,000 元 => 合法判赔(分): {repr (aw15.map (fun a => a.grandTotal.exactWholeFen))}（混入开支误算为 {repr (erroneousFoldedTotal 10_000_000 2_000_000 ⟨3, 2⟩).exactWholeFen}）"
  IO.println s!"  基数 100,000 元按“1+5=6倍”换算 + 合理开支 20,000 元 => 第12条5倍封顶后判赔(分): {repr (aw60.map (fun a => (a.cappedByArt12, a.grandTotal.exactWholeFen)))}"
  IO.println s!"  第8条第3款隔离：仅法定赔偿 500 万元时的惩罚性赔偿基数 => {repr noStatBase}"

end CnLaw.Semantics.IpPunitiveDamages

