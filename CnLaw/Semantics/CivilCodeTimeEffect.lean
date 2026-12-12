import CnLaw.Kernel.DatedReference

/-!
# CnLaw.Semantics.CivilCodeTimeEffect — 《民法典》时间效力司法解释深度形式化

对应官方固定语料：`corpus/civil_code_time_effect.md`
（《最高人民法院关于适用〈中华人民共和国民法典〉时间效力的若干规定》，法释〔2020〕15号，
自 `2021-01-01` 起施行）。

本模块将时间效力司法解释从“文字备注”升级为可执行 Lean 4 规则模型，覆盖：
1. **终审再审不溯及红线（第 5 条、第 28 条）**：民法典施行前已终审的再审案件严格不适用民法典，
   优先于一般溯及与具体溯及规则；
2. **一般时际路由（第 1–4 条）**：施行后事实适用民法典；跨越施行日的持续事实原则上适用民法典；
   施行前事实原则上适用旧法，但满足第 2 条“三更有利”有利溯及、第 3 条空白填补溯及（且无三项禁止情形）、
   或第 4 条原则性旧法+民法典具体说理规则时按对应分支处理；
3. **具体溯及与衔接边界（第 8、14–15、20、21、23、25、27 条）**：
   - 第 8 条：施行前成立但依旧法无效、依民法典有效的合同，适用民法典救济有效；
   - 第 14、15 条：侄甥代位继承与打印遗嘱溯及适用，以“遗产尚未在施行前处理完毕”为硬前提；
   - 第 20 条：跨施行日履行的合同按争议发生时段切分（施行前履行争议适用旧法，施行后适用民法典）；
   - 第 23 条：跨法时期公证遗嘱与新遗嘱抵触的适用边界——施行前立公证遗嘱、施行后立新遗嘱
     明确适用民法典第 1142 条第 3 款；若公证遗嘱与抵触新遗嘱**均立于施行前**而立遗嘱人死亡于施行后，
     第 23 条文义未直接覆盖，显式区分旧法公证优先与民法典最后遗嘱两种口径（`interpretiveGap`）；
   - 第 25 条：无约定且未催告的解除权一年期间起算切分（施行前知悉自 `2021-01-01` 起算一年；
     施行后知悉适用民法典第 564 条第 2 款）；
   - 第 27 条：保证期间过渡衔接（约定不明且至施行日不满 2 年适用 2 年；无约定且不满 6 个月适用 6 个月）。
-/

namespace CnLaw.Semantics.CivilCodeTimeEffect

/-- 《民法典》及法释〔2020〕15号施行日期：`2021-01-01`。 -/
def commencementDay : CnLaw.DatedReference.Day := 20210101

/-- 法律事实相对民法典施行日（`2021-01-01`）的时间位置。 -/
inductive FactTiming where
  | afterCommencement        -- 第1条第1款：施行后的法律事实
  | beforeCommencement       -- 第1条第2款：施行前的法律事实
  | spanningCommencement     -- 第1条第3款：施行前发生并持续至施行后
  deriving DecidableEq, Repr

/-- 时际法律适用路由结果。 -/
inductive GoverningRegime where
  | civilCode                -- 直接适用民法典
  | oldLaw                   -- 适用当时的法律、司法解释
  | oldLawWithCodeReasoning  -- 第4条：适用当时原则性规定，可依民法典具体规定裁判说理
  deriving DecidableEq, Repr

/-- 当时法律、司法解释就该事项的规范供给状态（第 2–4 条）。 -/
inductive OldLawState where
  | specificRule             -- 第2条：当时法律、司法解释有规定
  | gap                      -- 第3条：当时法律、司法解释没有规定而民法典有规定
  | principleOnly            -- 第4条：当时法律、司法解释仅有原则性规定而民法典有具体规定
  deriving DecidableEq, Repr

/-- 一般时际路由的事实输入（第 1–5 条）。 -/
structure GeneralCase where
  finalBeforeCommencement : Bool  -- 第5条：施行前已终审（现申请再审或审监再审）
  timing : FactTiming
  oldLawState : OldLawState
  /-- 第2条三项累积有利要件：更有利于保护合法权益 ∧ 维护社会经济秩序 ∧ 弘扬核心价值观。 -/
  art2BeneficialAllThree : Bool := false
  /-- 第3条三项除外情形之一：明显减损合法权益 ∨ 增加法定义务 ∨ 背离合理预期。 -/
  art3AnyAdverseBar : Bool := false
  /-- 第1条第2、3款但书：法律、司法解释另有特别规定（交由具体条款处理）。 -/
  specialOverrideToCode : Bool := false
  specialOverrideToOld : Bool := false
  deriving DecidableEq, Repr

/-- 一般时际法律适用决策函数（第 1–5 条）。 -/
def resolveGeneral (c : GeneralCase) : GoverningRegime :=
  if c.finalBeforeCommencement then
    .oldLaw
  else
    match c.timing with
    | .afterCommencement => .civilCode
    | .spanningCommencement =>
      if c.specialOverrideToOld then .oldLaw else .civilCode
    | .beforeCommencement =>
      if c.specialOverrideToCode then
        .civilCode
      else
        match c.oldLawState with
        | .specificRule =>
          if c.art2BeneficialAllThree then .civilCode else .oldLaw
        | .gap =>
          if c.art3AnyAdverseBar then .oldLaw else .civilCode
        | .principleOnly => .oldLawWithCodeReasoning

/-- 第 5 条硬红线：只要施行前已终审，再审案件一律不适用民法典（不受第 2、3 条及具体溯及影响）。 -/
theorem art5_final_judgment_retrial_always_old (c : GeneralCase)
    (h : c.finalBeforeCommencement = true) :
    resolveGeneral c = .oldLaw := by
  simp [resolveGeneral, h]

/-- 第 1 条第 1 款：非施行前终审案件，施行后法律事实恒适用民法典。 -/
theorem art1_para1_after_always_code (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hafter : c.timing = .afterCommencement) :
    resolveGeneral c = .civilCode := by
  simp [resolveGeneral, hnotfinal, hafter]

/-- 第 2 条：施行前事实且旧法有具体规定且无特别溯及的，适用民法典当且仅当满足“三更有利”。 -/
theorem art2_beneficial_retroactivity_iff (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hbefore : c.timing = .beforeCommencement)
    (hspec : c.oldLawState = .specificRule)
    (hnoOverride : c.specialOverrideToCode = false) :
    resolveGeneral c = .civilCode ↔ c.art2BeneficialAllThree = true := by
  simp [resolveGeneral, hnotfinal, hbefore, hspec, hnoOverride]

/-- 第 3 条：施行前事实且旧法空白的，适用民法典当且仅当不触及三项减损/增负/背离预期红线。 -/
theorem art3_gap_filling_iff (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hbefore : c.timing = .beforeCommencement)
    (hgap : c.oldLawState = .gap)
    (hnoOverride : c.specialOverrideToCode = false) :
    resolveGeneral c = .civilCode ↔ c.art3AnyAdverseBar = false := by
  cases hbar : c.art3AnyAdverseBar <;> simp [resolveGeneral, hnotfinal, hbefore, hgap, hnoOverride, hbar]

/-- 第 4 条：旧法仅有原则性规定且无特别溯及的，适用旧法并允许依民法典具体规定说理。 -/
theorem art4_principle_only_reasoning (c : GeneralCase)
    (hnotfinal : c.finalBeforeCommencement = false)
    (hbefore : c.timing = .beforeCommencement)
    (hprin : c.oldLawState = .principleOnly)
    (hnoOverride : c.specialOverrideToCode = false) :
    resolveGeneral c = .oldLawWithCodeReasoning := by
  simp [resolveGeneral, hnotfinal, hbefore, hprin, hnoOverride]

/-- 第 8 条：施行前成立的合同，旧法无效而民法典有效时，适用民法典（第 5 条终审案件除外）。 -/
def resolveArt8ContractValidity
    (finalBeforeCommencement validUnderOld validUnderCode : Bool) : GoverningRegime :=
  if finalBeforeCommencement then
    .oldLaw
  else if !validUnderOld && validUnderCode then
    .civilCode
  else
    .oldLaw

theorem art8_rescues_contract_iff (finalBefore validOld validCode : Bool) :
    resolveArt8ContractValidity finalBefore validOld validCode = .civilCode ↔
      finalBefore = false ∧ validOld = false ∧ validCode = true := by
  cases finalBefore <;> cases validOld <;> cases validCode <;> decide

/-- 第 14、15 条：侄甥代位继承与打印遗嘱溯及适用的“遗产未处理完毕”门槛。 -/
def resolveArt14Or15Estate
    (finalBeforeCommencement estateSettledBeforeCommencement : Bool) : GoverningRegime :=
  if finalBeforeCommencement || estateSettledBeforeCommencement then .oldLaw else .civilCode

theorem art14_15_settled_estate_blocks_retroactivity
    (finalBefore settled : Bool) :
    resolveArt14Or15Estate finalBefore settled = .civilCode ↔
      finalBefore = false ∧ settled = false := by
  cases finalBefore <;> cases settled <;> decide

/-- 第 20 条：施行前成立且履行持续至施行后的合同，按引发争议的履行行为时段切分适用。 -/
def resolveArt20SpanningContract
    (finalBeforeCommencement : Bool) (disputedPerformanceDay : CnLaw.DatedReference.Day) :
    GoverningRegime :=
  if finalBeforeCommencement then
    .oldLaw
  else if disputedPerformanceDay < commencementDay then
    .oldLaw
  else
    .civilCode

theorem art20_splits_at_commencement_day :
    resolveArt20SpanningContract false 20201231 = .oldLaw ∧
    resolveArt20SpanningContract false 20210101 = .civilCode ∧
    resolveArt20SpanningContract true 20210101 = .oldLaw := by
  decide

/-- 第 23 条跨法公证遗嘱抵触规则。
- 明确覆盖场景：施行前立公证遗嘱、施行后立新遗嘱，死亡于施行后 → 适用民法典第 1142 条第 3 款；
- 未明文边界场景（`interpretiveGap`）：公证遗嘱与抵触新遗嘱均立于施行前、立遗嘱人死亡于施行后，
  第 23 条文义仅写“民法典施行后又立有新遗嘱”，实务中需区分“按立遗嘱行为日归第 1 条第 2 款”与
  “按继承开始日（死亡日）归民法典第 1142 条第 3 款”两种解释口径。 -/
inductive Art23WillOutcome where
  | civilCodeLatestWill    -- 第23条明确适用民法典第1142条第3款（最后遗嘱优先）
  | oldLawNotarizedWins    -- 适用旧继承法第20条第3款（公证遗嘱优先）
  | bothPre2021DeathPost2021Gap  -- 第23条未明文覆盖：两份遗嘱均立于施行前而死亡于施行后
  deriving DecidableEq, Repr

def resolveArt23NotarizedWill
    (finalBeforeCommencement : Bool)
    (notarizedWillDay laterWillDay deathDay : CnLaw.DatedReference.Day) : Art23WillOutcome :=
  if finalBeforeCommencement || deathDay < commencementDay then
    .oldLawNotarizedWins
  else if notarizedWillDay < commencementDay && commencementDay ≤ laterWillDay then
    .civilCodeLatestWill
  else if notarizedWillDay < laterWillDay && laterWillDay < commencementDay then
    .bothPre2021DeathPost2021Gap
  else
    .civilCodeLatestWill

theorem art23_cross_era_new_will_uses_civil_code
    (notarizedDay laterDay deathDay : CnLaw.DatedReference.Day)
    (h1 : notarizedDay < commencementDay)
    (h2 : commencementDay ≤ laterDay)
    (h3 : commencementDay ≤ deathDay) :
    resolveArt23NotarizedWill false notarizedDay laterDay deathDay = .civilCodeLatestWill := by
  have hd : ¬ deathDay < commencementDay := Nat.not_lt.mpr h3
  simp [resolveArt23NotarizedWill, hd, h1, h2]

theorem art23_both_wills_pre2021_death_post2021_gap :
    resolveArt23NotarizedWill false 20180501 20201001 20210601 = .bothPre2021DeathPost2021Gap ∧
    resolveArt23NotarizedWill false 20180501 20210101 20210601 = .civilCodeLatestWill ∧
    resolveArt23NotarizedWill false 20180501 20201001 20201231 = .oldLawNotarizedWins := by
  decide

/-- 第 25 条：无约定且未催告的解除权一年期间起算规则（受第 5 条施行前终审不溯及约束）。 -/
inductive Art25TerminationWindow where
  | preCommencementFinalOldLaw -- 第5条：施行前已终审，不适用民法典与本规定
  | oneYearFromCommencement    -- 施行前知悉：自 2021-01-01 起 1 年内不行使消灭
  | art564Para2FromKnowledge   -- 施行后知悉：适用民法典第 564 条第 2 款自知悉起 1 年
  deriving DecidableEq, Repr

def resolveArt25TerminationWindow
    (finalBeforeCommencement : Bool) (knowledgeDay : CnLaw.DatedReference.Day) : Art25TerminationWindow :=
  if finalBeforeCommencement then
    .preCommencementFinalOldLaw
  else if knowledgeDay < commencementDay then
    .oneYearFromCommencement
  else
    .art564Para2FromKnowledge

theorem art25_boundary_split :
    resolveArt25TerminationWindow false 20201231 = .oneYearFromCommencement ∧
    resolveArt25TerminationWindow false 20210101 = .art564Para2FromKnowledge ∧
    resolveArt25TerminationWindow true 20210101 = .preCommencementFinalOldLaw := by
  decide

/-- 第 27 条：施行前保证合同的保证期间过渡衔接（以主债务届满至施行日已过月数衡量，受第 5 条约束）。 -/
inductive SuretyClauseKind where
  | ambiguous   -- 约定不明确
  | omitted     -- 没有约定
  deriving DecidableEq, Repr

/-- 返回第 27 条支持的新保证期间（月）：施行前已终审返回 `none`；
约定不明且未满 24 个月 → `some 24`；无约定且未满 6 个月 → `some 6`；
已满或超过者不在第 27 条直接支持范围内（`none`）。 -/
def art27SupportedMonths
    (finalBeforeCommencement : Bool) (kind : SuretyClauseKind) (elapsedMonthsAtCommencement : Nat) :
    Option Nat :=
  if finalBeforeCommencement then
    none
  else
    match kind with
    | .ambiguous => if elapsedMonthsAtCommencement < 24 then some 24 else none
    | .omitted => if elapsedMonthsAtCommencement < 6 then some 6 else none

theorem art27_surety_transition_boundaries :
    art27SupportedMonths false .ambiguous 23 = some 24 ∧
    art27SupportedMonths false .ambiguous 24 = none ∧
    art27SupportedMonths false .omitted 5 = some 6 ∧
    art27SupportedMonths false .omitted 6 = none ∧
    art27SupportedMonths true .ambiguous 12 = none := by
  decide

end CnLaw.Semantics.CivilCodeTimeEffect
