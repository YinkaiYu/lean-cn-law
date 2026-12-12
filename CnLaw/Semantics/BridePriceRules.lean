import CnLaw.Kernel.DatedReference

/-!
# CnLaw.Semantics.BridePriceRules — 最高人民法院涉彩礼纠纷司法解释深度形式化

对应官方固定语料：`corpus/bride_price_rules.md`
（《最高人民法院关于审理涉彩礼纠纷案件适用法律若干问题的规定》，法释〔2024〕1号，
自 `2024-02-01` 起施行）。

本模块将涉彩礼纠纷司法解释全部 7 条核心规则形式化为可执行 Lean 4 契约：
1. **禁止借婚姻索取财物（第 2 条）**：以彩礼为名借婚姻索取财物的，无论是否结婚或共同生活，
   请求返还均应予支持；
2. **不属于彩礼的三类法定排除财物（第 3 条第 2 款）**：节日/生日等特殊纪念日价值不大的礼物礼金、
   表达或增进感情的日常消费性支出、其他价值不大的财物，均不认定为彩礼；
3. **诉讼主体资格二分（第 4 条）**：
   - 婚约财产纠纷：婚约一方及其实际给付彩礼的父母可作共同原告，对方及实际接收父母可作共同被告；
   - 离婚纠纷：当事人严格限定为夫妻双方，父母不得列为离婚诉讼共同原/被告；
4. **返还规则四象限矩阵（第 5、6 条联动民法典及婚姻家庭编解释（一）第 5 条）**：
   - 已登记结婚且未离婚：依《婚姻家庭编解释（一）》第 5 条第 2 款及本规定第 5 条，不得直接判令返还常规彩礼；
   - 已登记 + 已共同生活 + 离婚时：原则不予支持；但“共同生活时间较短 ∧ 彩礼数额过高”时酌定返还比例；
   - 已登记 + 确未共同生活 + 离婚时 / 未登记 + 未共同生活：适用返还规则；
   - 未登记 + 已共同生活：综合彩礼实际使用、嫁妆、共同生活与孕育、过错及习俗确定是否返还及比例；
5. **时间效力与再审不溯及（第 7 条）**：`2024-02-01` 起施行，未审结一审/二审适用；
   施行前已终审的再审案件不适用。
-/

namespace CnLaw.Semantics.BridePriceRules

/-- 法释〔2024〕1号施行日期：`2024-02-01`。 -/
def effectiveDay : CnLaw.DatedReference.Day := 20240201

/-- 财物给付性质分类（第 1–3 条）。 -/
inductive TransferNature where
  | customBridePrice            -- 第1条：以婚姻为目的依据习俗给付的彩礼
  | extortionUnderMarriageName  -- 第2条：以彩礼为名借婚姻索取财物
  | festivalSmallGift           -- 第3条第2款第(一)项：节日、生日等纪念日价值不大的礼物礼金
  | dailyRomanticSpending       -- 第3条第2款第(二)项：为表达或增进感情的日常消费性支出
  | otherLowValueItem           -- 第3条第2款第(三)项：其他价值不大的财物
  deriving DecidableEq, Repr

/-- 第 3 条第 2 款：判断财物是否属于本规定所称“彩礼”（不含三项法定排除）。 -/
def qualifiesAsBridePrice : TransferNature → Bool
  | .customBridePrice => true
  | .extortionUnderMarriageName => false
  | .festivalSmallGift => false
  | .dailyRomanticSpending => false
  | .otherLowValueItem => false

theorem art3_exclusions_not_bride_price :
    qualifiesAsBridePrice .festivalSmallGift = false ∧
    qualifiesAsBridePrice .dailyRomanticSpending = false ∧
    qualifiesAsBridePrice .otherLowValueItem = false ∧
    qualifiesAsBridePrice .customBridePrice = true := by
  decide

/-- 诉讼案由类型（第 4 条）。 -/
inductive SuitKind where
  | engagementProperty  -- 婚约财产纠纷
  | divorceAction       -- 离婚纠纷
  deriving DecidableEq, Repr

/-- 第 4 条：实际给付/接收彩礼的父母是否可作为共同原告或共同被告参与本诉。 -/
def parentsCanBeCoParties (suit : SuitKind) (actuallyPaidOrReceived : Bool) : Bool :=
  match suit with
  | .engagementProperty => actuallyPaidOrReceived
  | .divorceAction => false

theorem art4_divorce_bars_parent_co_parties (paid : Bool) :
    parentsCanBeCoParties .divorceAction paid = false := by
  rfl

theorem art4_engagement_allows_actual_parents_iff (paid : Bool) :
    parentsCanBeCoParties .engagementProperty paid = true ↔ paid = true := by
  cases paid <;> decide

/-- 返还请求处理结果分类（法释〔2024〕1号第 2、3、5、6 条联动婚姻家庭编解释（一）第 5 条）。 -/
inductive ReturnDisposition where
  | fullReturnRequired       -- 第2条借婚姻索取财物 / 婚姻家庭编解释(一)第5条第1款第(一)(二)项返还情形
  | discretionaryProportion  -- 法释〔2024〕1号第5条但书 / 第6条：综合彩礼使用、嫁妆、孕育、过错等确定返还比例
  | generallyDenied          -- 法释〔2024〕1号第5条主句：已登记且共同生活、离婚时非“短时+过高”，一般不予支持
  | requiresDivorceCondition -- 婚姻家庭编解释(一)第5条第2款及法释〔2024〕1号第5条：已登记结婚须以离婚为条件
  | notBridePriceExcluded    -- 法释〔2024〕1号第3条第2款：不属于彩礼范围，不适用彩礼返还规则
  deriving DecidableEq, Repr

/-- 涉彩礼返还争议事实输入（第 2、3、5、6 条及婚姻家庭编解释（一）第 5 条）。 -/
structure ReturnCase where
  nature : TransferNature
  registeredMarriage : Bool
  cohabited : Bool
  /-- 已登记结婚情形下是否满足“离婚时/以双方离婚为条件”（婚姻家庭编解释(一)第5条第2款、法释〔2024〕1号第5条）。 -/
  divorceGranted : Bool := true
  /-- 第5条但书两项法定累积要件（由法院综合事实与当地可支配收入认定）。 -/
  shortCohabitation : Bool := false
  excessiveAmount : Bool := false
  deriving DecidableEq, Repr

/-- 涉彩礼返还规则判定函数（第 2、3、5、6 条联动婚姻家庭编解释（一）第 5 条）。 -/
def decideReturn (c : ReturnCase) : ReturnDisposition :=
  match c.nature with
  | .extortionUnderMarriageName => .fullReturnRequired
  | .festivalSmallGift | .dailyRomanticSpending | .otherLowValueItem => .notBridePriceExcluded
  | .customBridePrice =>
    if c.registeredMarriage then
      if !c.divorceGranted then
        .requiresDivorceCondition
      else if c.cohabited then
        if c.shortCohabitation && c.excessiveAmount then
          .discretionaryProportion
        else
          .generallyDenied
      else
        -- 婚姻家庭编解释（一）第5条第1款第（二）项：已登记但确未共同生活，且以离婚为条件
        .fullReturnRequired
    else if c.cohabited then
      -- 法释〔2024〕1号第6条：未办理结婚登记但已共同生活
      .discretionaryProportion
    else
      -- 婚姻家庭编解释（一）第5条第1款第（一）项：未办理结婚登记手续且未共同生活
      .fullReturnRequired

/-- 第 2 条绝对返还定理：借婚姻索取财物无论是否登记结婚、共同生活或离婚，均应予返还。 -/
theorem art2_extortion_always_returns (c : ReturnCase)
    (hext : c.nature = .extortionUnderMarriageName) :
    decideReturn c = .fullReturnRequired := by
  simp [decideReturn, hext]

/-- 婚姻家庭编解释（一）第 5 条第 2 款联动法释〔2024〕1 号第 5 条：已登记结婚未离婚时不得直接判令返还常规彩礼。 -/
theorem art5_married_without_divorce_requires_divorce (c : ReturnCase)
    (hnat : c.nature = .customBridePrice)
    (hreg : c.registeredMarriage = true)
    (hnodiv : c.divorceGranted = false) :
    decideReturn c = .requiresDivorceCondition := by
  simp [decideReturn, hnat, hreg, hnodiv]

/-- 第 5 条主句与但书严格边界：已登记、已共同生活且离婚时，进入酌定返还当且仅当同时满足“时间较短 ∧ 数额过高”。 -/
theorem art5_married_cohabited_exception_iff (c : ReturnCase)
    (hnat : c.nature = .customBridePrice)
    (hreg : c.registeredMarriage = true)
    (hdiv : c.divorceGranted = true)
    (hcoh : c.cohabited = true) :
    decideReturn c = .discretionaryProportion ↔
      c.shortCohabitation = true ∧ c.excessiveAmount = true := by
  cases hs : c.shortCohabitation <;> cases he : c.excessiveAmount <;>
    simp [decideReturn, hnat, hreg, hdiv, hcoh, hs, he]

/-- 第 5 条反面推论：离婚时若仅共同生活较短但数额不过高，或仅数额过高但已长期共同生活，仍适用“一般不予支持”。 -/
theorem art5_single_prong_insufficient :
    decideReturn ⟨.customBridePrice, true, true, true, true, false⟩ = .generallyDenied ∧
    decideReturn ⟨.customBridePrice, true, true, true, false, true⟩ = .generallyDenied ∧
    decideReturn ⟨.customBridePrice, true, true, true, true, true⟩ = .discretionaryProportion := by
  decide

/-- 第 6 条：未办理结婚登记但已共同生活的，统一进入综合考量比例返还通道（不受离婚条件约束）。 -/
theorem art6_unmarried_cohabited_proportional (divorced shortCohab excessive : Bool) :
    decideReturn ⟨.customBridePrice, false, true, divorced, shortCohab, excessive⟩ = .discretionaryProportion := by
  rfl

/-- 第 7 条时间效力与再审边界。 -/
inductive ProceduralStage where
  | firstOrSecondInstancePending  -- 施行后尚未审结的一审、二审案件
  | retrialOfPreEffectiveFinal    -- 施行前已终审，施行后申请再审或审监决定再审
  deriving DecidableEq, Repr

def appliesArt7 (decisionDay : CnLaw.DatedReference.Day) (stage : ProceduralStage) : Bool :=
  if decisionDay < effectiveDay then
    false
  else
    match stage with
    | .firstOrSecondInstancePending => true
    | .retrialOfPreEffectiveFinal => false

theorem art7_temporal_and_retrial_boundaries :
    appliesArt7 20240131 .firstOrSecondInstancePending = false ∧
    appliesArt7 20240201 .firstOrSecondInstancePending = true ∧
    appliesArt7 20240201 .retrialOfPreEffectiveFinal = false := by
  decide

end CnLaw.Semantics.BridePriceRules
