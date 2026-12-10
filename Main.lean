import CnLaw

open CnLaw
open CnLaw.Generated
open CnLaw.Semantics.LaborContract
open CnLaw.Semantics.IncomeTax
open CnLaw.Semantics.Succession
open CnLaw.Semantics.OwnersVoting
open CnLaw.Semantics.ContractDeposit
open CnLaw.Semantics.Bankruptcy
open CnLaw.Semantics.LaborDispute
open CnLaw.Semantics.CivilProcedureAndCompensation
open CnLaw.Semantics.CompanyLaw
open CnLaw.Semantics.CivilGeneral

private def formatFen (fen : Nat) : String :=
  let yuan := fen / 100
  let cents := fen % 100
  let centStr := if cents < 10 then s!"0{cents}" else s!"{cents}"
  s!"{yuan}.{centStr} 元"

private def formatFrac (f : Frac) : String :=
  let g := Nat.gcd f.num f.den
  if g == 0 then s!"{f.num}/{f.den}" else s!"{f.num / g}/{f.den / g}"

/-- 五分之一分 = 千分之二元，保留三位小数，不截断不足一分的金额。 -/
private def formatFifthFen (amount : Nat) : String :=
  let mills := amount % 500 * 2
  let digits := if mills < 10 then s!"00{mills}" else if mills < 100 then s!"0{mills}" else s!"{mills}"
  s!"{amount / 500}.{digits} 元"

/-- 分母来自已证明正值的精确分配；仅在可整除时转成整数分。 -/
private def formatExactFen (num den : Nat) : String :=
  if num % den == 0 then formatFen (num / den)
  else
    let g := Nat.gcd num den
    s!"{num / g}/{den / g} 分"

def main : IO Unit := do
  IO.println "======================================================================"
  IO.println "  lean-cn-law 中国法律 Lean 4 形式化核验与立法漏洞审计报告"
  IO.println "======================================================================"

  let allSections := allStatutes.flatMap (·.sections)
  let numbered := allSections.filter (·.articleNo > 0)
  let unnumbered := allSections.filter (·.articleNo == 0)
  let totalArts := numbered.length
  let totalOpenTex := countOpenTextureSections numbered
  IO.println s!"[1] 规范骨架覆盖与内核证明（Skeleton Layer）"
  IO.println s!"    - 收录法规/解释数量: {allStatutes.length} 部"
  IO.println s!"    - 条文总数: {totalArts} 条；无条号正文: {unnumbered.length} 个"
  IO.println s!"    - 快照有效、可定位的交叉引用: {resolvedRefs.length} 处（allRefsOk = {allRefsOk resolvedRefs}）"
  IO.println s!"    - 可定位但涉及已废止条款的历史引用: {historicalRefs.length} 处"
  IO.println s!"    - 开放纹理/人类裁量条款数: {totalOpenTex} / {totalArts} 条"
  for st in allStatutes do
    let ot := countOpenTextureSections st.sections
    if st.expectedStartArticle == 0 then
      IO.println s!"      * {st.titleZh}（{st.level.labelZh}）: {st.sections.length} 个无条号正文，含开放纹理节点 {ot} 个"
    else
      IO.println s!"      * {st.titleZh}（{st.level.labelZh}）: {st.sections.length} 条, 编号连续={statuteNumberingOk st}, 开放纹理={ot} 条"

  IO.println ""
  IO.println "[2] 专题一：《劳动合同法》现行计算与修法补丁对比"
  let t20 : Tenure := { fullYears := 20, extraMonths := 0 }
  let avg := 1_000_000 -- 社平 10,000 元
  let wBefore := 3_000_000 -- 30,000 元
  let wAfter := 3_000_100  -- 30,001 元
  IO.println s!"    - 第47条第2款“双封顶”非单调悬崖（20年工龄，社平 {formatFen avg}）:"
  IO.println s!"      * 现行法 | 月薪 30,000 元 -> N = {formatFen (severanceFen t20 wBefore avg)}, 2N = {formatFen (unlawfulTerminationDamagesFen t20 wBefore avg)}"
  IO.println s!"      * 现行法 | 月薪 30,001 元 -> N = {formatFen (severanceFen t20 wAfter avg)}, 2N = {formatFen (unlawfulTerminationDamagesFen t20 wAfter avg)}"
  IO.println s!"      * 修法补丁 | 月薪 30,000 元 -> N = {formatFen (severancePatchedFen t20 wBefore avg)}"
  IO.println s!"      * 修法补丁 | 月薪 30,001 元 -> N = {formatFen (severancePatchedFen t20 wAfter avg)} （已证明全局单调，悬崖消除）"
  IO.println s!"    - 第19条试用期阶梯跳变: 35个月合同上限 = {maxProbationMonths (.fixedTerm 35)} 个月 vs 36个月合同上限 = {maxProbationMonths (.fixedTerm 36)} 个月"
  let pwAgreed := 1_500_000
  let pwSamePost := some 1_000_000
  let pwLocalMin := 250_000
  IO.println s!"    - 第20条 vs 实施条例第15条试用期工资底线分裂（约定 15,000 元，同岗最低 10,000 元，当地最低 2,500 元）:"
  IO.println s!"      * 下位法就低口径 = {formatFen (probationWageFloorFen .implArt15Min pwAgreed pwSamePost pwLocalMin)} | 第20条窄域就低口径 = {formatFen (probationWageFloorFen .statuteArt20Min pwAgreed pwSamePost pwLocalMin)} | 现行法就高口径 = {formatFen (probationWageFloorFen .implArt15Max pwAgreed pwSamePost pwLocalMin)} | 修法方案A补丁 = {formatFen (probationWagePatchedFen pwAgreed pwSamePost pwLocalMin)}"

  IO.println ""
  IO.println "[3] 专题二：《个人所得税法》年终奖六大悬崖与补丁对比"
  let cliffs : List (Nat × Nat) :=
    [ (3_600_000, 3_600_100)
    , (14_400_000, 14_400_100)
    , (30_000_000, 30_000_100)
    , (42_000_000, 42_000_100)
    , (66_000_000, 66_000_100)
    , (96_000_000, 96_000_100) ]
  for (b1, b2) in cliffs do
    let n1 := bonusSeparateNetFen b1
    let n2 := bonusSeparateNetFen b2
    let p1 := bonusPatchedNetFen b1
    let p2 := bonusPatchedNetFen b2
    IO.println s!"    - 奖金 {formatFen b1} -> {formatFen b2}:"
    IO.println s!"      * 现行单独计税净得: {formatFen n1} -> {formatFen n2} (倒挂损失: {formatFen (n1 - n2)})"
    IO.println s!"      * 修法补丁(12x扣除)净得: {formatFen p1} -> {formatFen p2} (净增: {formatFen (p2 - p1)})"
  let taxSep := totalTaxSeparateFen 5_000_000 8_400_000 3_000_000
  let taxComb := totalTaxCombinedFen 5_000_000 8_400_000 3_000_000
  IO.println s!"    - 低薪“负税基陷阱”（年薪5万、扣除8.4万、年终奖3万）: 单独计税={formatFen taxSep} vs 合并计税={formatFen taxComb}"

  IO.println ""
  IO.println "[4] 专题三：《民法典》继承编（第1119–1163条）漏洞与守恒验证"
  let pA : DisasterPerson := { id := "甲", hasOtherHeirs := false, generation := 1 }
  let pB : DisasterPerson := { id := "乙", hasOtherHeirs := false, generation := 1 }
  IO.println s!"    - 第1121条第2款“均无其他继承人”字面死锁: coveredByClause2={coveredByClause2 pA pB}, 甲先死={diesBeforeLiteral pA pB}, 乙先死={diesBeforeLiteral pB pA}"
  IO.println s!"    - 第1121条补丁裁决结果: {repr (resolveDeathOrderPatched pA pB)}（严格反对称、全覆盖）"
  let fam : FamilyCase :=
    { spouseId := some "配偶"
      children :=
        [ LinealDescendant.mk "长子" true []
        , LinealDescendant.mk "先亡次子" false
            [ LinealDescendant.mk "孙甲" true []
            , LinealDescendant.mk "孙乙" true [] ] ]
      livingParentIds := []
      widowedInLawIds := []
      hasFetus := false
      siblings := []
      grandparentIds := [] }
  let out := statutoryDistribute fam
  IO.println "    - 代位继承份额守恒示例（配偶 + 长子 + 先亡次子之二孙）:"
  for (who, sh) in out.firstOrderShares do
    IO.println s!"      * {who}: {formatFrac sh}"
  IO.println s!"      * 分配总和: {formatFrac (Frac.sum (out.firstOrderShares.map Prod.snd))}（Lean 4 已证对任意家庭结构恒等于 1/1）"

  IO.println ""
  IO.println "[5] 专题四：《企业破产法》清偿顺位守恒与表决门槛核验"
  let classes : ClaimClasses :=
    { feesFen := 50_000_000, commonBenefitFen := 30_000_000, employeeFen := 120_000_000
      taxSocialFen := 80_000_000, ordinaryFen := 1_000_000_000 }
  let estate := 400_000_000
  let dist := liquidate estate classes
  IO.println s!"    - 第113条清偿顺位（破产财产 {formatFen estate}，债权总额 {formatFen classes.totalFen}）:"
  IO.println s!"      * 破产费用 {formatFen dist.feesFen} / 共益债务 {formatFen dist.commonBenefitFen} / 职工债权 {formatFen dist.employeeFen} / 社保与税款 {formatFen dist.taxSocialFen} / 普通债权 {formatFen dist.ordinaryFen}"
  IO.println s!"      * 分配总额: {formatFen dist.totalFen}（Lean 4 已证恒等于 min(破产财产, 债权总额)，且无清偿倒挂）"
  let cb : ExpenseEvent := { kind := .commonBenefit, amountFen := 60_000_000 }
  let fee : ExpenseEvent := { kind := .fee, amountFen := 80_000_000 }
  let paidGo := payAsYouGo 100_000_000 [cb, fee]
  let paidRank := expensesByPriority 100_000_000 [cb, fee]
  IO.println s!"    - 第43条路径依赖（财产 100 万元，共益债务 60 万元先到期，破产费用 80 万元后到期）:"
  IO.println s!"      * 随时清偿 | 破产费用 {formatFen paidGo.feesFen}, 共益债务 {formatFen paidGo.commonBenefitFen}"
  IO.println s!"      * 静态顺位 | 破产费用 {formatFen paidRank.feesFen}, 共益债务 {formatFen paidRank.commonBenefitFen}"
  let voters : List Voter :=
    [ { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
    , { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
    , { claimFen := 500_000_000, secured := true, attends := true, votesYes := true }
    , { claimFen := 600_000_000, secured := false, attends := true, votesYes := false }
    , { claimFen := 400_000_000, secured := false, attends := true, votesYes := false } ]
  IO.println s!"    - 第64条第1款分子口径分裂（3 户担保债权人同意、2 户无担保债权人反对）:"
  IO.println s!"      * 字面口径通过={art64Passes .allYesVoters voters}, 限缩口径通过={art64Passes .unsecuredYesOnly voters}, 同口径补丁通过={art64PatchedPasses voters}"
  let ordinaryGroup := voters.filter (fun v => !v.secured)
  let assentingGroup := ordinaryGroup.map (fun v => { v with votesYes := true })
  let floorFen := dist.ordinaryFen
  let itemResult := fun group planFen =>
    match art87OrdinaryCondition estate classes group planFen with
    | some true => "满足"
    | some false => "不满足"
    | none => "无法比较"
  IO.println s!"    - 第87条第2款第3项（提请批准时普通债权清算可获 {formatFen floorFen}）:"
  IO.println s!"      * 普通债权组未通过，等额{itemResult ordinaryGroup floorFen}，少一分{itemResult ordinaryGroup (floorFen - 1)}"
  IO.println s!"      * 普通债权组已通过，少一分{itemResult assentingGroup (floorFen - 1)}"
  IO.println s!"    - 第113条第3款（职工监事月薪 4,000 元、平均工资 6,000 元、欠薪 6 个月）: 实欠 {formatFen (6 * 400_000)}, 字面口径 {formatFen (execWageLiteralFen 6 600_000)}, 补丁口径 {formatFen (execWagePriorityFen 6 400_000 600_000)}"
  IO.println s!"    - 第31条临界期（行为后第 350 日申请）: 第 360 日受理可撤销={withinAvoidanceWindow 365 0 360}, 第 370 日受理可撤销={withinAvoidanceWindow 365 0 370}"
  IO.println ""
  IO.println "[6] 专题五：劳动与人事争议司法解释适用边界核验"
  IO.println s!"    - 解释（一）第 32 条（2025-09-01 仅第 1 款废止）: 8 月 31 日第 1 款={repr (interp1Article32ParagraphStatus 1 20250831)}, 9 月 1 日第 1 款={repr (interp1Article32ParagraphStatus 1 20250901)}, 第 2 款={repr (interp1Article32ParagraphStatus 2 20250901)}"
  IO.println s!"    - 解释（二）第 18 条继续履行工资（非双方均有过错 vs 双方均过错）: {repr (continuationWageDecision true true true false [41000, 39000, 42000])} vs {repr (continuationWageDecision true true true true [41000])}"
  IO.println s!"    - 解释（二）第 20 条时效抗辩（一/二审新证据 vs 再审未按前款提出）: {repr (limitationDefense (.firstOrSecondInstance true true))} vs {repr (limitationDefense (.retrial false))}"
  IO.println s!"    - 法释〔2026〕14号事业单位全日制学历教育服务期（费用上限抗辩 vs 违约金酌减）: {repr (publicEducationService true .educationIsTrainingClaimingFeeCap)} vs {repr (publicEducationService true .clearlyDisproportionatePenaltyReduction)}"
  IO.println ""
  IO.println "[7] 民事司法解释：过渡与赔偿示例（限定场景）"
  IO.println s!"    - 2026-06-29 已受理的建工一审，建工（二）过渡条款匹配：{constructionIIArt23 20260629}；道交（二）尚未终审的案件匹配：{trafficIIArt12 none}"
  IO.println s!"    - 建工价款优先范围 80 元、抵押 60 元，同一财产可分配 100 元（两项权利均已认定）：{repr (constructionMortgagePayments 10000 8000 6000)} 分"
  let machine : FloatingMortgageCase := ⟨1, .purchase, true⟩
  let seller : PriceClaim := ⟨1, .sellerMortgage, true, some ⟨10, some 102⟩⟩
  let financier : PriceClaim := ⟨1, .priceFinancierMortgage, true, some ⟨10, some 101⟩⟩
  let late := { financier with registration := some ⟨11, some 103⟩ }
  IO.println s!"    - 担保制度解释第57条：价款融资抵押权人第10日登记={art57FloatingPriority machine financier}，逾期一日={art57FloatingPriority machine late}"
  IO.println s!"      同一设备上出卖人和价款融资方的抵押均在第10日登记，融资方登记在先：融资方先受偿={art57ClaimOrder machine seller financier == some .claimant2}"
  IO.println s!"    - 道交受偿损失上限 100 元、已收到 60 元，新的 70 元给付请求：尚可计入受偿 {formatFen (remainingCappedPayment 10000 6000 7000)}"
  IO.println s!"    - 人身损害赔偿年限：60 岁 {personalInjuryYears 60} 年，61 岁 {personalInjuryYears 61} 年，75 岁 {personalInjuryYears 75} 年"
  IO.println ""
  IO.println "[8] 专题六：《公司法》（2023修订）资本制度、治理表决与法律责任核验"
  IO.println s!"    - 第214条第3款多轮转增底线（资本 100 万、公积金 80 万）: 单轮 55 万合法={reserveConversionValid 100 80 55}, 56 万合法={reserveConversionValid 100 80 56}; 多轮[20,20]合法={reserveConversionRoundsValid 100 80 [20, 20]}"
  IO.println s!"    - 第236/237条非破产清算分流（债务总计 100 万，资产 80 万）: 须转破产清算={art237MustApplyBankruptcy 80_000_000 { feesFen := 10_000_000, employeeFen := 30_000_000, taxFen := 10_000_000, debtFen := 50_000_000 }}"
  IO.println s!"    - 第265条第（二）项50%控股股东字面漏空: 49%={isControllingLiteral 49 100 true}, 50%={isControllingLiteral 50 100 true}, 51%={isControllingLiteral 51 100 true} | 补丁后 50%={isControllingPatched 50 100 true}"
  IO.println s!"    - 第252条未出资罚款区间倒挂（10 万元，精确整数交叉相乘/分取整）: 一般最低 {formatFen art252GeneralMinFen}, 情节严重最高 {formatFen (art252SeriousMaxFloorFen 10_000_000)} | 101分情节严重精确下限 {art252SeriousMinCeilFen 101} 分"
  IO.println s!"    - [排期观察] 第115条 vs 第159条排期窗口（第30日开会）: 第15日通知时第12日过户重叠={inRegisterFreezeLiteral 12 30}, 提前至第10日通知时第9日过户重叠={inRegisterFreezeLiteral 9 30}"
  IO.println s!"    - 第52条+第66条失权补缴（最大余数法）: [1,1,1]分100分={repr (backfillExactFen [1, 1, 1] 100)}, [0,1,1]分1分={repr (backfillExactFen [0, 1, 1] 1)}, [2,1,1]分2分={repr (backfillExactFen [2, 1, 1] 2)}"
  IO.println s!"    - 第15条第3款特定全员回避（含为实际控制人担保且全部股东受其支配）: 现行内部通过={art15GuaranteePasses 0 0 0}, 补丁一致书面同意={art15GuaranteePatched 0 0 0 true}"
  IO.println s!"    - 第152条授权资本股本占比（初始100股，假设动态两轮[50,75]）: 总股本={repr (applyDynamicTranches 100 [50, 75])}, 静态允许={authCapStaticValid 100 [50, 75]}"
  IO.println s!"    - 第116条股份公司无最低出席门槛（限定前提下1亿股中仅1股出席赞成2/3特别决议）: 通过={jscResolutionPasses true 100_000_000 1 1}"
  IO.println ""
  IO.println "[9] 专题七：《刑法》第69条：同次判决中数项普通有期徒刑的执行区间"
  for terms in [[180, 120, 119], [180, 120, 120]] do
    let some r := CnLaw.Semantics.CriminalLaw.art69FixedTermRange terms
      | throw (IO.userError "第69条审计算例的单项刑期超出模型范围")
    IO.println s!"    - 各罪宣告刑 {terms} 个月，合计 {terms.sum} 个月，可选 {r.lowerMonths} 至 {r.upperMonths} 个月"
  IO.println ""
  IO.println "[10] 《民法典》定金限额与救济择一核验（适用条件由外部法律判断确定）"
  let deposit := effectiveDepositFifthFen 1_000_000 300_000
  IO.println s!"    - 标的1万元、实际交付3000元: 有效定金 {formatFifthFen deposit}, 超额交付款 {formatFifthFen (excessFifthFen 1_000_000 300_000)}"
  IO.println s!"      * 收受方违约时有效定金部分双倍返还 {formatFifthFen (receiverDefaultReturnFifthFen 1_000_000 300_000)}，其中本金 {formatFifthFen deposit}；超额款另行处理"
  IO.println s!"    - 可赔损失2500元、可支持违约金3000元，分别选择的净救济（不含本金返还）:"
  IO.println s!"      * 定金条款 {formatFifthFen (chosenNetReliefFifthFen .deposit deposit 250_000 300_000)} / 违约金条款 {formatFifthFen (chosenNetReliefFifthFen .liquidatedDamages deposit 250_000 300_000)}，二者不得叠加"
  IO.println s!"    - 标的100.01元、交付20.01元: 精确有效定金 {formatFifthFen (effectiveDepositFifthFen 10_001 2_001)}（不规定不足一分的结算方法）"
  IO.println ""
  IO.println "[11] 《民法典》普通还款抵充核验（适用条件与合法余额已确认）"
  let debt : CnLaw.Semantics.ContractPayment.DebtAmounts := ⟨10_000, 20_000, 1_000_000⟩
  let some paid := CnLaw.Semantics.ContractPayment.statutoryAllocation true 100_000 debt
    | throw (IO.userError "第561条不足额给付算例应当适用")
  let left := CnLaw.Semantics.ContractPayment.remaining 100_000 debt
  IO.println "    - 第561条：费用100元、利息200元、本金1万元，还款1000元:"
  IO.println s!"      * 抵充费用 {formatFen paid.feesFen} / 利息 {formatFen paid.interestFen} / 本金 {formatFen paid.principalFen}"
  IO.println s!"      * 剩余本金 {formatFen left.principalFen}（静态余额下分次与合并付款的结果相同）"
  IO.println s!"    - 多付一分时，本笔未抵充余额 {formatFen (CnLaw.Semantics.ContractPayment.unappliedFen 1_030_001 debt)}；返还或其他抵充依据另行确定"
  let proportional := CnLaw.Semantics.ContractDebtAllocation.allocate .proportional 300_000 600_000 400_000
  IO.println s!"    - 第560条：两笔同顺位债务6000元、4000元，付3000元: {formatExactFen proportional.firstNum proportional.denominator} / {formatExactFen proportional.secondNum proportional.denominator}"
  let fractional := CnLaw.Semantics.ContractDebtAllocation.allocate .proportional 1 1 2
  IO.println s!"      * 余额1分、2分，付1分: {formatExactFen fractional.firstNum fractional.denominator} / {formatExactFen fractional.secondNum fractional.denominator}（不擅自舍入或分派尾差）"
  let designated := CnLaw.Semantics.ContractDebtAllocation.allocationFor true .designatedSecond false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 100 100 100
  let unknown := CnLaw.Semantics.ContractDebtAllocation.allocationFor true .unspecified false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 100 100 100
  let excess := CnLaw.Semantics.ContractDebtAllocation.allocationFor true .designatedSecond false ⟨0, 0, 0⟩ ⟨1, 0, 0⟩ 101 100 100
  IO.println s!"    - 合法指定第二债优先: {repr designated}；顺位未确认: {repr unknown}；指定超额: {repr excess}（none 表示待判断）"
  IO.println ""
  IO.println "[12] 《民法典》第278条业主共同决定的数量门槛"
  let ownersVote := uniformBallot 120 80 45
  IO.println "    - 已依法计数的120名等面积业主，80名有效参与、45名同意:"
  IO.println s!"      * 使用维修资金: {repr (numericalResult .useMaintenanceFunds ownersVote)}；筹集维修资金: {repr (numericalResult .raiseMaintenanceFunds ownersVote)}"
  IO.println s!"    - 80名参与、60名同意时，筹集维修资金: {repr (numericalResult .raiseMaintenanceFunds (uniformBallot 120 80 60))}"
  IO.println "    - some true/false 仅表示数量门槛满足/不满足，none 表示数字输入无效；不认定决议整体效力。"
  IO.println ""
  IO.println "[13] 《民法典》总则编诉讼时效与期间边界核验（整月绝对时间轴，日历事实由外部确定）"
  let limitationStart : Month := 0
  let damage : Month := 0
  let obstacleStart : Month := 30
  let obstacleEnd : Month := 35
  let nominal := nominalEnd limitationStart
  let absolute := absoluteEnd damage
  let suspended := suspendedEnd obstacleStart obstacleEnd nominal
  let persistingStart : Month := 20
  let persistingEnd : Month := 35
  let persistingSuspended := suspendedEnd persistingStart persistingEnd nominal
  let protectedUntil := protectedEnd suspended absolute
  IO.println s!"    - 第188条：起算 {limitationStart} 月，一般时效届满 {nominal} 月；受损 {damage} 月，最长保护届满 {absolute} 月"
  IO.println s!"    - 第194条：障碍发生在第 {obstacleStart} 月（最后六个月窗口内），第 {obstacleEnd} 月消除 -> 届满 {suspended} 月；无中止仍为 {nominal} 月"
  IO.println s!"    - 第194条持续障碍：障碍第 {persistingStart} 月发生并持续至第 {persistingEnd} 月（跨越窗口起点），与最后六个月窗口有交集 -> 届满 {persistingSuspended} 月"
  IO.println s!"    - 取两者较早：受保护最后时点 {protectedUntil} 月（min 中止届满 {suspended} 与最长届满 {absolute}）"
  IO.println "======================================================================"
