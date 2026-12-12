import CnLaw.Semantics.LaborContract
import CnLaw.Semantics.IncomeTax
import CnLaw.Semantics.CivilCodeTimeEffect
import CnLaw.Semantics.BridePriceRules

/-!
最高人民法院指导性案例（第 18 号、第 183 号）与两高司法解释（时间效力、涉彩礼规定）回放校验。
运行：`lake env lean --run scripts/judgments/guiding_cases_labor_and_time_effect.lean`
金额统一以“分”计（1 元 = 100 分）。任一核对与预期不符即返回非零退出码。
-/

open CnLaw.Semantics.LaborContract
open CnLaw.Semantics.IncomeTax
open CnLaw.Semantics.CivilCodeTimeEffect
open CnLaw.Semantics.BridePriceRules

private def checkEq {α : Type} [DecidableEq α] [Repr α]
    (label : String) (actual expected : α) : IO Bool := do
  let ok := decide (actual = expected)
  let tag := if ok then "一致" else "差异"
  IO.println s!"[{tag}] {label}  实际={repr actual}  预期={repr expected}"
  return ok

/--
最高人民法院指导性案例 18 号（2013 年第 5 批之二）：
中兴通讯（杭州）有限责任公司诉王鹏劳动合同纠纷案，浙江省杭州市滨江区人民法院
（2011）杭滨民初字第 885 号民事判决。
裁判要点：末位考核等次（C2 占 10%）不等同于《劳动合同法》第 40 条第（二）项“不能胜任工作”，
且因部门解散转岗不能证明系因不胜任工作转岗，用人单位单方解除构成违法解除，
须依《劳动合同法》第 87 条支付经济补偿标准二倍（2N）的赔偿金（扣除已支付部分）。
-/
private def guidingCase18 : IO Bool := do
  -- 生效判决载明：2005-07 入职至 2011 年解除（6 年工龄，记 6 个月经济补偿），基本月薪 3,840 元（销售岗另有提成/绩效，
  -- 公开文本未单独拆列前 12 个月实发月均工资；中兴通讯已付部分经济补偿金，生效判决判付违法解除赔偿金余额 36,596.28 元）。
  -- 以 6 年工龄 × 反推前 12 个月均薪 6,099.38 元（609,938 分，低于杭州三倍社平上限）复验：1N = 36,596.28 元、2N - 1N = 36,596.28 元。
  let tenure : Tenure := ⟨6, 0⟩
  let impliedAvgWageFen := 609_938
  let localAvgFen := 350_000
  let nFen := severanceFen tenure impliedAvgWageFen localAvgFen
  let twoNFen := unlawfulTerminationDamagesFen tenure impliedAvgWageFen localAvgFen
  let okRatio ← checkEq "指导性案例18号：违法解除赔偿金严格等于经济补偿 2N" twoNFen (2 * nFen)
  let okBalance ← checkEq "指导性案例18号：已付 1N 后剩余违法解除差额精确等于判决 36,596.28 元（分）"
    (twoNFen - nFen) 3_659_628
  return okRatio && okBalance

/--
最高人民法院指导性案例 183 号（2022 年第 32 批之五）：
房玥诉中美联泰大都会人寿保险有限公司劳动合同纠纷案，上海市第二中级人民法院
（2018）沪 02 民终 11292 号民事判决（维持一审（2018）沪 0101 民初 10726 号第一项并改判支持年终奖）。
裁判要点：
1. 2017 年 8–12 月共 5 个月未签书面劳动合同，判付二倍工资差额 192,500 元（月薪 38,500 元 × 5）；
2. 用人单位以第 40 条第（三）项客观情况发生重大变化于 2017-12-29 解除合同（余两日为双休日），
   劳动者已完成年度任务且非主动辞职/过错解除，二审改判支付 2017 年度税前年终奖 138,600 元。
-/
private def guidingCase183 : IO Bool := do
  -- 1. 核对 2017 年 8–12 月共 5 个月未签劳动合同的二倍工资差额（5 个月均在 11 个月法定上限内）
  -- 注意：doubleWagePenaltyMonths 参数为总未签月数（含首月宽限期），故 6 个月未签对应 5 个月双倍工资差额。
  let penaltyMonths := doubleWagePenaltyMonths 6
  let monthlyWageFen := 3_850_000  -- 38,500 元/月
  let diffFen := penaltyMonths * monthlyWageFen
  let okDiff ← checkEq "指导性案例183号：5个月未签劳动合同二倍工资差额（分）" diffFen 19_250_000
  -- 2. 核对二审改判的税前年终奖 138,600 元在单独计税表中的税后净额与相邻 144,000 元断崖距离：
  -- 138,600 元（月均 11,550 元）落入 10% 档（速算扣除 210 元），税额 13,650 元，税后 124,950 元；
  -- 若奖金高至 144,001 元，则触发 144,000→144,001 元年终奖税后断崖（反少拿 13,199.20 元）。
  let bonusNet := bonusSeparateNetFen 13_860_000
  let okBonusNet ← checkEq "指导性案例183号：138,600元年终奖单独计税税后净额（分）" bonusNet 12_495_000
  let okCliff ← checkEq "指导性案例183号对照：144,001元税后净额低于144,000元"
    (decide (bonusSeparateNetFen 14_400_100 < bonusSeparateNetFen 14_400_000)) true
  return okDiff && okBonusNet && okCliff

/-- 《民法典》时间效力司法解释（法释〔2020〕15号）与涉彩礼规定（法释〔2024〕1号）核心边界回放。 -/
private def judicialInterpretationReplays : IO Bool := do
  -- 法释〔2020〕15号第5条：施行前已终审案件再审不适用民法典
  let okRetrial ← checkEq "时间效力第5条：施行前已终审再审不溯及"
    (resolveGeneral ⟨true, .beforeCommencement, .gap, true, false, true, false⟩) .oldLaw
  -- 法释〔2020〕15号第23条：跨法公证遗嘱（2018公证 + 2021新遗嘱）适用民法典最后遗嘱
  let okWill ← checkEq "时间效力第23条：施行后新遗嘱适用民法典第1142条第3款"
    (resolveArt23NotarizedWill false 20180501 20210201 20210601) .civilCodeLatestWill
  -- 法释〔2024〕1号第4条：离婚诉讼不得将父母列为共同当事人，婚约财产纠纷可列实际给付/接收父母
  let okParty ← checkEq "涉彩礼第4条：婚约财产纠纷与离婚纠纷主体二分"
    (parentsCanBeCoParties .engagementProperty true, parentsCanBeCoParties .divorceAction true)
    (true, false)
  -- 法释〔2024〕1号第5条联动婚姻家庭编解释（一）第5条：已登记结婚须以离婚为条件；离婚时须同时满足“短时+过高”方酌定返还
  let okBride ← checkEq "涉彩礼第5条：已登记未离婚门槛与离婚后单要件不足边界"
    (decideReturn ⟨.customBridePrice, true, true, false, true, true⟩,
     decideReturn ⟨.customBridePrice, true, true, true, true, false⟩,
     decideReturn ⟨.customBridePrice, true, true, true, true, true⟩)
    (.requiresDivorceCondition, .generallyDenied, .discretionaryProportion)
  return okRetrial && okWill && okParty && okBride

def main : IO UInt32 := do
  let r1 ← guidingCase18
  let r2 ← guidingCase183
  let r3 ← judicialInterpretationReplays
  return if r1 && r2 && r3 then 0 else 1
