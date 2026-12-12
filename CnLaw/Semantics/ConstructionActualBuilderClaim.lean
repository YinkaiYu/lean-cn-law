import CnLaw.Kernel.Interpretation

/-!
# CnLaw.Semantics.ConstructionActualBuilderClaim — 实际施工人向发包人主张权利的规则核验

本模块核验接受转包或者违法分包的单位或者个人（下称实际施工人）向与其没有合同关系的发包人主张权利时，
可以取得多少数额。规则出自两份司法解释，按一审案件的受理日期分流。本模块只做规则核验，不登记缺陷。

## 语料与引文

- 《最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）》（法释〔2020〕25 号，2021 年 1 月 1 日
  起施行，`corpus/construction_contract_interp1.md`）第四十三条第二款，第 163 行：
  “实际施工人以发包人为被告主张权利的，人民法院应当追加转包人或者违法分包人为本案第三人，在查明发包人欠付转包人
  或者违法分包人建设工程价款的数额后，判决发包人在欠付建设工程价款范围内对实际施工人承担责任。”
- 《最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）》（法释〔2026〕12 号，2026 年 6 月 30 日
  起施行，`corpus/construction_contract_interp2.md`）第六条后段，第 25 行：“接受转包或者违法分包的单位或者个人请求
  与其没有合同关系的发包人支付折价补偿款或者赔偿损失的，人民法院不予支持。”第七条，第 27 行：接受转包或者违法分包的
  单位或者个人可以依《民法典》第五百三十五条关于代位权的规定向发包人行使代位权。第二十三条第二款，第 85 行：
  “本解释施行后，人民法院新受理的一审建设工程施工合同纠纷案件，适用本解释。”
- 《中华人民共和国民法典》第五百三十五条第二款（`corpus/civil_code_contracts.md`，第 321 行）：“代位权的行使范围以
  债权人的到期债权为限。”

## 建模读法（认领 Issue #1233 已列明，请审查者把关）

1. 一审受理日在 2026 年 6 月 30 日之前的案件，适用《建工解释一》第四十三条第二款；受理日在该日及之后的案件，
   适用《建工解释二》第六条、第七条。两条的适用范围按受理日划分，互不重叠。
2. 适用第六条的案件，实际施工人向发包人直接请求的数额为零，只能依第七条行使代位权。
3. 两条路径下，发包人承担的数额都不超过实际施工人的到期债权额，也不超过发包人欠付的数额。

最高人民法院民一庭负责人就《建工解释二》答记者问的说明，属于不具约束力的说明材料，本模块只以两份司法解释的条文
为建模依据。

## 分流的表示

两份司法解释的规则用 `CnLaw.Kernel.Interpretation` 的候选解释分别建模，各自注明法源与适用范围。受理日决定哪一条
适用于个案，因此两份候选解释在同一案件上只有一条合资格，不构成解释分歧。

## 不在本模块范围

借用资质的单位或者个人向发包人主张权利，农民工请求先行垫付或者先行清偿，多层转包和多层违法分包，发包人欠付数额
的查明，实际施工人到期债权的认定，以及代位权的其余成立要件。
-/

namespace CnLaw.Semantics.ConstructionActualBuilderClaim

open CnLaw.Interpretation

/-- 《建工解释二》的施行日（2026 年 6 月 30 日，写作 `YYYYMMDD` 整数）。一审受理日达到该日的案件适用《建工解释二》，
受理日早于该日的案件适用《建工解释一》第四十三条第二款。 -/

def interp2EffectiveDay : Nat := 20260630

/-- 实际施工人向发包人主张权利时的事实记录。金额单位为分。 -/

structure Case where
  /-- 一审案件的受理日，写作 `YYYYMMDD` 整数。 -/

  acceptedDay : Nat
  /-- 实际施工人对转包人或者违法分包人的到期债权额。 -/

  dueClaim : Nat
  /-- 发包人欠付转包人或者违法分包人的建设工程价款数额。 -/

  owedByEmployer : Nat
  deriving Repr, DecidableEq

/-- 发包人承担数额的上限：到期债权额与欠付数额两者中的较小值。 -/

def recoveryCeiling (c : Case) : Nat := min c.dueClaim c.owedByEmployer

/-- 《建工解释一》第四十三条第二款的适用范围：一审受理日早于 2026 年 6 月 30 日。 -/

def art43Applies (c : Case) : Prop := c.acceptedDay < interp2EffectiveDay

/-- 《建工解释二》第六条的适用范围：一审受理日在 2026 年 6 月 30 日及之后。 -/

def interp2Applies (c : Case) : Prop := interp2EffectiveDay ≤ c.acceptedDay

/-- 实际施工人直接请求发包人承担的数额。适用《建工解释一》第四十三条第二款时，发包人在欠付建设工程价款范围内
承担责任；适用《建工解释二》第六条时，人民法院对向没有合同关系的发包人提出的请求不予支持，数额为零。 -/

def employerDirectAmount (c : Case) : Nat :=
  if c.acceptedDay < interp2EffectiveDay then recoveryCeiling c else 0

/-- 依《建工解释二》第七条行使代位权时可以向发包人主张的数额上限。《民法典》第五百三十五条第二款规定代位权的
行使范围以债权人的到期债权为限，发包人只在欠付数额内负有债务，故上限为两者中的较小值。 -/

def subrogationAmountCap (c : Case) : Nat := recoveryCeiling c

/-- 反空洞锚定理：受理日的悬崖。发包人欠付 100 万元，实际施工人的到期债权为 150 万元时，2026 年 6 月 29 日受理的
案件可以直接请求 100 万元，6 月 30 日受理的案件为零；到期债权为 60 万元时，6 月 29 日受理的案件为 60 万元，
6 月 30 日受理的案件为零。代位权路径的上限在两个受理日下相同。 -/

theorem direct_cliff_concrete :
    employerDirectAmount ⟨20260629, 150000000, 100000000⟩ = 100000000 ∧
    employerDirectAmount ⟨20260630, 150000000, 100000000⟩ = 0 ∧
    employerDirectAmount ⟨20260629, 60000000, 100000000⟩ = 60000000 ∧
    employerDirectAmount ⟨20260630, 60000000, 100000000⟩ = 0 ∧
    subrogationAmountCap ⟨20260629, 150000000, 100000000⟩ = 100000000 ∧
    subrogationAmountCap ⟨20260630, 150000000, 100000000⟩ = 100000000 ∧
    subrogationAmountCap ⟨20260629, 60000000, 100000000⟩ = 60000000 ∧
    subrogationAmountCap ⟨20260630, 60000000, 100000000⟩ = 60000000 := by
  decide

/-- 《建工解释一》第四十三条第二款：受理日早于 2026 年 6 月 30 日的案件，直接请求的数额等于到期债权额与欠付数额
两者中的较小值。 -/

theorem art43_direct_amount (c : Case) (h : art43Applies c) :
    employerDirectAmount c = recoveryCeiling c := by
  have h' : c.acceptedDay < interp2EffectiveDay := h
  simp [employerDirectAmount, h']

/-- 到期债权额与欠付数额中的较小值大于零时，直接请求的数额达到该较小值，当且仅当《建工解释一》第四十三条第二款
适用于本案。较小值为零时，两种规则下的数额都是零，不能据数额反推适用的规则。 -/

theorem art43_direct_amount_iff (c : Case) (hpos : 0 < recoveryCeiling c) :
    employerDirectAmount c = recoveryCeiling c ↔ art43Applies c := by
  rcases Nat.lt_or_ge c.acceptedDay interp2EffectiveDay with hlt | hge
  · constructor
    · intro _
      exact hlt
    · intro _
      simp [employerDirectAmount, hlt]
  · have hn : ¬ c.acceptedDay < interp2EffectiveDay := fun hlt =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hge)
    have hzero : employerDirectAmount c = 0 := by simp [employerDirectAmount, hn]
    constructor
    · intro heq
      have hceil : recoveryCeiling c = 0 := heq.symm.trans hzero
      exact absurd hceil (Nat.ne_of_gt hpos)
    · intro hap
      exact absurd hap (fun hn => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hn hge))

/-- 《建工解释二》第六条：受理日在 2026 年 6 月 30 日及之后的案件，直接请求的数额为零。 -/

theorem interp2_direct_amount_eq_zero (c : Case) (h : interp2Applies c) :
    employerDirectAmount c = 0 := by
  have hn : ¬ c.acceptedDay < interp2EffectiveDay := fun hlt =>
    Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt h)
  simp [employerDirectAmount, hn]

/-- 两种规则下，直接请求的数额都不超过到期债权额。 -/

theorem direct_amount_le_due_claim (c : Case) : employerDirectAmount c ≤ c.dueClaim := by
  unfold employerDirectAmount
  split
  · exact Nat.le_trans (Nat.min_le_left _ _) (Nat.le_refl _)
  · exact Nat.zero_le _

/-- 两种规则下，直接请求的数额都不超过发包人欠付的数额。 -/

theorem direct_amount_le_owed (c : Case) : employerDirectAmount c ≤ c.owedByEmployer := by
  unfold employerDirectAmount
  split
  · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_refl _)
  · exact Nat.zero_le _

/-- 代位权路径的上限不超过到期债权额。 -/

theorem subrogation_cap_le_due_claim (c : Case) : subrogationAmountCap c ≤ c.dueClaim := by
  exact Nat.min_le_left _ _

/-- 代位权路径的上限不超过发包人欠付的数额。 -/

theorem subrogation_cap_le_owed (c : Case) : subrogationAmountCap c ≤ c.owedByEmployer := by
  exact Nat.min_le_right _ _

/-- 代位权路径的上限是同时受两个数额约束的最大数额。 -/

theorem subrogation_cap_is_greatest_bound (c : Case) (y : Nat)
    (h1 : y ≤ c.dueClaim) (h2 : y ≤ c.owedByEmployer) : y ≤ subrogationAmountCap c := by
  unfold subrogationAmountCap recoveryCeiling
  omega

/-- 代位权路径的上限不因受理日而变化。 -/

theorem subrogation_cap_independent_of_acceptance_day (c : Case) (d1 d2 : Nat) :
    subrogationAmountCap { c with acceptedDay := d1 } =
      subrogationAmountCap { c with acceptedDay := d2 } := rfl

/-- 直接请求的数额不超过代位权路径的上限。 -/

theorem direct_amount_le_subrogation_cap (c : Case) :
    employerDirectAmount c ≤ subrogationAmountCap c := by
  unfold employerDirectAmount subrogationAmountCap
  split
  · exact Nat.le_refl _
  · exact Nat.zero_le _

/-- 到期债权额为零时，两条路径的数额都为零。 -/

theorem zero_claim_zero_recovery (c : Case) (h : c.dueClaim = 0) :
    employerDirectAmount c = 0 ∧ subrogationAmountCap c = 0 := by
  have hz : recoveryCeiling c = 0 := by
    unfold recoveryCeiling
    omega
  refine ⟨?_, hz⟩
  unfold employerDirectAmount
  split
  · exact hz
  · rfl

/-- 发包人欠付数额为零时，两条路径的数额都为零。 -/

theorem zero_owed_zero_recovery (c : Case) (h : c.owedByEmployer = 0) :
    employerDirectAmount c = 0 ∧ subrogationAmountCap c = 0 := by
  have hz : recoveryCeiling c = 0 := by
    unfold recoveryCeiling
    omega
  refine ⟨?_, hz⟩
  unfold employerDirectAmount
  split
  · exact hz
  · rfl

/-! ### 两条规则的候选解释与案件结论 -/

/-- 《建工解释一》第四十三条第二款的候选解释。该款对 2026 年 6 月 30 日起新受理的一审案件不再适用。 -/

def art43Candidate : Candidate Case :=
  { id := "construction-interp1-art43-paragraph-2"
    provisionId := "法释〔2020〕25号第四十三条第二款"
    methods := [.literal]
    basis := ⟨.judicialInterpretation,
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（一）第四十三条第二款",
      "法释〔2020〕25号", some 20210101, none,
      "仅适用于一审受理日早于2026年6月30日的案件（《建工解释二》第二十三条第二款）"⟩
    status := .activeAuthoritative
    applies := art43Applies
    holds := fun c => employerDirectAmount c = recoveryCeiling c ∧
      subrogationAmountCap c = recoveryCeiling c }

/-- 《建工解释二》第六条、第七条的候选解释，适用于 2026 年 6 月 30 日起新受理的一审案件。 -/

def interp2Candidate : Candidate Case :=
  { id := "construction-interp2-article-6-7"
    provisionId := "法释〔2026〕12号第六条、第七条"
    methods := [.literal]
    basis := ⟨.judicialInterpretation,
      "最高人民法院关于审理建设工程施工合同纠纷案件适用法律问题的解释（二）第六条、第七条",
      "法释〔2026〕12号", some 20260630, none,
      "适用于2026年6月30日起新受理的一审案件（第二十三条第二款）"⟩
    status := .activeAuthoritative
    applies := interp2Applies
    holds := fun c => employerDirectAmount c = 0 ∧ subrogationAmountCap c = recoveryCeiling c }

/-- 本模块的现行候选解释集合。 -/

def candidates : List (Candidate Case) := [art43Candidate, interp2Candidate]

theorem art43_isCurrent : art43Candidate.isCurrent = true := rfl

theorem interp2_isCurrent : interp2Candidate.isCurrent = true := rfl

theorem art43_mem : art43Candidate ∈ candidates := by
  simp [candidates]

theorem interp2_mem : interp2Candidate ∈ candidates := by
  simp [candidates]

/-- 两条候选解释的适用范围互不重叠：同一案件不会同时落入两条。 -/

theorem regimes_disjoint (c : Case) : ¬ (art43Applies c ∧ interp2Applies c) := fun ⟨h1, h2⟩ =>
  Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 h2)

/-- 两条候选解释的适用范围覆盖全部案件：同一案件必有一条适用。 -/

theorem regimes_exhaustive (c : Case) : art43Applies c ∨ interp2Applies c :=
  Nat.lt_or_ge c.acceptedDay interp2EffectiveDay

theorem interp2_not_eligible_for_old_case (c : Case) (day : Nat) (h : art43Applies c) :
    ¬ interp2Candidate.eligibleAt day c := fun ⟨_, _, helig⟩ => regimes_disjoint c ⟨h, helig⟩

theorem art43_not_eligible_for_new_case (c : Case) (day : Nat) (h : interp2Applies c) :
    ¬ art43Candidate.eligibleAt day c := fun ⟨_, _, helig⟩ => regimes_disjoint c ⟨helig, h⟩

/-- 受理日早于 2026 年 6 月 30 日的案件：《建工解释一》第四十三条第二款是唯一合资格的解释，案件结论是
直接请求的数额与代位权路径的上限都等于到期债权额与欠付数额中的较小值。 -/

theorem art43_conclusion_for_old_case (c : Case) (day : Nat)
    (h : art43Applies c) (hday : 20210101 ≤ day) :
    ConclusionAt candidates day c
      (employerDirectAmount c = recoveryCeiling c ∧ subrogationAmountCap c = recoveryCeiling c) := by
  refine ⟨⟨art43Candidate, art43_mem, art43_isCurrent, ?_, h⟩, ?_⟩
  · simp only [art43Candidate, AuthorityBasis.activeOn]
    simpa using hday
  · intro cand hmem helig
    rcases List.mem_cons.mp hmem with hcand | hmem'
    · subst hcand
      exact Iff.rfl
    · rcases List.mem_cons.mp hmem' with hcand | hnil
      · subst hcand
        exact absurd helig (interp2_not_eligible_for_old_case c day h)
      · cases hnil

/-- 受理日在 2026 年 6 月 30 日及之后的案件：《建工解释二》第六条、第七条是唯一合资格的解释，案件结论是
直接请求的数额为零，代位权路径的上限仍为到期债权额与欠付数额中的较小值。 -/

theorem interp2_conclusion_for_new_case (c : Case) (day : Nat)
    (h : interp2Applies c) (hday : 20260630 ≤ day) :
    ConclusionAt candidates day c
      (employerDirectAmount c = 0 ∧ subrogationAmountCap c = recoveryCeiling c) := by
  refine ⟨⟨interp2Candidate, interp2_mem, interp2_isCurrent, ?_, h⟩, ?_⟩
  · simp only [interp2Candidate, AuthorityBasis.activeOn]
    simpa using hday
  · intro cand hmem helig
    rcases List.mem_cons.mp hmem with hcand | hmem'
    · subst hcand
      exact absurd helig (art43_not_eligible_for_new_case c day h)
    · rcases List.mem_cons.mp hmem' with hcand | hnil
      · subst hcand
        exact Iff.rfl
      · cases hnil

/-- 代位权路径的上限在两种规则下相同：无论受理日是哪一天，全部合资格的解释对该上限的结论一致。 -/

theorem subrogation_conclusion_in_both_regimes (c : Case) (day : Nat)
    (hday1 : 20210101 ≤ day) (hday2 : 20260630 ≤ day) :
    ConclusionAt candidates day c (subrogationAmountCap c = recoveryCeiling c) := by
  rcases regimes_exhaustive c with hold | hnew
  · obtain ⟨⟨cand, hmem, helig⟩, hall⟩ := art43_conclusion_for_old_case c day hold hday1
    refine ⟨⟨cand, hmem, helig⟩, fun cand' hmem' helig' => ?_⟩
    have hiff := hall cand' hmem' helig'
    exact ⟨fun hh => (hiff.mp hh).2,
      fun hsub => hiff.mpr ⟨art43_direct_amount c hold, hsub⟩⟩
  · obtain ⟨⟨cand, hmem, helig⟩, hall⟩ := interp2_conclusion_for_new_case c day hnew hday2
    refine ⟨⟨cand, hmem, helig⟩, fun cand' hmem' helig' => ?_⟩
    have hiff := hall cand' hmem' helig'
    exact ⟨fun hh => (hiff.mp hh).2,
      fun hsub => hiff.mpr ⟨interp2_direct_amount_eq_zero c hnew, hsub⟩⟩

/-- 受理日前后相差一日的两个案件，发包人欠付 100 万元、到期债权 150 万元：6 月 29 日受理的案件，全部合资格的
解释都得出可以直接请求 100 万元的结论。 -/

theorem direct_conclusion_before_effective_day (day : Nat) (hday : 20210101 ≤ day) :
    ConclusionAt candidates day ⟨20260629, 150000000, 100000000⟩
      (employerDirectAmount ⟨20260629, 150000000, 100000000⟩ = 100000000) := by
  obtain ⟨⟨cand, hmem, helig⟩, hall⟩ :=
    art43_conclusion_for_old_case ⟨20260629, 150000000, 100000000⟩ day (by simp [art43Applies, interp2EffectiveDay]) hday
  refine ⟨⟨cand, hmem, helig⟩, fun cand' hmem' helig' => ?_⟩
  have hiff := hall cand' hmem' helig'
  refine hiff.trans ?_
  constructor
  · intro h
    exact h.1.trans (by decide)
  · intro h
    exact ⟨h.trans (by decide), by decide⟩

/-- 同一组债权和欠付数额，受理日改为 6 月 30 日：合资格的《建工解释二》第六条给出的数额是零，
因此不能得出可以直接请求 100 万元的结论。 -/

theorem direct_full_amount_not_concludable_on_effective_day (day : Nat)
    (hday : 20260630 ≤ day) :
    ¬ ConclusionAt candidates day ⟨20260630, 150000000, 100000000⟩
      (employerDirectAmount ⟨20260630, 150000000, 100000000⟩ = 100000000) := by
  intro ⟨⟨_, _, _⟩, hall⟩
  have helig : interp2Candidate.eligibleAt day ⟨20260630, 150000000, 100000000⟩ := by
    refine ⟨interp2_isCurrent, ?_, by simp [interp2Candidate, interp2Applies, interp2EffectiveDay]⟩
    simp only [interp2Candidate, AuthorityBasis.activeOn]
    simpa using hday
  have hiff := hall interp2Candidate interp2_mem helig
  have hh : interp2Candidate.holds ⟨20260630, 150000000, 100000000⟩ :=
    ⟨interp2_direct_amount_eq_zero ⟨20260630, 150000000, 100000000⟩ (by simp [interp2Applies, interp2EffectiveDay]), by decide⟩
  exact absurd (hiff.mp hh) (by decide)

/-- 同一组债权和欠付数额，受理日改为 6 月 30 日：全部合资格的解释都得出直接请求的数额为零的结论。 -/

theorem direct_zero_conclusion_on_effective_day (day : Nat) (hday : 20260630 ≤ day) :
    ConclusionAt candidates day ⟨20260630, 150000000, 100000000⟩
      (employerDirectAmount ⟨20260630, 150000000, 100000000⟩ = 0) := by
  obtain ⟨⟨cand, hmem, helig⟩, hall⟩ :=
    interp2_conclusion_for_new_case ⟨20260630, 150000000, 100000000⟩ day (by simp [interp2Applies, interp2EffectiveDay]) hday
  refine ⟨⟨cand, hmem, helig⟩, fun cand' hmem' helig' => ?_⟩
  have hiff := hall cand' hmem' helig'
  exact ⟨fun hh => (hiff.mp hh).1, fun h => hiff.mpr ⟨h, by decide⟩⟩

/-- Main.lean 演示输出入口（由 Main 以单条语句调用）。 -/

def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《建工解释一》第43条第2款与《建工解释二》第6、7条：实际施工人向发包人主张权利按一审受理日分流"
  IO.println s!"    - 欠付100万元、到期债权150万元：6月29日受理直接请求 {repr (employerDirectAmount ⟨20260629, 150000000, 100000000⟩)} 分，6月30日受理 {repr (employerDirectAmount ⟨20260630, 150000000, 100000000⟩)} 分"
  IO.println s!"    - 代位权路径上限：6月29日 {repr (subrogationAmountCap ⟨20260629, 150000000, 100000000⟩)} 分，6月30日 {repr (subrogationAmountCap ⟨20260630, 150000000, 100000000⟩)} 分，不因受理日变化"
  IO.println s!"    - 到期债权60万元：6月29日直接请求 {repr (employerDirectAmount ⟨20260629, 60000000, 100000000⟩)} 分，6月30日直接请求 {repr (employerDirectAmount ⟨20260630, 60000000, 100000000⟩)} 分"

end CnLaw.Semantics.ConstructionActualBuilderClaim
