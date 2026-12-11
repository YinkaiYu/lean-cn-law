# 法条与 Lean 4 形式化声明映射表（Legal Mapping）

本索引提供中国现行法律条文（`corpus/*.md`）与仓库内 Lean 4 模块、结构化数据、可执行函数及证明定理的双向检索，方便法学审阅者核对“哪一条法条对应哪一段代码与定理”。

---

## 一、全量骨架层（自动抽取与内核校验）

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/labor_contract_law.md`](../corpus/labor_contract_law.md) | `法律/劳动合同法` | `CnLaw.Generated.LaborContractLaw` | 98 | 152 | `labor_contract_law_numbering_ok` |
| [`corpus/labor_contract_law_impl.md`](../corpus/labor_contract_law_impl.md) | `行政法规/中华人民共和国劳动合同法实施条例` | `CnLaw.Generated.LaborContractLawImpl` | 38 | 40 | `labor_contract_law_impl_numbering_ok` |
| [`corpus/income_tax_law.md`](../corpus/income_tax_law.md) | `法律/个人所得税法` | `CnLaw.Generated.IncomeTaxLaw` | 22 | 43 | `income_tax_law_numbering_ok` |
| [`corpus/income_tax_impl.md`](../corpus/income_tax_impl.md) | `行政法规/中华人民共和国个人所得税法实施条例` | `CnLaw.Generated.IncomeTaxImpl` | 36 | 52 | `income_tax_impl_numbering_ok` |
| [`corpus/civil_code_succession.md`](../corpus/civil_code_succession.md) | `法律/民法典`（第1119–1163条） | `CnLaw.Generated.CivilCodeSuccession` | 45 | 71 | `civil_code_succession_numbering_ok` |
| [`corpus/civil_code_succession_interp1.md`](../corpus/civil_code_succession_interp1.md) | `司法解释/最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）` | `CnLaw.Generated.CivilCodeSuccessionInterp1` | 45 | 52 | `civil_code_succession_interp1_numbering_ok` |

跨文本结构证明位于 [`CnLaw/Generated/SkeletonProofs.lean`](../CnLaw/Generated/SkeletonProofs.lean)：
- `all_resolved_refs_sound`（证明全部 90 处体内唯一去重交叉引用目标真实存在且现行有效）
- `labor_hierarchy_ok`、`tax_hierarchy_ok`、`succession_hierarchy_ok`（证明上下位法效力位阶一致）

---

## 二、《劳动合同法》及《实施条例》语义映射（`CnLaw/Semantics/LaborContract.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《劳动合同法》第12条、第19条第1/3款、第70条 | 合同类型与最长试用期上限（1/2/6个月、非全日制与任务型0个月） | `ContractKind`, `maxProbationMonths` | `probation_cliff_at_36_months` |
| 《劳动合同法》第20条 + 《实施条例》第15条 | 试用期工资底线（80%与当地最低工资） | `minProbationWageFen` | — |
| 《劳动合同法》第14条第2款第(三)项 + 第44条第(一)项 | 连续两次固定期限合同续订无固定期限的北京/上海口径分歧 | `Art14SecondTermInterpretation`, `mustSignOpenEnded` | `art14_interpretation_divergence` |
| 《劳动合同法》第47条第1款、第2款 | 经济补偿计算（半月折算、3倍社平与12年双封顶） | `Tenure`, `countedHalfMonths`, `severanceFen` | `severance_monotone_when_tenure_le_12y`, `severance_non_monotone_cliff`, `severance_cliff_concrete_20y` |
| 《劳动合同法》第47条第2款（修法草案补丁） | 方案 A（解除12年耦合）与方案 B（统一36倍社平总额上限） | `severancePatchedFen`, `severancePatchedTotalCapFen` | `severance_patched_monotone_wage`, `severance_patched_monotone_tenure`, `severance_total_cap_monotone_wage`, `severance_total_cap_monotone_tenure` |
| 《劳动合同法》第87条 + 《实施条例》第25条 | 违法解除/终止赔偿金（2N） | `unlawfulTerminationDamagesFen` | `unlawful_damages_eq_two_times_severance` |
| 《劳动合同法》第40条、第47条第3款 + 《实施条例》第20条 | 代通知金（上月工资）vs 经济补偿（12个月均薪）口径对比及统一补丁 | `noticePayFen`, `avg12MonthWageFen`, `noticePayPatchedFen` | `notice_pay_base_divergence`, `notice_pay_patched_eq_severance_base` |
| 《劳动合同法》第82条第1款 + 《实施条例》第6条、第7条 | 未签书面合同双倍工资差额月数上限（11个月） | `doubleWagePenaltyMonths` | `double_wage_max_11_months` |

---

## 三、《个人所得税法》及年终奖政策映射（`CnLaw/Semantics/IncomeTax.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《个人所得税法》第2条第1款第1–4项、第6条第2款 | 综合所得（工资100%、劳务80%、特许权80%、稿酬56%） | `ComprehensiveGross`, `comprehensiveIncomeAmountFen` | — |
| 《暂行办法》（国发〔2023〕13号提高标准后）第20条 | 七项专项附加扣除与房贷/房租互斥 | `SpecialAdditionalDeductions`, `specialAdditionalTotalFen` | — |
| 《个人所得税法》第3条第(一)项、第6条第1款第(一)项及税率表一 | 7级超额累进速算扣除法 vs 逐级分段累加法 | `comprehensiveTaxQuickFen`, `comprehensiveTaxBracketSumFen`, `comprehensiveNetFen` | `comprehensive_quick_eq_bracket_sum`, `comprehensive_net_monotone`, `comprehensive_net_strictly_monotone_yuan` |
| 财税〔2018〕164号 & 财政部 税务总局公告2023年第30号 | 年终奖单独计税公式与6大跳档悬崖 | `bonusSeparateTaxFen`, `bonusSeparateNetFen` | `bonus_cliff_36k` .. `bonus_cliff_960k`, `bonus_all_six_cliffs` |
| 年终奖政策衔接修法草案 | 将月速算扣除数修正为 `12 × 月速算扣除数` | `bonusPatchedTaxFen`, `bonusPatchedNetFen` | `bonus_patched_monotone`, `bonus_patched_strictly_monotone_yuan` |
| 《个人所得税法》第6条第1款第(一)项 vs 2023年第30号公告第2条 | 低薪“负税基陷阱”与自动择优 | `totalTaxSeparateFen`, `totalTaxCombinedFen`, `optimalBonusChoice` | `optimalBonusChoice_spec`, `combined_zero_when_total_le_deduction`, `separate_tax_negative_base_trap` |

---

## 四、《民法典》第六编（继承）及司法解释（一）映射（`CnLaw/Semantics/Succession.lean`）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《民法典》第1123条 | 遗赠扶养协议 > 遗嘱/遗赠 > 法定继承 | `SuccessionMode`, `resolveSuccessionMode` | `mode_priority_agreement` |
| 《民法典》第1125条第1–2款 | 继承权绝对丧失（1-2项）与宽恕恢复（3-5项） | `DisqualifyReason`, `retainsRight` | `absolute_cannot_be_forgiven`, `relative_forgiven_restores` |
| 《民法典》第1127、1128、1129、1130(1)、1155、1160条 | 法定继承均等基准全量分配（直系无限代位、旁系1代代位、丧偶儿媳/女婿、胎儿保留份、收归国有/集体；不含酌情增减分产） | `LinealDescendant`, `SiblingBranch`, `FamilyCase`, `statutoryDistribute` | `statutory_shares_conserved`, `second_order_zero_when_first_order_present`, `subrogation_branch_sum_eq_share`, `subrogation_per_stirpes_conserved` |
| 《民法典》第1121条第2款（及补丁草案） | 同一事件死亡先后推定漏洞（均无其他继承人死锁 + 非传递性） | `diesBeforeLiteral`, `mutuallyEligible`, `resolveDeathOrderPatched` | `art1121_both_no_other_heirs_contradiction`, `art1121_kinship_not_transitive`, `art1121_patched_asymmetric` |
| 《民法典》第1134–1137条、第1142条第3款（及补丁） | 遗嘱日期仅到“年、月、日”导致同日多份抵触遗嘱无唯一最大值 | `FormalWill`, `dateLater`, `resolveConflictingWillsPatched` | `art1142_same_day_wills_no_unique_latest`, `art1142_patched_strict_later_wins`, `art1142_patched_same_day_conflict_symmetric` |
| 《民法典》第1124条第1款 vs 第2款 | 沉默期限与推定相反：遗产处理前未书面放弃视为接受 vs 知悉后60日未表示视为放弃 | `silenceOutcomeAfterDeadline` | `art1124_silence_asymmetry` |
| 《民法典》第1128条第1款 vs 第2款 | 直系代位无限深度 vs 旁系代位截断于第1代 | `canSubrogateAtDepth` | `art1128_subrogation_depth_asymmetry` |

---

<!-- phase:v0.2 -->

## 五、《企业破产法》骨架与语义映射（`CnLaw/Semantics/Bankruptcy.lean`，第二阶段 v0.2 增量）

### 1. 语料骨架与交叉引用验证

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/enterprise_bankruptcy_law.md`](../corpus/enterprise_bankruptcy_law.md) | `法律/企业破产法` | `CnLaw.Generated.EnterpriseBankruptcyLaw` | 136 | 231 | `enterprise_bankruptcy_law_numbering_ok` |

- `all_resolved_refs_sound`（在第一期 90 处基础上新增《企业破产法》49 处体内交叉引用，全库累计 139 处唯一去重目标经证明全部真实存在且现行有效）。

### 2. 语义建模与证明映射

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《企业破产法》第109条、第110条 | 别除权优先受偿与不足额转普通债权 | `securedRecoveryFen`, `securedDeficiencyFen`, `collateralSurplusFen` | `secured_claim_split_conserved`, `collateral_value_split_conserved` |
| 《企业破产法》第43条第1–2款、第113条第1款 | 破产费用 → 共益债务 → 职工债权 → 社保与税款 → 普通破产债权的清偿顺位 | `waterfall`, `ClaimClasses`, `Distribution`, `liquidate` | `waterfall_conserved`, `waterfall_strict_priority`, `liquidate_conserved`, `liquidate_no_overpayment`, `liquidate_ordinary_paid_implies_senior_full`, `liquidate_tax_paid_implies_employee_full`, `liquidate_monotone_assets` |
| 《企业破产法》第43条第3款、第113条第2款 | 同一顺序按比例分配（向下取整到分） | `proRataFen`, `proRataAll` | `proRata_le_claim`, `proRata_monotone_claim`, `proRata_sum_le_div`, `proRata_total_le_pool`, `div_add_div_le_add_div` |
| 《企业破产法》第41条、第42条、第43条第1款 vs 第2款（及补丁） | “随时清偿”与“先行清偿破产费用”的到期先后依赖 | `ExpenseEvent`, `payAsYouGo`, `expensesByPriority` | `art43_pay_as_you_go_path_dependence`, `art43_patched_order_independent`, `art43_patched_fees_first` |
| 《企业破产法》第59条第3款、第61条第1款、第64条第1款（及补丁） | 一般决议双重门槛与债权额分子口径分裂 | `Voter`, `Art64AmountReading`, `art64Passes`, `art64PatchedPasses` | `art64_secured_voter_amount_divergence`, `art64_unsecured_only_ratio_le_one`, `art64_patched_ratio_le_one`, `art64_patched_agrees_when_no_secured`, `amountWhere_mono`, `amountWhere_congr` |
| 《企业破产法》第84条第2款 | 重整计划草案分组表决（出席人数过半 + 该组债权总额三分之二）与隐含出席门槛 | `art84GroupPasses` | `art84_fails_when_attendance_below_two_thirds`, `art84_unanimous_attendees_still_fail` |
| 《企业破产法》第87条第2款第3项 | 普通债权清偿比例的清算底线，或普通债权组已通过 | `art84GroupPasses`, `liquidate`, `art87OrdinaryCondition` | `art87_none_iff`, `art87_dissenting_group_iff`, `art87_one_fen_boundary`, `art87_zero_liquidation_floor`, `art87_assenting_group` |
| 《企业破产法》第113条第3款（及补丁） | 董事、监事和高级管理人员工资“按照平均工资计算”的字面替换与封顶补丁 | `execWageLiteralFen`, `execWagePriorityFen`, `execWageOrdinaryFen` | `art113_exec_wage_literal_exceeds_actual_debt`, `art113_exec_wage_concrete_supervisor`, `exec_wage_patched_le_actual`, `exec_wage_patched_split_conserved`, `exec_wage_patched_eq_literal_when_high`, `exec_wage_patched_monotone` |
| 《企业破产法》第31条、第32条（及政策备选） | 撤销权临界期以受理日为锚 | `withinAvoidanceWindow`, `withinAvoidanceWindowPatched` | `avoidance_window_antitone_in_acceptance`, `avoidance_lost_by_acceptance_delay`, `art31_window_concrete_acceptance_delay`, `avoidance_patched_independent_of_acceptance`, `avoidance_patched_covers_review_period` |

未建模事项：第132条历史过渡规则、第82条第2款小额债权组与阶梯/延期/非现金清偿估值、第87条强制批准的其余条件、第18条待履行合同的解除期限，以及一切需要人民法院个案裁量的事项。

---

## 六、劳动与人事争议司法解释增补（`CnLaw/Semantics/LaborDispute.lean`，第二阶段 v0.2 增量）

第一期试点之后新增 6 份劳动与人事争议司法解释及批复（共 96 条编号条文 + 1 份保留原分段的无条号批复），涵盖《劳动争议司法解释（一）》第 32 条第 1 款自 2025-09-01 废止的局部时效追溯与历史引用定位，以及《劳动争议司法解释（二）》第 18–20 条、事业单位全日制学历教育服务期批复（法释〔2026〕14 号）、《工伤保险行政案件规定》第 3 条的小范围规则模型（18 条公开定理）。完整语料来源、版本边界与核心规则说明见 [劳动与人事争议：司法解释增补](labor-judicial-interpretations.md)。

---

## 七、民法典配套及相关司法解释增补（`CnLaw/Semantics/CivilProcedureAndCompensation.lean`，第二阶段 v0.2 增量）

在继承编既有基础上新增 26 件民法典配套及相关民事司法解释与规定（以官方正式版本及修正重刊文本固定 SHA-256，纳入 `all_resolved_refs_sound` 全库跨条文引用验证与 `CnLaw/Semantics/CivilProcedureAndCompensation.lean` 边界核验模块，含 31 条公开定理），覆盖民法典时间效力与建工/道交/人身损害过渡边界、建工价款与动产价款超级优先权登记顺位、交通事故实际受偿上限与追偿及人身损害赔偿年限边界。完整 26 件语料清单、版本边界与规则说明见 [民法典配套及相关司法解释](civil-judicial-interpretations.md)。

《担保制度解释》（法释〔2020〕28号，2021-01-01 施行）第 57 条第 1、3 款在同一动产和同一在先浮动抵押权的限定场景下有如下映射。

| 条款 | 可执行规则 | 全称证明 |
|---|---|---|
| 第 1 款第 1–3 项 | `listedPriceClaimant` 区分出卖人抵押或保留所有权、价款融资抵押和融资租赁出租人。`art57FloatingPriority` 核对交易类型、担保合同目的、动产身份、在先浮动抵押及登记期限。 | `art57_listed_forms`、`art57_floating_priority_iff`、`art57_registration_boundary` |
| 第 3 款 | `art57ClaimOrder` 对两项在上述场景中均具备优先资格的请求比较登记顺序。任一缺少资格、登记先后不明或时间相同，模型均不给出严格先后。 | `art57_qualified_key_iff`、`art57_claim_order_iff`、`art57_no_strict_order_iff` |

调用方须核实交易事实与登记记录，按适用的期间规则认定交付后登记所处的期限日及截止时点。期限日与登记先后分别输入，同一日可以分出先后。本次核验限于第 1 款主张及其与第 3 款的衔接。

---

## 八、《劳动合同法》试用期工资底线增补（`CnLaw/Semantics/LaborContract.lean`，第二阶段 v0.2 增量）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《劳动合同法》第20条 + 《实施条例》第15条 | 试用期工资底线（第20条窄域/宽域解读与《实施条例》第15条对比、“或者”就低/就高分裂、无相同岗位 `Option Nat` 退化及精确向上取整到分补丁） | `ceilEightyPercentFen`, `ProbationWageRegime`, `probationWageFloorFen`, `probationWagePatchedFen` | `probation_wage_no_same_post`, `probation_wage_legacy_agrees_when_div5`, `probation_wage_impl_le_statute`, `probation_wage_hierarchy_downgrade`, `probation_wage_hierarchy_downgrade_max`, `probation_wage_min_le_max`, `probation_wage_or_ambiguity_impl`, `probation_wage_or_ambiguity_statute`, `probation_wage_or_ambiguity_concrete`, `probation_wage_patched_exact_bounds_and_minimal`, `probation_wage_patched_monotone` |

未建模事项：集体合同工资标准、本单位岗位可比性事实认定、用人单位注册地与合同履行地最低工资选择规则（《实施条例》第14条），以及方案 A 下同岗最低档 80% 高于转正约定工资时的后续薪资协商调整。

---

## 九、《中华人民共和国公司法》（2023 修订）骨架与语义映射（`CnLaw/Semantics/CompanyLaw.lean`，第二阶段 v0.2 增量）

### 1. 语料骨架与交叉引用验证

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/company_law.md`](../corpus/company_law.md) | `法律/公司法` | `CnLaw.Generated.CompanyLaw` | 266 | 490 | `company_law_numbering_ok` |

- `all_resolved_refs_sound`（在既有 274 处基础上新增《公司法》84 处法内交叉引用及《生态环境侵权司法解释》第 14 条指向《公司法》第 21 条的 1 处跨法引用，全库累计 **359 处**唯一去重目标经证明全部真实存在且现行有效，另有 1 处已废止历史引用及 329 处《民法典》跨编外部引用）。

### 2. 语义建模与证明映射（共 49 条公开语义定理 + 2 条骨架定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《公司法》第214条第3款 | 法定公积金转增注册资本 25% 留存底线与任意有限轮次抗分拆 | `reserveConversionValid`, `reserveConversionRoundsValid` | `art214_conversion_equity_conserved`, `art214_max_conversion_bound`, `art214_splitting_cannot_exceed_single_round`, `art214_arbitrary_rounds_cannot_exceed_single_round`, `art214_arbitrary_rounds_equity_conserved` |
| 《公司法》第142条第3款、第213条 | 无面额股计入注册资本二分之一底线与资本公积金守恒 | `noParSplitValid`, `noParCapitalReserve` | `art142_no_par_conserved` |
| 《公司法》第236条第2款、第237条 | 非破产清算分配顺位守恒、全额先偿与资不抵债转破产分流 | `LiquidationClaims`, `LiquidationDist`, `art237MustApplyBankruptcy`, `liquidateCompany` | `art236_liquidation_conserved`, `art236_shareholders_paid_implies_all_creditors_full`, `art236_solvent_liquidation_full_payment`, `art237_insolvent_leaves_zero_for_shareholders` |
| 《公司法》第265条第（二）项（对照 2018 年第216条及补丁） | “控股股东”严格字面模型在 50% 处的漏空与单调补丁 | `isControllingLiteral`, `isControlling2018`, `isControllingPatched` | `art265_exact_half_excluded`, `art265_non_monotone_at_half`, `art265_2018_had_no_half_gap`, `art265_patched_monotone`, `art265_patched_exact_half_semantics`, `art265_patched_agrees_away_from_half` |
| 《公司法》第252条（及政策备选补丁） | 虚假出资/未按期出资法定罚款区间潜在倒挂（精确交叉相乘与按分上下取整） | `art252OrdinaryFineValid`, `art252SeriousFineValid`, `art252SeriousMinCeilFen`, `art252SeriousMaxFloorFen`, `art252SeriousFinePatchedValid` | `art252_discrete_bounds_iff`, `art252_disjoint_penalty_inversion`, `art252_ceiling_inversion`, `art252_concrete_inversion`, `art252_patched_no_inversion`, `art252_patched_nonempty`, `art252_patched_iff_original_above_4m` |
| 《公司法》第115条第1款、第159条第2款（排期模型观察，未计入缺陷表） | 临时股东会 15 日最短通知与 20 日名册冻结期排期窗口重叠及可兼容路径 | `MeetingKind`, `minNoticeDays`, `noticeValid`, `inRegisterFreezeLiteral`, `inRegisterFreezePatched` | `art159_egm_15day_overlaps_freeze_window`, `art159_egm_20day_notice_avoids_overlap`, `art159_concrete_scheduling_contrast`, `art159_patched_no_overlap_before_notice` |
| 《公司法》第52条第2款、第66条第3款（及最大余数法补缴规则） | 失权股权减资表决权条件僵局、有效分母守恒与按分最大余数法逐户/总额守恒 | `llcSpecialResolutionLiteral`, `llcSpecialResolutionPatched`, `backfillNumerator`, `backfillFloorFen`, `maxRem`, `countPosRem`, `bumpFirstEq`, `applyBumps`, `backfillExactFen` | `art52_art66_reduction_deadlock_if_unadjusted`, `art52_art66_concrete_deadlock`, `art52_art66_patched_unanimous_passes`, `art52_backfill_empty_others_impossible`, `art52_raw_ratio_shortfall`, `art52_renormalized_rational_conserved`, `art52_floor_sum_le_forfeited`, `art52_exact_fen_conserved`, `art52_exact_fen_pointwise_bracket`, `art52_exact_fen_zero_weight_pays_zero`, `art52_backfill_concrete` |
| 《公司法》第15条第3款（联动《担保制度解释》第10条及补丁） | 特定全员回避场景（含 `.guaranteedControllerControlsAll`）内部决议空集与一人股份公司空白 | `art15GuaranteePasses`, `GuaranteeCompanyProfile`, `securityInterpArt10BarsProceduralDefense`, `art15GuaranteePatched` | `art15_empty_eligible_impossible`, `art15_security_interp_gap_for_one_person_jsc`, `art15_patched_unblocks_empty_set`, `art15_patched_agrees_when_eligible_pos` |
| 《公司法》第152条第1款 | 授权资本制“三年内 50%”普通股股本数量占比（静态累计 vs 假设动态滚雪球及全称超限拒否边界） | `authCapStaticValid`, `applyDynamicTranches` | `art152_dynamic_two_tranches_dilutes_below_half`, `art152_dynamic_tranches_some_eq`, `art152_dynamic_tranches_append`, `art152_dynamic_tranches_none_iff`, `art152_static_preserves_two_thirds_share_ratio` |
| 《公司法》第116条第2–3款、第103条、第104条 | 限定前提下股份公司股东会无最低出席门槛 vs 成立大会过半出席门槛 | `jscResolutionPasses`, `foundingMeetingPasses` | `art116_zero_quorum_single_share_passes`, `art103_founding_meeting_exceeds_quarter` |

未建模事项：第 266 条第 2 款存量公司五年出资期限过渡安排（由国务院另行规定）、第 144–146 条类别股精细组合表决、上市证券监管细则以及一切需要公司登记机关或人民法院个案裁量的开放纹理条款（103 条）。

---

## 十、《中华人民共和国刑法》（第一编 总则）骨架与第 69 条映射（`CnLaw/Semantics/CriminalLaw.lean`，第二阶段 v0.2 增量）

### 1. 语料骨架与增设条号定位

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条号数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/criminal_law_general.md`](../corpus/criminal_law_general.md)（[官方刊本](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)） | `法律/刑法` | `CnLaw.Generated.CriminalLawGeneral` | 103 | 169 | `criminal_law_general_numbering_ok` |

- 第一编（2023 年修正本）共含 103 个官方条号（第 1 至 101 条以及增设的第 17 条之一、第 37 条之一），增设条号存储于 `Sec`（`articleNo` + `articleSuffix`，节编号如 `criminal_law_general#art17_1`）并经 `Sec.articleId` 投影为内核 `ArticleId`（`base` + `suffix`）；`CnLaw.Generated.criminal_law_general_numbering_ok` 与 `criminal_law_general_increasing_ok` 核验条序，生成器另通过 `check_criminal_general_inventory` 逐项比对全部 103 个条号。
- `all_resolved_refs_sound`（在既有 359 处基础上新增《刑法》总则 16 处体内交叉引用，截至该增量累计 **375 处**唯一去重目标经证明全部真实存在且现行有效；另有 1 处历史废止定位与 330 处外部引用——其中《民法典》329 处、《刑法》第 37 条之一第 2 款指向分则第 313 条 1 处）。引用统计仅涵盖提取器识别的写法，例如第 12 条的章、节引用和第 17 条的“前三款”尚未展开。

### 2. 语义建模与证明映射（共 6 条公开语义定理 + 2 条骨架定理）

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《刑法》第69条第1款（结合第45条、第99条） | 同次判决数项普通有期徒刑的执行刑期闭区间（35 年分档上限与软件实现回归反例） | `SentenceRange`, `art69CapMonths`, `art69FixedTermRange` | `art69_supported_iff`, `art69_range_spec`, `art69_range_nonempty`, `art69_range_perm`, `art69_35_year_boundary`, `art69_pairwise_cap_loses_total` |

未建模事项：死刑与无期徒刑吸收、同种拘役/管制并罚上限及异种主刑并罚（第 69 条第 1–2 款）、死缓/无期徒刑减刑（第 50、78、80 条）、附加刑（第 69 条第 3 款）、漏罪与新罪裁判执行时间线（第 70、71 条）、判决执行前先行羁押折抵（第 47 条），以及法院在合法区间内的个案酌定量刑。

## 十一、《民法典》合同编骨架与定金语义映射（第二阶段 v0.2 增量）

### 1. 语料骨架

[`corpus/civil_code_contracts.md`](../corpus/civil_code_contracts.md) 对应 `lexifina/china-law` 的 `法律/民法典` 与骨架模块 `CnLaw.Generated.CivilCodeContracts`，收录第463—988条共526条、727款、101项。条号连续性由 `civil_code_contracts_numbering_ok` 证明。合同编与继承编之间的已收录目标按条号分流；已收录总则编目标转为库内可验证；尚未收录的人格权、婚姻家庭、侵权责任及附则目标保留为外部引用，不冒充已核验目标。全部 526 个条号与 727 款均进入内核骨架。

### 2. 语义与证明（`CnLaw/Semantics/ContractDeposit.lean`）

金额输入单位为分；`FifthFen` 返回值单位为五分之一分。后缀用于保留20%上限的精确值，不规定不足一分的结算方式。

| 法定条款项 | 规范主题 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|---|
| 《民法典》第586条第1、2款 | 实交额与20%上限；超额部分不具定金效力 | `effectiveDepositFifthFen`, `excessFifthFen` | `deposit_split_conserved`, `effective_deposit_bounds`, `effective_deposit_below_cap`, `effective_deposit_saturated`, `effective_deposit_monotone`, `effective_deposit_zero_delivery` |
| 《民法典》第586条第2款 | 实交额高于约定、上限前后各一分及不足一分的精确边界 | `effectiveDepositFifthFen`, `excessFifthFen` | `actual_delivery_changes_agreed_amount`, `deposit_cap_one_cent_boundaries`, `deposit_fractional_cent_preserved` |
| 《民法典》第587条 | 收受方违约时有效定金的双倍返还：本金加同额罚则 | `receiverDefaultReturnFifthFen` | `receiver_return_principal_split`, `excess_not_doubled` |
| 《民法典》第588条第2款 | 定金不足以弥补损失时仅补差额；净救济不含本金 | `depositNetReliefFifthFen` | `deposit_net_relief_eq_max`, `deposit_net_relief_when_loss_covered`, `deposit_net_relief_when_loss_exceeds` |
| 《民法典》第588条第1款（违约金可支持数额依第585条外部确定） | 违约金与定金救济择一，比较时分离本金 | `RemedyChoice`, `chosenNetReliefFifthFen` | `remedy_choice_no_stacking`, `liquidated_damages_choice`, `relief_comparison_excludes_principal` |

**适用边界**：[《民法典》正式文本](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)第 588 条第 1 款的选择以双方同时约定违约金与定金、一方违约后对方作出选择为前提；第 2 款的差额赔偿须由对方请求，损失金额由外部审查确定。以上17条定理是算术与选择结构证明，前提为有效主合同、普通违约定金性质及整体适用罚则已依法确认。未建模特殊定金、一般部分履行、双方均有根本违约、不可抗力、损失认定、违约金调整及超额款的返还依据。[最高人民法院合同编通则解释第67—68条](https://www.court.gov.cn/zixun/xiangqing/419382.html)仅作为法律适用边界参照。本专题不注册新的 `SEMANTIC_FAULTS`。

## 十二、《民法典》第560—561条清偿抵充映射（第二阶段 v0.2 增量）

本专题复用 [`corpus/civil_code_contracts.md`](../corpus/civil_code_contracts.md)，不增加语料或缺陷记录。普通自愿还款的法律适用、约定与指定的效力，以及合法债务余额由外部确定。第560条的两债模型与第561条的单债模型独立，不宣称存在已经验证的全场景组合算法。

### 1. 单笔债务的费用、利息、本金（`CnLaw/Semantics/ContractPayment.lean`）

`DebtAmounts` 各字段及 `allocate`、`remaining`、`unappliedFen` 的输入输出均以整数分计。法定入口 `statutoryAllocation` 要求给付为正且不足额，且已确认普通还款、各项均为依法应付余额、当事人没有另行约定。这两个全称定理刻画接受与拒绝条件：`statutoryAllocation_iff`、`statutoryAllocation_none_iff`。未抵充付款的返还或其他用途另行判断。

| 法定条款项 | 规范主题与边界 | Lean 4 建模符号 | 证明定理 |
|---|---|---|---|
| 第561条第（一）至（三）项 | 抵充总额、各项上界及付款/债务守恒 | `DebtAmounts.totalFen`, `allocate`, `remaining`, `unappliedFen` | `allocation_total`, `allocation_bounds`, `component_conservation`, `payment_conservation`, `remaining_total` |
| 第561条第（一）至（三）项 | 前项未足额时后项不得先抵充；本金开始减少的条件 | `allocate` | `fees_before_interest_and_principal`, `interest_before_principal`, `principal_payment_iff` |
| 第561条的固定余额算术性质 | 付款增加不降低抵充额、不增加剩余债务 | `allocate`, `remaining` | `allocation_monotone`, `remaining_antitone` |
| 第561条的静态多次付款性质 | 两次之间没有新增本息、费用或余额调整时，分次和合并结果一致 | `allocate`, `remaining`, `unappliedFen` | `remaining_after_split_payment`, `allocation_after_split_payment`, `unapplied_after_split_payment` |
| 第561条的计算边界 | 零付款、全额付款、1000元还款本金减700元、各顺位前后一分及多付一分 | `allocate`, `remaining`, `unappliedFen` | `zero_payment`, `full_payment`, `payment_example`, `priority_one_cent_boundaries`, `payoff_one_cent_boundary` |


### 2. 两笔同种债务的选择与精确比例（`CnLaw/Semantics/ContractDebtAllocation.lean`）

`PriorityKey` 是已确认的相对顺位：较小的 `securityOrder` 表示更缺乏担保，较小的 `burdenOrder` 表示负担更重，较小的 `dueOrder` 表示到期更早，不能用任意编号替代同顺位。法定分支仅覆盖两债均到期；合法指定还须不超过被指定债务余额。两笔余额均须为正，任一笔余额为零则交回判断。面向正数且不足额给付的法定入口为 `allocationFor`，由 `allocationFor_supported_iff` 刻画全部接受条件；不符合前提时返回 `none`（待判断），包括指定超额时的整次请求。底层 `allocate` 只核验已经选定顺序后的算术。

金额输出为 `firstNum / denominator`、`secondNum / denominator` 分，另以 `unappliedFen` 记录底层记账运算中多于两债总额的付款。足额及超额给付不触发第560条的法定顺位。分母已证明恒正，零债务余额退化为分母1；不做浮点计算或分以下舍入。

| 法定条款项 | 规范主题与边界 | Lean 4 建模符号 | 证明定理 |
|---|---|---|---|
| 第560条第1款 | 其他约定、未确认适用事实或顺位交回判断；合法指定优先；指定超额不自动跨债 | `Instruction`, `route`, `allocationFor` | `agreement_requires_review`, `unconfirmed_case_requires_review`, `unconfirmed_statutory_order_requires_review`, `designation_overrides_statutory_order`, `designation_excess_requires_review` |
| 第560条第2款 | 已到期两债依担保、负担、到期先后比较；相等时比例分配 | `PriorityKey`, `statutoryOrder`, `route` | `less_security_first`, `heavier_burden_first`, `earlier_due_first`, `equal_priority_is_proportional`, `confirmed_statutory_route` |
| 第560条的金额性质 | 正分母、零余额、两债冲减和付款总额守恒、不超过各债余额 | `ExactAllocation`, `allocate` | `allocation_denominator_positive`, `zero_balances_leave_payment_unapplied`, `allocation_conserved`, `payment_accounted_for`, `allocation_no_overpayment` |
| 第560条第2款的固定顺位性质 | 优先债未清完后债不得获偿；增加付款不降低各笔精确冲减额 | `allocate` | `first_priority_not_bypassed`, `second_priority_not_bypassed`, `allocation_monotone_payment` |
| 第560条第2款的同顺位比例 | 保持债务比例；交换债务位置仅交换输出 | `allocate` | `proportional_swap`, `proportional_ratio` |
| 第560条的边界算例 | 6000/4000元付3000元；1分按1:2；比较层级、合法指定与待判断 | `statutoryOrder`, `allocate`, `allocationFor` | `proportional_ordinary_example`, `fractional_fen_preserved`, `priority_dimension_examples`, `designation_and_review_examples` |

以上两模块共45条新增公开定理，均登记于 `CnLaw/AxiomAudit.lean`。分次付款性质只涉及第561条的静态单债余额，未延伸为第560条在顺位变化时的结果不变性。[合同编通则解释第56条](https://www.court.gov.cn/zixun/xiangqing/419382.html)仅作适用边界来源；未自动建模抵销、未到期债务的完整排序或强制执行规则，也不新增 `SEMANTIC_FAULTS`。

## 十三、《民法典》物权编骨架与第278条表决门槛

### 1. 语料与现行法依据

[`corpus/civil_code_property.md`](../corpus/civil_code_property.md) 通过规定的获取脚本从 LawRefBook/Laws 镜像收录，保留第205—462条正文，共258条、333款、97项。对应 `法律/民法典`、`CnLaw.Generated.CivilCodeProperty`；`civil_code_property_numbering_ok` 与 `civil_code_property_increasing_ok` 核验条号连续及严格递增。物权编81条开放纹理仅作标记。

依据[官方《民法典》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)及已收录的[建筑物区分所有权司法解释第7—9条](../corpus/condominium_ownership_interp.md)，第7条说明第278条第1款第（九）项的其他重大事项。第8、9条分别对应面积、人数输入：面积可按登记簿记载计算，未登记时暂按实测，未实测时暂按合同面积；建设单位未售或已售未交付部分、同一买受人拥有多个专有部分等依法合并计数。事项分类及这些事实由外部确认。

### 2. 数量模型与21条语义定理（`CnLaw/Semantics/OwnersVoting.lean`）

`Measure` 保存总量、有效参与量、同意量；`Ballot` 同时保存面积与人数。面积三项分别是全体、参与、同意业主的专有部分面积之和，采用同一个精确整数单位，不另加共有部分面积。两个维度的数字有效性要求总量正且同意量≤参与量≤总量；这些检查不代替外部确认两个维度来自同一群业主及其有效表决。`numericalResult` 对无效数字输入返回 `none`；`some true` / `some false` 仅表示数量门槛满足 / 不满足。参与比例用 `2 × 总量 ≤ 3 × 参与量`，普通同意用 `参与量 < 2 × 同意量`，较高同意用 `3 × 参与量 ≤ 4 × 同意量`，不以整数除法或浮点舍入改变边界。

| 法定条款项 / 核验目的 | 建模符号 | 证明定理 |
|---|---|---|
| 第278条第1款第（六）至（八）项采用较高同意门槛，其余普通 | `Matter`, `Matter.consentKind` | `enhanced_matters_iff` |
| 第278条第2款两层双指标及数字输入有效性 | `numericalResult`, `MeetsThresholds` | `numerical_result_true_iff`, `numerical_result_false_iff`, `numerical_result_none_iff`, `invalid_input_returns_none`, `invalid_input_examples`, `acceptance_requires_both_quorums` |
| 总量正且参与达标时，参与分母必为正 | `Measure.Valid`, `Measure.HasQuorum` | `quorum_requires_positive_participation` |
| 第2款三分之二、四分之三含等号，过半不含等号 | `HasQuorum`, `OrdinaryConsent`, `EnhancedConsent` | `quorum_includes_two_thirds`, `ordinary_excludes_one_half`, `enhanced_includes_three_quarters`, `consent_boundary_examples`, `participation_boundary_examples` |
| 较高门槛蕴含普通门槛；固定参与者增加同意不会丧失达标 | `MeetsThresholds` | `enhanced_consent_implies_ordinary`, `enhanced_thresholds_imply_ordinary`, `approvals_monotone` |
| 第1款第（五）、（六）项：120名等面积业主、80参与、45同意时，使用与筹集资金数量结论不同 | `uniformBallot`, `numericalResult` | `use_and_raise_funds_differ` |
| 以全体替代参与者作为同意分母的实现错误 | `MeetsThresholds` | `total_denominator_rejects_eligible_votes` |
| 遗漏任一面积或人数条件的实现错误 | `numericalResult` | `owners_only_check_is_insufficient`, `area_only_check_is_insufficient` |
| 同意不变、参与者增加可能降低同意比例；属于制度效果 | `uniformBallot`, `numericalResult` | `increased_participation_can_change_result` |

**法律边界：**业主资格、去重、面积来源、表决范围、代理和票效力、有效参与（不等于通知送达）、事项分类、程序、地方规定与少数业主权利均由外部法律适用和事实认定确认。未确认时，不能调用算术模型推断决议效力。第279条有利害关系业主一致同意、第281条第2款紧急维修程序不在本模型范围内；第280条第2款撤销权仍须独立审查。[最高法2026年12月4日第二批涉物业纠纷典型案例五](https://www.court.gov.cn/zixun/xiangqing/519391.html)说明多数决定仍可能侵害少数业主权益，不是修改比例的新司法解释。本次核对未发现改变上述比例的已公布修订；未主张不存在未来修订。本专题核验现行规则实现，不新增 `SEMANTIC_FAULTS` 或修法草案，既有缺陷表保持不变。

## 十四、《民法典》总则编骨架与诉讼时效/期间映射（第二阶段 v0.2 增量）

### 1. 语料骨架与引用验证

[`corpus/civil_code_general.md`](../corpus/civil_code_general.md) 通过规定脚本从 LawRefBook/Laws 镜像收录第 1—204 条，共 **204 条、299 款、78 项**；对应 `lexifina/china-law` 的 `法律/民法典` 与骨架模块 `CnLaw.Generated.CivilCodeGeneral`。`civil_code_general_numbering_ok` 与 `civil_code_general_increasing_ok` 核验条号连续及严格递增。收录总则编后，全库累计 **682 处**体内互引；其中总则编使 **83 处**原外部引用转为库内可验证，自身另有 **5 处**体内引用。全部 204 个条号与 299 款均进入内核骨架。

| 官方文本文件 | `lexifina/china-law` 对应路径 | Lean 4 骨架模块 | 条文数 | 款数 | 编号连续性定理 |
|---|---|---|---:|---:|---|
| [`corpus/civil_code_general.md`](../corpus/civil_code_general.md) | `法律/民法典`（第 1—204 条） | `CnLaw.Generated.CivilCodeGeneral` | 204 | 299 | `civil_code_general_numbering_ok` |

### 2. 诉讼时效与期间边界映射（`CnLaw/Semantics/CivilGeneral.lean`，21 条公开定理）

本模块以“整月”为绝对时间轴（`Month := Nat`，函数与定理使用与其等价的 `Nat`）。具体公历对应日、闰年、法定节假日顺延及按日/按小时计算，均由外部事实层依第 200—204 条确定；本模块只核验序关系、窗口与上限，不替代日历事实，也不认定权利发生、当事人是否知道或应当知道、障碍是否实际存在以及个案抗辩是否成立。

| 法定条款项 | 规范主题与边界 | Lean 4 建模符号 | 证明定理 |
|---|---|---|---|
| 《民法典》第188条 | 一般时效 36 个月；自权利受损起最长保护 240 个月 | `nominalEnd`, `absoluteEnd` | `nominal_end_eq`, `absolute_end_eq` |
| 《民法典》第194条 | 障碍区间与最后六个月窗口 `[end-6, end)` 有交集（含持续进入窗口的障碍）时中止；无交集无效果，受保护终点取较早者 | `lastSixStart`, `inSuspensionWindow`, `suspendedEnd`, `protectedEnd` | `last_six_start_nominal`, `window_lower_boundary`, `window_before`, `persisting_obstacle_suspends`, `suspension_end_ge`, `suspension_extends`, `suspension_no_effect_outside_window`, `protected_end_le_absolute` |
| 《民法典》第195条 | 中断后重新起算 36 个月 | `interruptionEnd` | `interruption_restart_not_earlier`, `interruption_restart_strict` |
| 《民法典》第196条 | 四类请求权不适用诉讼时效，其余适用；`returnProperty` 仅指第（二）项不动产物权及登记动产物权返还请求权 | `ClaimKind`, `subjectToLimitation` | `non_limitation_claims`, `other_claims_subject` |
| 《民法典》第197条 | 当事人约定时效期间/计算方法/中止中断事由无效；预先放弃时效利益无效 | `limitationAgreementEnforceable`, `preWaiverEffective` | `party_agreement_void`, `pre_waiver_void` |
| 《民法典》第199条 | 除法律另有规定外，除斥期间自知道或应当知道权利产生之日起算；不适用中止、中断、延长 | `exclusiveEnd`, `exclusiveWithSuspension`, `exclusiveWithInterruption`, `exclusiveWithExtension` | `exclusive_period_no_suspension`, `exclusive_period_no_interruption`, `exclusive_period_no_extension` |
| 《民法典》第192条、第193条 | 届满后仅于未同意履行且义务未全部履行时可抗辩；部分履行不当然消灭未履行部分抗辩，可能构成同意履行，是否构成及范围依承诺内容认定；不处理返还；法院不得主动适用 | `mayInvokeExpiryDefense`, `courtMayRaiseSuaSponte` | `expired_defense_only_without_performance`, `court_cannot_raise_sua_sponte` |

**适用边界**：法院依第188条第2款对特殊情况的延长、第189—191条的起算特别规则、第198条的仲裁时效以及第199条以外的其他存续期间，均须由外部法律适用判断。第196条仅核验四类请求权标签，具体归类不由本模型自动认定；其中 `returnProperty` 仅指第（二）项不动产物权及登记动产物权返还请求权，其他返还请求是否属于该项由外部法律判断。部分履行是否构成对剩余债务的同意履行，应依其承诺内容认定，不能仅因未全部履行而推定；本模型以外部给定的 `agreedToPerform` 为前提。第199条以“除法律另有规定外”为前提，特别规定优先。第197条只表达约定与预先放弃不可执行，不评价既有约定的合同效力或已履行后果。本专题为现行规则的正面实现核验，不新增 `SEMANTIC_FAULTS` 或修法草案。当前 `openTexture` 计数为关键词扫描下限；第194条第（五）项、第196条第（四）项、第199条“等权利”等持续型或概括条款仍由人工复核。
