# Mapping Table Between Statutory Provisions and Lean 4 Formal Declarations (Legal Mapping)

This index provides bidirectional lookup between currently effective PRC statutory texts (`corpus/*.md`) and the Lean 4 modules, structured representations, executable functions, and proved theorems in this repository, enabling legal reviewers to verify exactly which statutory provision corresponds to which piece of code and theorem.

---

## I. Corpus-Wide Structural Skeleton Layer (Automated Extraction & Kernel Verification)

| Official Text File | `lexifina/china-law` Source Path | Lean 4 Skeleton Module | Articles | Paragraphs | Numbering Continuity Theorem |
|---|---|---|---:|---:|---|
| [`corpus/labor_contract_law.md`](../../corpus/labor_contract_law.md) | `法律/劳动合同法` | `CnLaw.Generated.LaborContractLaw` | 98 | 152 | `labor_contract_law_numbering_ok` |
| [`corpus/labor_contract_law_impl.md`](../../corpus/labor_contract_law_impl.md) | `行政法规/中华人民共和国劳动合同法实施条例` | `CnLaw.Generated.LaborContractLawImpl` | 38 | 40 | `labor_contract_law_impl_numbering_ok` |
| [`corpus/income_tax_law.md`](../../corpus/income_tax_law.md) | `法律/个人所得税法` | `CnLaw.Generated.IncomeTaxLaw` | 22 | 43 | `income_tax_law_numbering_ok` |
| [`corpus/income_tax_impl.md`](../../corpus/income_tax_impl.md) | `行政法规/中华人民共和国个人所得税法实施条例` | `CnLaw.Generated.IncomeTaxImpl` | 36 | 52 | `income_tax_impl_numbering_ok` |
| [`corpus/civil_code_succession.md`](../../corpus/civil_code_succession.md) | `法律/民法典` (Arts. 1119–1163) | `CnLaw.Generated.CivilCodeSuccession` | 45 | 71 | `civil_code_succession_numbering_ok` |
| [`corpus/civil_code_succession_interp1.md`](../../corpus/civil_code_succession_interp1.md) | `司法解释/最高人民法院关于适用《中华人民共和国民法典》继承编的解释（一）` | `CnLaw.Generated.CivilCodeSuccessionInterp1` | 45 | 52 | `civil_code_succession_interp1_numbering_ok` |

Cross-text structural proofs reside in [`CnLaw/Generated/SkeletonProofs.lean`](../../CnLaw/Generated/SkeletonProofs.lean):
- `all_resolved_refs_sound` (proves that all 90 unique, deduplicated in-corpus cross-reference targets exist and are currently effective)
- `labor_hierarchy_ok`, `tax_hierarchy_ok`, `succession_hierarchy_ok` (proves consistency of upper- and lower-tier legal hierarchy)

---

## II. Semantic Mapping for the *Labor Contract Law* and Its *Implementing Regulation* (`CnLaw/Semantics/LaborContract.lean`)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Proved Theorems |
|---|---|---|---|
| *Labor Contract Law* Arts. 12, 19(1), 19(3), 70 | Contract categories and maximum probationary periods (1/2/6 months; 0 months for part-time and task-based contracts) | `ContractKind`, `maxProbationMonths` | `probation_cliff_at_36_months` |
| *Labor Contract Law* Art. 20 + *Implementing Regulation* Art. 15 | Probationary wage floor (80% threshold and local minimum wage) | `minProbationWageFen` | — |
| *Labor Contract Law* Art. 14(2)(3) + Art. 44(1) | Beijing vs. Shanghai interpretive split on open-ended contract renewal after two consecutive fixed-term contracts | `Art14SecondTermInterpretation`, `mustSignOpenEnded` | `art14_interpretation_divergence` |
| *Labor Contract Law* Art. 47(1), Art. 47(2) | Severance pay calculation (half-month conversion, 3× local average wage cap & 12-year dual cap) | `Tenure`, `countedHalfMonths`, `severanceFen` | `severance_monotone_when_tenure_le_12y`, `severance_non_monotone_cliff`, `severance_cliff_concrete_20y` |
| *Labor Contract Law* Art. 47(2) (Proposed Amendment Patches) | Option A (decoupling the 12-year cap) and Option B (uniform 36× local average wage total ceiling) | `severancePatchedFen`, `severancePatchedTotalCapFen` | `severance_patched_monotone_wage`, `severance_patched_monotone_tenure`, `severance_total_cap_monotone_wage`, `severance_total_cap_monotone_tenure` |
| *Labor Contract Law* Art. 87 + *Implementing Regulation* Art. 25 | Damages for unlawful termination or expiration (2N) | `unlawfulTerminationDamagesFen` | `unlawful_damages_eq_two_times_severance` |
| *Labor Contract Law* Arts. 40, 47(3) + *Implementing Regulation* Art. 20 | Pay in lieu of notice (preceding month's wage) vs. economic compensation (12-month average wage) divergence and unification patch | `noticePayFen`, `avg12MonthWageFen`, `noticePayPatchedFen` | `notice_pay_base_divergence`, `notice_pay_patched_eq_severance_base` |
| *Labor Contract Law* Art. 82(1) + *Implementing Regulation* Arts. 6, 7 | Maximum duration for double-wage differential penalty without a written contract (11 months) | `doubleWagePenaltyMonths` | `double_wage_max_11_months` |

---

## III. Semantic Mapping for the *Individual Income Tax Law* and Annual Bonus Policy (`CnLaw/Semantics/IncomeTax.lean`)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Proved Theorems |
|---|---|---|---|
| *Individual Income Tax Law* Art. 2(1)(1)–(4), Art. 6(2) | Comprehensive income (wages 100%, labor services 80%, royalties 80%, author's remuneration 56%) | `ComprehensiveGross`, `comprehensiveIncomeAmountFen` | — |
| *Interim Measures* (as raised by Guo Fa [2023] No. 13) Art. 20 | Seven special additional deductions and mutual exclusivity between housing loan interest and housing rent | `SpecialAdditionalDeductions`, `specialAdditionalTotalFen` | — |
| *Individual Income Tax Law* Art. 3(1), Art. 6(1)(1) & Tax Rate Table I | 7-bracket progressive quick-deduction formula vs. bracket-by-bracket summation | `comprehensiveTaxQuickFen`, `comprehensiveTaxBracketSumFen`, `comprehensiveNetFen` | `comprehensive_quick_eq_bracket_sum`, `comprehensive_net_monotone`, `comprehensive_net_strictly_monotone_yuan` |
| Circular Cai Shui [2018] No. 164 & MOF/STA Announcement [2023] No. 30 | Separate annual bonus taxation formula and its 6 bracket-jump cliffs | `bonusSeparateTaxFen`, `bonusSeparateNetFen` | `bonus_cliff_36k` .. `bonus_cliff_960k`, `bonus_all_six_cliffs` |
| Annual Bonus Policy Alignment Amendment Proposal | Correcting the monthly quick deduction to `12 × monthly quick deduction` | `bonusPatchedTaxFen`, `bonusPatchedNetFen` | `bonus_patched_monotone`, `bonus_patched_strictly_monotone_yuan` |
| *Individual Income Tax Law* Art. 6(1)(1) vs. MOF/STA Announcement [2023] No. 30 Art. 2 | Low-wage "negative tax-base trap" and automatic optimal election | `totalTaxSeparateFen`, `totalTaxCombinedFen`, `optimalBonusChoice` | `optimalBonusChoice_spec`, `combined_zero_when_total_le_deduction`, `separate_tax_negative_base_trap` |

---

## IV. Semantic Mapping for Book VI (Succession) of the *Civil Code* and *Interpretation (I)* (`CnLaw/Semantics/Succession.lean`)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Proved Theorems |
|---|---|---|---|
| *Civil Code* Art. 1123 | Legacy-support agreement > will/legacy > statutory succession | `SuccessionMode`, `resolveSuccessionMode` | `mode_priority_agreement` |
| *Civil Code* Art. 1125(1)–(2) | Absolute disqualification from succession (Items 1–2) and restoration upon forgiveness (Items 3–5) | `DisqualifyReason`, `retainsRight` | `absolute_cannot_be_forgiven`, `relative_forgiven_restores` |
| *Civil Code* Arts. 1127, 1128, 1129, 1130(1), 1155, 1160 | Full statutory succession equal-division baseline (unbounded lineal subrogation, 1-generation collateral subrogation, widowed daughter-in-law/son-in-law, fetus reserved share, escheat to state/collective; excluding discretionary unequal adjustments) | `LinealDescendant`, `SiblingBranch`, `FamilyCase`, `statutoryDistribute` | `statutory_shares_conserved`, `second_order_zero_when_first_order_present`, `subrogation_branch_sum_eq_share`, `subrogation_per_stirpes_conserved` |
| *Civil Code* Art. 1121(2) (and Patch Draft) | Simultaneous-death presumption defect ("neither has other heirs" deadlock + non-transitivity) | `diesBeforeLiteral`, `mutuallyEligible`, `resolveDeathOrderPatched` | `art1121_both_no_other_heirs_contradiction`, `art1121_kinship_not_transitive`, `art1121_patched_asymmetric` |
| *Civil Code* Arts. 1134–1137, Art. 1142(3) (and Patch) | Will date granularity limited to "year, month, and day," leaving multiple conflicting same-day wills without a unique maximum | `FormalWill`, `dateLater`, `resolveConflictingWillsPatched` | `art1142_same_day_wills_no_unique_latest`, `art1142_patched_strict_later_wins`, `art1142_patched_same_day_conflict_symmetric` |
| *Civil Code* Art. 1124(1) vs. Art. 1124(2) | Opposite silence deadlines and presumptions: no written renunciation before estate settlement deemed acceptance vs. no declaration within 60 days of knowledge deemed renunciation | `silenceOutcomeAfterDeadline` | `art1124_silence_asymmetry` |
| *Civil Code* Art. 1128(1) vs. Art. 1128(2) | Unbounded lineal subrogation depth vs. collateral subrogation truncated at generation 1 | `canSubrogateAtDepth` | `art1128_subrogation_depth_asymmetry` |

---

<!-- phase:v0.2 -->

## V. *Enterprise Bankruptcy Law* Skeleton & Semantic Mapping (`CnLaw/Semantics/Bankruptcy.lean`, Stage II v0.2 Increment)

### 1. Corpus Skeleton & Cross-Reference Verification

| Official Text File | `lexifina/china-law` Source Path | Lean 4 Skeleton Module | Articles | Paragraphs | Numbering Continuity Theorem |
|---|---|---|---:|---:|---|
| [`corpus/enterprise_bankruptcy_law.md`](../../corpus/enterprise_bankruptcy_law.md) | `法律/企业破产法` | `CnLaw.Generated.EnterpriseBankruptcyLaw` | 136 | 231 | `enterprise_bankruptcy_law_numbering_ok` |

- `all_resolved_refs_sound` (adds 49 verified in-corpus cross-references from the *Enterprise Bankruptcy Law* to the 90 from Phase 1, bringing the repository cumulative total to 139 unique, deduplicated targets proved live and valid).

### 2. Semantic Modeling & Proof Mapping

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Theorems |
|---|---|---|---|
| *Enterprise Bankruptcy Law* Arts. 109, 110 | Priority recovery from collateral and conversion of the deficiency into an ordinary claim | `securedRecoveryFen`, `securedDeficiencyFen`, `collateralSurplusFen` | `secured_claim_split_conserved`, `collateral_value_split_conserved` |
| *Enterprise Bankruptcy Law* Art. 43(1)–(2), Art. 113(1) | Distribution priority: bankruptcy expenses → common-benefit debts → employee claims → social insurance and taxes → ordinary bankruptcy claims | `waterfall`, `ClaimClasses`, `Distribution`, `liquidate` | `waterfall_conserved`, `waterfall_strict_priority`, `liquidate_conserved`, `liquidate_no_overpayment`, `liquidate_ordinary_paid_implies_senior_full`, `liquidate_tax_paid_implies_employee_full`, `liquidate_monotone_assets` |
| *Enterprise Bankruptcy Law* Art. 43(3), Art. 113(2) | Pro rata distribution within one rank (rounded down to the fen) | `proRataFen`, `proRataAll` | `proRata_le_claim`, `proRata_monotone_claim`, `proRata_sum_le_div`, `proRata_total_le_pool`, `div_add_div_le_add_div` |
| *Enterprise Bankruptcy Law* Arts. 41, 42, Art. 43(1) vs. Art. 43(2) (and Patch) | Due-date order dependence between "paid as they fall due" and "bankruptcy expenses first" | `ExpenseEvent`, `payAsYouGo`, `expensesByPriority` | `art43_pay_as_you_go_path_dependence`, `art43_patched_order_independent`, `art43_patched_fees_first` |
| *Enterprise Bankruptcy Law* Art. 59(3), Art. 61(1), Art. 64(1) (and Patch) | Dual threshold for ordinary resolutions and the split over the amount numerator | `Voter`, `Art64AmountReading`, `art64Passes`, `art64PatchedPasses` | `art64_secured_voter_amount_divergence`, `art64_unsecured_only_ratio_le_one`, `art64_patched_ratio_le_one`, `art64_patched_agrees_when_no_secured`, `amountWhere_mono`, `amountWhere_congr` |
| *Enterprise Bankruptcy Law* Art. 84(2) | Group voting on a draft reorganization plan (more than half of attendees + two thirds of the group's total claims) and the implicit attendance threshold | `art84GroupPasses` | `art84_fails_when_attendance_below_two_thirds`, `art84_unanimous_attendees_still_fail` |
| *Enterprise Bankruptcy Law* Art. 87(2)(3) | Ordinary creditors' liquidation recovery floor or adoption by their voting group | `art84GroupPasses`, `liquidate`, `art87OrdinaryCondition` | `art87_none_iff`, `art87_dissenting_group_iff`, `art87_one_fen_boundary`, `art87_zero_liquidation_floor`, `art87_assenting_group` |
| *Enterprise Bankruptcy Law* Art. 113(3) (and Patch) | Literal replacement of executive wages by the average wage, and the cap patch | `execWageLiteralFen`, `execWagePriorityFen`, `execWageOrdinaryFen` | `art113_exec_wage_literal_exceeds_actual_debt`, `art113_exec_wage_concrete_supervisor`, `exec_wage_patched_le_actual`, `exec_wage_patched_split_conserved`, `exec_wage_patched_eq_literal_when_high`, `exec_wage_patched_monotone` |
| *Enterprise Bankruptcy Law* Arts. 31, 32 (and Policy Alternative) | Avoidance look-back periods anchored on the acceptance date | `withinAvoidanceWindow`, `withinAvoidanceWindowPatched` | `avoidance_window_antitone_in_acceptance`, `avoidance_lost_by_acceptance_delay`, `art31_window_concrete_acceptance_delay`, `avoidance_patched_independent_of_acceptance`, `avoidance_patched_covers_review_period` |

Not modeled: the transitional rule in Article 132, Article 82(2) small-claims subgroups and tiered, deferred, or non-cash repayment valuation, the remaining conditions for court-imposed approval under Article 87, the rescission deadlines for executory contracts under Article 18, and every matter requiring case-by-case discretion by the people's court.

---

## VI. Supplement for Judicial Interpretations on Labor & Public-Institution Disputes (`CnLaw/Semantics/LaborDispute.lean`, Stage II v0.2 Increment)

Following the Phase-1 pilot, 6 judicial interpretations and replies on labor and public-institution personnel disputes were added (96 numbered articles plus 1 unnumbered reply preserving its original section numbering). This increment tracks the partial repeal of Article 32(1) of *Labor Dispute Interpretation (I)* effective `2025-09-01` via historical reference location, together with bounded rule models (18 public theorems) for Articles 18–20 of *Labor Dispute Interpretation (II)*, *Fa Shi [2026] No. 14* on full-time academic education service periods, and Article 3 of the *Work Injury Administrative Cases Provisions*. See [Labor and Public-Institution Disputes: Additional Judicial Interpretations](labor-judicial-interpretations.md) for official sources, version boundaries, and modeled-rule summaries.

---

## VII. Supplement for *Civil Code* & Related Civil Judicial Interpretations (`CnLaw/Semantics/CivilProcedureAndCompensation.lean`, Stage II v0.2 Increment)

Building on the existing Book VI (Succession) *Interpretation (I)*, this increment adds 26 officially promulgated *Civil Code* and related civil judicial interpretations and provisions (pinned by SHA-256 to the official promulgated or republished amended editions, integrated into `all_resolved_refs_sound`, and paired with 31 public theorems in `CnLaw/Semantics/CivilProcedureAndCompensation.lean`), covering Civil Code temporal effect and transitional rules (Construction II, Traffic II, Personal Injury), construction-price vs. mortgage and 10-day movable purchase-money super-priority gates, Traffic II actual-receipt caps and excess recourse, and personal-injury compensation-year age boundaries. See [Civil Code and Related Judicial Interpretations](civil-judicial-interpretations.md) for the complete 26-instrument register, version boundaries, and modeled-rule scope.

The SPC Security Interpretation (Fa Shi [2020] No. 28, effective 2021-01-01) is modeled here for Article 57(1) and (3) on one movable subject to a prior floating mortgage.

| Provision | Executable rule | Universal theorems |
|---|---|---|
| Para. 1, items 1–3 | `listedPriceClaimant` distinguishes the seller with a mortgage or retained title, the purchase-price financier with a mortgage, and the finance lessor. `art57FloatingPriority` checks the acquisition type, purpose of the security agreement, asset identity, prior floating mortgage and registration deadline. | `art57_listed_forms`, `art57_floating_priority_iff`, `art57_registration_boundary` |
| Para. 3 | `art57ClaimOrder` compares registration order for two claims that qualify in the above case. If either fails to qualify, either order key is unknown, or the keys are equal, the model gives no strict order. | `art57_qualified_key_iff`, `art57_claim_order_iff`, `art57_no_strict_order_iff` |

The caller verifies the transaction and registry evidence and determines the legal period day and applicable cutoff for registration after delivery. The period day and registration order are separate inputs, so two registrations on the same day can be ordered. This check covers paragraph 1 claims and their ordering under paragraph 3.

---

## VIII. Supplement for *Labor Contract Law* Probationary Wage Floor (`CnLaw/Semantics/LaborContract.lean`, Stage II v0.2 Increment)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Theorems |
|---|---|---|---|
| *Labor Contract Law* Art. 20 + *Implementing Regulation* Art. 15 | Probationary wage floor (Art. 20 narrow/wide-scope readings vs. Impl. Reg. Art. 15, `"or"` `min`/`max` split, `Option Nat` no-same-position fallback, and exact ceiling-to-fen conjunctive patch) | `ceilEightyPercentFen`, `ProbationWageRegime`, `probationWageFloorFen`, `probationWagePatchedFen` | `probation_wage_no_same_post`, `probation_wage_legacy_agrees_when_div5`, `probation_wage_impl_le_statute`, `probation_wage_hierarchy_downgrade`, `probation_wage_hierarchy_downgrade_max`, `probation_wage_min_le_max`, `probation_wage_or_ambiguity_impl`, `probation_wage_or_ambiguity_statute`, `probation_wage_or_ambiguity_concrete`, `probation_wage_patched_exact_bounds_and_minimal`, `probation_wage_patched_monotone` |

Not modeled: collective-agreement wage scales, factual determination of position comparability, choice between place-of-performance and employer-registration minimum wage standards (*Implementing Regulation* Art. 14), and post-probation wage adjustment when 80% of the same-position minimum exceeds the stipulated regular wage under Option A.

---

## IX. *Company Law of the PRC* (2023 Revision) Skeleton & Semantic Mapping (`CnLaw/Semantics/CompanyLaw.lean`, Stage II v0.2 Increment)

### 1. Corpus Skeleton & Cross-Reference Verification

| Official Corpus File | `lexifina/china-law` Path | Lean 4 Skeleton Module | Articles | Paragraphs | Numbering Theorem |
|---|---|---|---:|---:|---|
| [`corpus/company_law.md`](../../corpus/company_law.md) | `法律/公司法` | `CnLaw.Generated.CompanyLaw` | 266 | 490 | `company_law_numbering_ok` |

- `all_resolved_refs_sound` (adds **84** intra-statute cross-references in the *Company Law* plus **1** cross-statute reference from *Ecological Tort Interpretation* Art. 14 to *Company Law* Art. 21 to the prior 274, bringing the repository cumulative total to **359** unique deduplicated targets proved live and valid, alongside 1 historical repealed location and 329 external cross-Book *Civil Code* references).

### 2. Semantic Modeling & Proof Mapping (49 Semantic + 2 Skeleton Public Theorems)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Theorems |
|---|---|---|---|
| *Company Law* Art. 214(3) | Statutory-reserve conversion 25% retention floor and arbitrary finite-round anti-splitting | `reserveConversionValid`, `reserveConversionRoundsValid` | `art214_conversion_equity_conserved`, `art214_max_conversion_bound`, `art214_splitting_cannot_exceed_single_round`, `art214_arbitrary_rounds_cannot_exceed_single_round`, `art214_arbitrary_rounds_equity_conserved` |
| *Company Law* Arts. 142(3), 213 | No-par share minimum 1/2 registered-capital credit and capital-reserve conservation | `noParSplitValid`, `noParCapitalReserve` | `art142_no_par_conserved` |
| *Company Law* Arts. 236(2), 237 | Non-bankruptcy liquidation priority conservation, full prior satisfaction & Art. 237 insolvency branch | `LiquidationClaims`, `LiquidationDist`, `art237MustApplyBankruptcy`, `liquidateCompany` | `art236_liquidation_conserved`, `art236_shareholders_paid_implies_all_creditors_full`, `art236_solvent_liquidation_full_payment`, `art237_insolvent_leaves_zero_for_shareholders` |
| *Company Law* Art. 265(2) (vs. 2018 Art. 216(2) and Patch) | Exact 50% blind spot in strict literal model and monotonic patch | `isControllingLiteral`, `isControlling2018`, `isControllingPatched` | `art265_exact_half_excluded`, `art265_non_monotone_at_half`, `art265_2018_had_no_half_gap`, `art265_patched_monotone`, `art265_patched_exact_half_semantics`, `art265_patched_agrees_away_from_half` |
| *Company Law* Art. 252 (and Policy Option Patch) | Potential statutory penalty-range inversion via exact cross-multiplication and fen ceil/floor bounds | `art252OrdinaryFineValid`, `art252SeriousFineValid`, `art252SeriousMinCeilFen`, `art252SeriousMaxFloorFen`, `art252SeriousFinePatchedValid` | `art252_discrete_bounds_iff`, `art252_disjoint_penalty_inversion`, `art252_ceiling_inversion`, `art252_concrete_inversion`, `art252_patched_no_inversion`, `art252_patched_nonempty`, `art252_patched_iff_original_above_4m` |
| *Company Law* Arts. 115(1), 159(2) (Scheduling Observation, Not Listed as a Defect) | 15-day minimum EGM notice vs. 20-day share-register freeze overlap & `>= 20`-day compatibility | `MeetingKind`, `minNoticeDays`, `noticeValid`, `inRegisterFreezeLiteral`, `inRegisterFreezePatched` | `art159_egm_15day_overlaps_freeze_window`, `art159_egm_20day_notice_avoids_overlap`, `art159_concrete_scheduling_contrast`, `art159_patched_no_overlap_before_notice` |
| *Company Law* Arts. 52(2), 66(3) (with Largest-Remainder Allocation) | Conditional forfeited-equity supermajority deadlock and backfill conservation with Hamilton fen allocation | `llcSpecialResolutionLiteral`, `llcSpecialResolutionPatched`, `backfillNumerator`, `backfillFloorFen`, `maxRem`, `countPosRem`, `bumpFirstEq`, `applyBumps`, `backfillExactFen` | `art52_art66_reduction_deadlock_if_unadjusted`, `art52_art66_concrete_deadlock`, `art52_art66_patched_unanimous_passes`, `art52_backfill_empty_others_impossible`, `art52_raw_ratio_shortfall`, `art52_renormalized_rational_conserved`, `art52_floor_sum_le_forfeited`, `art52_exact_fen_conserved`, `art52_exact_fen_pointwise_bracket`, `art52_exact_fen_zero_weight_pays_zero`, `art52_backfill_concrete` |
| *Company Law* Art. 15(3) (with *Security System Interp.* Art. 10 and Patch) | Specific full-recusal guarantee scenarios (`.guaranteedControllerControlsAll`) & one-person JSC gap | `art15GuaranteePasses`, `GuaranteeCompanyProfile`, `securityInterpArt10BarsProceduralDefense`, `art15GuaranteePatched` | `art15_empty_eligible_impossible`, `art15_security_interp_gap_for_one_person_jsc`, `art15_patched_unblocks_empty_set`, `art15_patched_agrees_when_eligible_pos` |
| *Company Law* Art. 152(1) | Authorized capital 50% in 3 years: ordinary share-count ratio (static vs. hypothetical rolling & universal rejection boundary) | `authCapStaticValid`, `applyDynamicTranches` | `art152_dynamic_two_tranches_dilutes_below_half`, `art152_dynamic_tranches_some_eq`, `art152_dynamic_tranches_append`, `art152_dynamic_tranches_none_iff`, `art152_static_preserves_two_thirds_share_ratio` |
| *Company Law* Arts. 116(2)–(3), 103, 104 | Zero statutory attendance quorum under stated preconditions vs. >50% founding-meeting quorum | `jscResolutionPasses`, `foundingMeetingPasses` | `art116_zero_quorum_single_share_passes`, `art103_founding_meeting_exceeds_quarter` |

Not modeled: transitional 5-year paid-in capital adjustment rules for pre-2024 companies under Article 266(2) (delegated to State Council regulations), detailed multi-class share combinations under Articles 144–146, listed-company CSRC rules, and the 103 open-textured articles reserved for registry and judicial discretion.

---

## X. *Criminal Law of the PRC* (Part I: General Provisions) Skeleton & Article 69 Mapping (`CnLaw/Semantics/CriminalLaw.lean`, Stage II v0.2 Increment)

### 1. Corpus Skeleton & Inserted Article Numbering

| Official Corpus File | `lexifina/china-law` Path | Lean 4 Skeleton Module | Article Numbers | Paragraphs | Numbering Theorem |
|---|---|---|---:|---:|---|
| [`corpus/criminal_law_general.md`](../../corpus/criminal_law_general.md) ([Official edition](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)) | `法律/刑法` | `CnLaw.Generated.CriminalLawGeneral` | 103 | 169 | `criminal_law_general_numbering_ok` |

- Part I (2023 amended text) contains 103 official article numbers (Articles 1 through 101 plus inserted Articles 17-1 and 37-1), stored on `Sec` (`articleNo` + `articleSuffix`, with `Sec.id` such as `criminal_law_general#art17_1`) and projected via `Sec.articleId` into `ArticleId` (`base` + `suffix`). `CnLaw.Generated.criminal_law_general_numbering_ok` and `criminal_law_general_increasing_ok` verify ordering, and the generator independently checks all 103 expected article numbers via `check_criminal_general_inventory`.
- `all_resolved_refs_sound` (adds **16** verified live in-corpus cross-references from the *Criminal Law* General Provisions to the prior 359, bringing the cumulative total at that stage to **375** unique deduplicated targets proved live and valid, alongside 1 historical repealed location and 330 external references: 329 cross-Book *Civil Code* references plus 1 from Article 37-1(2) to Article 313 of the *Criminal Law* Specific Provisions). Extracted reference counts cover patterns recognized by the parser; for example, chapter/section references in Article 12 and `"the preceding three paragraphs"` in Article 17 are not yet expanded.

### 2. Semantic Modeling & Proof Mapping (6 Semantic + 2 Skeleton Public Theorems)

| Statutory Provision | Normative Subject | Lean 4 Modeling Symbols | Core Theorems |
|---|---|---|---|
| *Criminal Law* Art. 69(1) (read with Arts. 45, 99) | Closed execution-term interval for multiple ordinary fixed-term imprisonment sentences in a single judgment (35-year tier threshold & pairwise-cap software counterexample) | `SentenceRange`, `art69CapMonths`, `art69FixedTermRange` | `art69_supported_iff`, `art69_range_spec`, `art69_range_nonempty`, `art69_range_perm`, `art69_35_year_boundary`, `art69_pairwise_cap_loses_total` |

Not modeled: death-penalty/life-imprisonment absorption, homogeneous criminal detention / public surveillance caps, and mixed principal punishments (Art. 69(1)–(2)), commutations from death reprieve or life imprisonment (Arts. 50, 78, 80), supplementary punishments (Art. 69(3)), adjudication and execution timelines for omitted or newly committed offenses (Arts. 70 and 71), pre-judgment detention credit (Art. 47), and case-by-case judicial sentencing within the lawful interval.

## XI. Civil Code Contracts Skeleton and Deposit Semantics (Stage II v0.2)

### 1. Corpus Skeleton

[`corpus/civil_code_contracts.md`](../../corpus/civil_code_contracts.md) maps to `法律/民法典` in `lexifina/china-law` and to `CnLaw.Generated.CivilCodeContracts`. It contains Articles 463–988: 526 articles, 727 paragraphs and 101 items. `civil_code_contracts_numbering_ok` proves continuous article numbering. Ingested targets in the Contracts and Succession Books are routed by article number; once the General Provisions Book is ingested, its targets become verifiable in-corpus, while targets in the still-uncollected Personality Rights, Marriage and Family, Tort Liability and Supplementary Provisions remain external rather than being presented as verified. All 526 article identifiers and 727 paragraphs are included in the kernel skeleton.

### 2. Semantics and Proofs (`CnLaw/Semantics/ContractDeposit.lean`)

Inputs are in fen; return values named `FifthFen` are in fifths of a fen. This preserves the 20% cap exactly and does not prescribe settlement of sub-fen amounts.

| Provision | Subject | Lean 4 Symbols | Core Theorems |
|---|---|---|---|
| *Civil Code* Art. 586(1)–(2) | Actual delivery and the 20% cap; excess lacks deposit effect | `effectiveDepositFifthFen`, `excessFifthFen` | `deposit_split_conserved`, `effective_deposit_bounds`, `effective_deposit_below_cap`, `effective_deposit_saturated`, `effective_deposit_monotone`, `effective_deposit_zero_delivery` |
| *Civil Code* Art. 586(2) | Delivery above the agreement, one-fen boundaries around the cap, and exact sub-fen values | `effectiveDepositFifthFen`, `excessFifthFen` | `actual_delivery_changes_agreed_amount`, `deposit_cap_one_cent_boundaries`, `deposit_fractional_cent_preserved` |
| *Civil Code* Art. 587 | Double return upon recipient default: effective-deposit principal plus an equal penalty | `receiverDefaultReturnFifthFen` | `receiver_return_principal_split`, `excess_not_doubled` |
| *Civil Code* Art. 588(2) | Supplement only the loss beyond the deposit; net relief excludes principal | `depositNetReliefFifthFen` | `deposit_net_relief_eq_max`, `deposit_net_relief_when_loss_covered`, `deposit_net_relief_when_loss_exceeds` |
| *Civil Code* Art. 588(1), with supportable liquidated damages externally determined under Art. 585 | Choose deposit relief or liquidated damages; separate principal when comparing remedies | `RemedyChoice`, `chosenNetReliefFifthFen` | `remedy_choice_no_stacking`, `liquidated_damages_choice`, `relief_comparison_excludes_principal` |

**Scope:** Under [the published Civil Code](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), Article 588(1) presupposes both clauses were agreed and, following breach by one party, the other elects a remedy. Under paragraph (2) the other party must claim the excess loss, and recoverability is determined externally. These 17 theorems prove arithmetic and choice structure, assuming a valid principal contract, ordinary default earnest money, and legally established applicability of the whole-contract penalty. Special deposit types, ordinary partial performance, purpose-defeating breaches by both parties, force majeure, assessment of loss, adjustment of liquidated damages, and the restitution basis for excess payments are not modeled. [Articles 67–68 of the Supreme People's Court interpretation](https://www.court.gov.cn/zixun/xiangqing/419382.html) provide scope guidance only. This topic registers no new `SEMANTIC_FAULTS`.

## XII. Civil Code Payment Allocation, Articles 560–561 (Stage II v0.2)

This topic reuses [`corpus/civil_code_contracts.md`](../../corpus/civil_code_contracts.md), without adding a corpus text or defect record. Legal applicability to voluntary payment, the effect of agreements and designations, and lawful balances are established externally. The two-debt Article 560 model and the single-debt Article 561 model are independent, not a verified combined algorithm for every case.

### 1. Costs, Interest and Principal Within One Debt (`CnLaw/Semantics/ContractPayment.lean`)

All fields of `DebtAmounts` and the inputs and outputs of `allocate`, `remaining` and `unappliedFen` use integer fen. The statutory entry point `statutoryAllocation` requires a positive, insufficient payment and verified ordinary terms, including no different agreement and legally payable balances. `statutoryAllocation_iff` and `statutoryAllocation_none_iff` characterize all accepted and rejected cases. Restitution or another application of unapplied payment requires a separate basis.

| Provision | Rule and boundary | Lean 4 symbols | Theorems |
|---|---|---|---|
| Art. 561, Items (1)–(3) | Allocation total, per-component bounds, and payment/debt conservation | `DebtAmounts.totalFen`, `allocate`, `remaining`, `unappliedFen` | `allocation_total`, `allocation_bounds`, `component_conservation`, `payment_conservation`, `remaining_total` |
| Art. 561, Items (1)–(3) | No payment to a junior component before a senior one is paid; condition for reducing principal | `allocate` | `fees_before_interest_and_principal`, `interest_before_principal`, `principal_payment_iff` |
| Art. 561, fixed balances | A larger payment cannot reduce any allocation or increase any remaining balance | `allocate`, `remaining` | `allocation_monotone`, `remaining_antitone` |
| Art. 561, repeated payments on static balances | Splitting and combining payments agree only with no intervening accrual, costs or balance adjustments | `allocate`, `remaining`, `unappliedFen` | `remaining_after_split_payment`, `allocation_after_split_payment`, `unapplied_after_split_payment` |
| Art. 561, computational boundaries | Zero/full payment; RMB 1,000 reduces principal by RMB 700; one-fen priority and overpayment boundaries | `allocate`, `remaining`, `unappliedFen` | `zero_payment`, `full_payment`, `payment_example`, `priority_one_cent_boundaries`, `payoff_one_cent_boundary` |


### 2. Selection and Exact Proportions Between Two Debts (`CnLaw/Semantics/ContractDebtAllocation.lean`)

`PriorityKey` records independently confirmed relative priorities: a smaller `securityOrder` means less security, a smaller `burdenOrder` means a heavier burden, and a smaller `dueOrder` means earlier maturity. Arbitrary identifiers cannot replace equal priority. The statutory branch requires both debts to be due; a valid designation also requires payment not to exceed the designated balance. The caller-facing entry point is `allocationFor`, which returns `none` for assessment when premises are missing, including the whole request when a designated balance is exceeded. The underlying `allocate` only verifies arithmetic after an order has been selected.

`allocationFor_supported_iff` characterizes the public entry point, including the positive, insufficient-payment condition. Both debts must have a positive outstanding balance. Inputs with either balance zero return `none`. Outputs are `firstNum / denominator` and `secondNum / denominator` fen. `unappliedFen` separately records payment exceeding the two debts' combined balance in the arithmetic layer. Full and excess payments do not trigger the statutory priority of Article 560. The denominator is proved positive, including a denominator of one for zero balances. No floating-point calculation or sub-fen rounding is used.

| Provision | Rule and boundary | Lean 4 symbols | Theorems |
|---|---|---|---|
| Art. 560(1) | Refer different agreements or unconfirmed premises/ranks for assessment; a valid designation takes priority; no automatic spillover of excess designated payment | `Instruction`, `route`, `allocationFor` | `agreement_requires_review`, `unconfirmed_case_requires_review`, `unconfirmed_statutory_order_requires_review`, `designation_overrides_statutory_order`, `designation_excess_requires_review` |
| Art. 560(2) | Compare two due debts by security, burden, then maturity; allocate proportionally on a tie | `PriorityKey`, `statutoryOrder`, `route` | `less_security_first`, `heavier_burden_first`, `earlier_due_first`, `equal_priority_is_proportional`, `confirmed_statutory_route` |
| Art. 560, amount properties | Positive denominator, zero balances, conservation of allocations and total payment, and per-debt caps | `ExactAllocation`, `allocate` | `allocation_denominator_positive`, `zero_balances_leave_payment_unapplied`, `allocation_conserved`, `payment_accounted_for`, `allocation_no_overpayment` |
| Art. 560(2), fixed priorities | No junior allocation before the senior debt is paid; a larger payment cannot lower either exact allocation | `allocate` | `first_priority_not_bypassed`, `second_priority_not_bypassed`, `allocation_monotone_payment` |
| Art. 560(2), equal priority | Preserve the debt ratio; exchanging debts only exchanges outputs | `allocate` | `proportional_swap`, `proportional_ratio` |
| Art. 560, boundary examples | RMB 3,000 against 6,000/4,000; one fen at 1:2; ranking dimensions, designation and assessment gates | `statutoryOrder`, `allocate`, `allocationFor` | `proportional_ordinary_example`, `fractional_fen_preserved`, `priority_dimension_examples`, `designation_and_review_examples` |

The two modules add 45 public theorems, all registered in `CnLaw/AxiomAudit.lean`. Split-payment properties concern only Article 561's static single-debt balances; they do not assert invariance when Article 560 priorities change. [Article 56 of the Contracts General Provisions Interpretation](https://www.court.gov.cn/zixun/xiangqing/419382.html) is cited only to delimit scope. Set-off, comprehensive ordering of unmatured debts and compulsory enforcement are not automatically modeled. No `SEMANTIC_FAULTS` are added.

## XIII. Civil Code Real Rights and Article 278 Voting Thresholds

### 1. Corpus and Current-Law Sources

[`corpus/civil_code_property.md`](../../corpus/civil_code_property.md) was obtained with the prescribed fetch script from the LawRefBook/Laws mirror, preserving Articles 205–462: 258 articles, 333 paragraphs and 97 items. It maps to `法律/民法典` and `CnLaw.Generated.CivilCodeProperty`; `civil_code_property_numbering_ok` and `civil_code_property_increasing_ok` prove continuity and strict ordering. Its 81 open-textured articles remain marked for human judgment.

The [official Code](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html) and the [archived SPC Condominium Ownership Interpretation](../../corpus/condominium_ownership_interp.md), Articles 7–9, supply the statutory context. Article 7 explains the other major matters in Article 278(1)(9). Articles 8–9 inform the area and headcount inputs: the recorded area in the register, then the measured or contractual area where applicable, and owner counts with the statutory consolidation for unsold or undelivered units and buyers owning multiple units. The caller supplies those facts and the matter classification.

### 2. Numerical Model and 21 Semantic Theorems (`CnLaw/Semantics/OwnersVoting.lean`)

`Measure` records total, validly participating and approving quantities; `Ballot` records both area and headcount. Its three area values sum exclusive-part areas of all, participating and approving owners in one exact integer unit, without adding common-part area. Numerical validity requires positive totals and approving ≤ participating ≤ total in both dimensions. These checks do not establish that both dimensions describe the same owners and valid votes; that is an external premise. `numericalResult` returns `none` for invalid numbers; `some true` / `some false` mean only that the numerical thresholds are met / not met. Participation uses `2 × total ≤ 3 × participating`, ordinary consent uses `participating < 2 × approving`, and enhanced consent uses `3 × participating ≤ 4 × approving`, with no integer division or floating-point rounding.

| Statutory provision / verification purpose | Model symbols | Theorems |
|---|---|---|
| Art. 278(1)(6)–(8) require enhanced consent; other listed matters use ordinary consent | `Matter`, `Matter.consentKind` | `enhanced_matters_iff` |
| Art. 278(2): both dimensions at both stages, with numerical validity | `numericalResult`, `MeetsThresholds` | `numerical_result_true_iff`, `numerical_result_false_iff`, `numerical_result_none_iff`, `invalid_input_returns_none`, `invalid_input_examples`, `acceptance_requires_both_quorums` |
| Positive totals and quorum imply positive participation denominators | `Measure.Valid`, `Measure.HasQuorum` | `quorum_requires_positive_participation` |
| Two thirds and three quarters include equality; a majority excludes one half | `HasQuorum`, `OrdinaryConsent`, `EnhancedConsent` | `quorum_includes_two_thirds`, `ordinary_excludes_one_half`, `enhanced_includes_three_quarters`, `consent_boundary_examples`, `participation_boundary_examples` |
| Enhanced thresholds imply ordinary thresholds; more approvals with fixed participants preserve acceptance | `MeetsThresholds` | `enhanced_consent_implies_ordinary`, `enhanced_thresholds_imply_ordinary`, `approvals_monotone` |
| Art. 278(1)(5)–(6): 120 equal-area owners, 80 participants and 45 approvals distinguish use from raising of maintenance funds | `uniformBallot`, `numericalResult` | `use_and_raise_funds_differ` |
| Implementation error: using all owners instead of participants as the consent denominator | `MeetsThresholds` | `total_denominator_rejects_eligible_votes` |
| Implementation error: omitting either area or headcount conditions | `numericalResult` | `owners_only_check_is_insufficient`, `area_only_check_is_insufficient` |
| With unchanged approvals, more participants can lower the approval share; an institutional effect | `uniformBallot`, `numericalResult` | `increased_participation_can_change_result` |

**Legal boundaries:** Owner eligibility, aggregation, area sources, voting scope, proxies and ballot validity, valid participation (not merely notice delivery), matter classification, procedure, local rules and minority rights require external legal and factual determinations. Without these premises, arithmetic cannot establish resolution validity. Article 279’s unanimity of interested owners and Article 281(2)’s emergency repair route are outside this model; Article 280(2)’s revocation remedy requires separate assessment. [Case 5 of the SPC’s December 4, 2026 property-dispute cases](https://www.court.gov.cn/zixun/xiangqing/519391.html) illustrates that a majority decision can still infringe minority rights; it is not a new interpretation changing the ratios. This review found no published revision changing those ratios, without claiming that future revisions cannot occur. This topic verifies implementation of current rules, adds no `SEMANTIC_FAULTS` or amendment draft, and leaves the defect register unchanged.

## XIV. Civil Code Book I (General Provisions) Skeleton and Limitation/Period Mapping (Stage II v0.2 Increment)

### 1. Corpus Skeleton and Reference Verification

[`corpus/civil_code_general.md`](../../corpus/civil_code_general.md) ingests Articles 1–204 through the prescribed script from the LawRefBook/Laws mirror: **204 articles, 299 paragraphs, and 78 items**. It corresponds to `法律/民法典` in `lexifina/china-law` and to the skeleton module `CnLaw.Generated.CivilCodeGeneral`. `civil_code_general_numbering_ok` and `civil_code_general_increasing_ok` verify contiguous and strictly increasing article numbers. In total the repository now has **682 live in-corpus references**; Book I makes **83** previously external references verifiable in-corpus and contributes **5** live references of its own. All 204 article numbers and 299 paragraphs enter the kernel skeleton.

| Official text | `lexifina/china-law` path | Lean 4 skeleton module | Articles | Paragraphs | Numbering theorem |
|---|---|---|---:|---:|---|
| [`corpus/civil_code_general.md`](../../corpus/civil_code_general.md) | `法律/民法典` (Articles 1–204) | `CnLaw.Generated.CivilCodeGeneral` | 204 | 299 | `civil_code_general_numbering_ok` |

### 2. Limitation and Period Boundary Mapping (`CnLaw/Semantics/CivilGeneral.lean`, 21 Public Theorems)

This module uses whole months as an absolute time axis (`Month := Nat`; functions and theorems use the equivalent `Nat`). Concrete calendar dates, leap years, statutory-holiday extensions, and day- or hour-based computation are established by the external factual layer under Articles 200–204. The module verifies only ordering, windows, and upper bounds, and does not replace calendar facts or determine whether a right arose, whether the holder knew or should have known, whether an obstacle actually existed, or whether a defence succeeds in an individual case.

| Statutory provision | Subject and boundary | Lean 4 symbols | Theorems |
|---|---|---|---|
| Civil Code Art. 188 | General period of 36 months; maximum protection of 240 months from damage | `nominalEnd`, `absoluteEnd` | `nominal_end_eq`, `absolute_end_eq` |
| Civil Code Art. 194 | Suspension when the obstacle interval intersects the final-six-month window `[end-6, end)` (including a persisting obstacle that enters the window); no effect without intersection, earlier protected endpoint | `lastSixStart`, `inSuspensionWindow`, `suspendedEnd`, `protectedEnd` | `last_six_start_nominal`, `window_lower_boundary`, `window_before`, `persisting_obstacle_suspends`, `suspension_end_ge`, `suspension_extends`, `suspension_no_effect_outside_window`, `protected_end_le_absolute` |
| Civil Code Art. 195 | Interruption restarts a 36-month period | `interruptionEnd` | `interruption_restart_not_earlier`, `interruption_restart_strict` |
| Civil Code Art. 196 | Four categories are not subject to limitation; other claims are. `returnProperty` covers only the return of immovable property rights and registered movable property rights under Article 196(2) | `ClaimKind`, `subjectToLimitation` | `non_limitation_claims`, `other_claims_subject` |
| Civil Code Art. 197 | Party agreements on period/method/suspension/interruption are ineffective; advance waiver is ineffective | `limitationAgreementEnforceable`, `preWaiverEffective` | `party_agreement_void`, `pre_waiver_void` |
| Civil Code Art. 199 | Unless otherwise provided by law, exclusive periods run from knowledge or constructive knowledge; no suspension, interruption, or extension | `exclusiveEnd`, `exclusiveWithSuspension`, `exclusiveWithInterruption`, `exclusiveWithExtension` | `exclusive_period_no_suspension`, `exclusive_period_no_interruption`, `exclusive_period_no_extension` |
| Civil Code Arts. 192 and 193 | After expiry, defence only without agreement to perform and without full performance. Partial performance does not automatically extinguish the defence for the unperformed part; it may itself constitute an agreement to perform the remaining debt, and whether and to what extent it does so depends on the scope of the promise. Return is not handled; courts cannot raise limitation sua sponte | `mayInvokeExpiryDefense`, `courtMayRaiseSuaSponte` | `expired_defense_only_without_performance`, `court_cannot_raise_sua_sponte` |

**Applicability boundaries**: Judicial extension for special circumstances under Article 188(2), the special starting rules in Articles 189–191, arbitration limitation under Article 198, and exclusive periods other than Article 199 all require external legal determination. Article 196 verifies only the four statutory labels; concrete classification is not automatic, and `returnProperty` covers only the return of immovable property rights and registered movable property rights under Article 196(2). Whether partial performance constitutes an agreement to perform the remaining debt depends on the scope of the promise and cannot be inferred merely from incomplete performance; this model takes `agreedToPerform` as an external input. Article 199 presupposes the 'unless otherwise provided by law' qualification, so special provisions prevail. Article 197 models agreements and advance waivers as unenforceable without assessing the contract-law effect of existing agreements or consequences of performance. This topic positively verifies implementation of current rules and adds no `SEMANTIC_FAULTS` or amendment draft. The current `openTexture` counts are a keyword-scan lower bound; persistent or open-ended clauses such as Article 194(5), Article 196(4) and the "and other rights" wording in Article 199 still require manual review.
