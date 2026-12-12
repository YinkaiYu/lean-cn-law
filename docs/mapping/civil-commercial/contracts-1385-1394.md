## 买卖中多交部分的价款和通知（`CnLaw/Semantics/CivilCommercial/Contracts/SaleExcess.lean`）

[《民法典》第 629 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限已核实的同质货物、同一数量单位、多交部分整体接收或拒收。按约定单价计算增量，单位为分。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 交付不足或恰好相等，不进入多交分支 | `assess` | `no_excess_iff` |
| 接收时增量价款与合同数量对应价款之和等于全部交付价款 | `extraPrice` | `accepted_price`、`price_conservation`、`only_acceptance_charges` |
| 拒收须及时通知，选择、价格或通知及时性缺证单列 | `noticeDue` | `refusal_notice_iff`、`unresolved_inputs`、`excess_examples` |

## 检修中断供电和灾害断电（`CnLaw/Semantics/CivilCommercial/Contracts/PowerInterruption.lean`）

[《民法典》第 652、653 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限计划检修已中断供电、自然灾害断电两种情形。按国家有关规定核定事先通知和及时抢修的履行情况。因果关系指未履行相应义务与用电人损失之间的联系。排除欠费停电和赔偿数额裁量。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 检修查事先通知，灾害查及时抢修 | `duty`、`performed` | `maintenance_route`、`disaster_route` |
| 违反义务、正数损失（分）、因果关系均成立才肯定责任 | `assess` | `liability_iff`、`same_loss_switch` |
| 按适用义务分别保留履行、损失和因果证据。各项可同时标记缺证、证据冲突或待核裁量 | `Evidence`、`Report` | `evidence_preserved`、`simultaneous_review` |
| 已履行或损失为零，却同时肯定本项违约致损时，责任基础转为事实矛盾待核，保留原始履行结论 | `screen` | `inconsistent_iff`、`loss_boundaries`、`interruption_examples` |

## 承揽中定作人不协助的救济（`CnLaw/Semantics/CivilCommercial/Contracts/WorkAssistance.lean`）

[《民法典》第 778 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。先判断最初是否需要协助、未协助及其与不能完成的因果关系，再按有效催告后的进展判断解除。外部核定合理期限、履行和届满事实。催告、顺延记录最初资格，不计算顺延天数，也不处理第三人承揽。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 协助义务、催告及顺延的条件 | `assess`、`both` | `duty_tracks_need`、`both_true`、`demand_iff`、`extension_matches_demand` |
| 解除须具备催告基础并在合理期限届满后仍不履行 | `mayTerminate` | `termination_iff`、`mere_delay`、`early_or_cured` |
| 缺证保留未知，催告前与届满后对照 | `Stage`、`Result` | `incomplete_record`、`assistance_examples` |

## 承揽成果分批交付与报酬到期（`CnLaw/Semantics/CivilCommercial/Contracts/WorkDeliveryFee.lean`）

[《民法典》第 782、510 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。输入同一合同截至核算日的到期依据和经核实可用于抵充本次到期报酬的累计付款（分）。专用于未来批次的款项不计入。抵充范围未明时传入 `none`，余额待核。按交付核算时，须先核实完整台账、每批对应的报酬及交付状态，批号唯一不代替实物核查。不涉及留置权。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 约定优先，其次为依第 510 条确定的期限，证据不足不推定已穷尽补充途径 | `Schedule`、`assess` | `agreed_priority`、`resolved_priority`、`unknown_schedule` |
| 仍无法确定时按交付部分计取报酬，缺台账或重号待核 | `deliveredFee` | `fallback_due`、`delivered_append`、`skip_undelivered`、`missing_ledger`、`repeated_id` |
| 到期余额与未抵充金额守恒，已付不明待核 | `settle` | `settlement_conservation`、`positive_balance_iff`、`missing_paid`、`partial_example` |

## 客运迟延与服务等级变化（`CnLaw/Semantics/CivilCommercial/Contracts/PassengerDisruption.lean`）

[《民法典》第 820、821 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限定有效客票，迟延或其他不能正常运输情形、损失因果、归责、擅自降级和减收标准均由外部核实。分别核验请求，不叠加两次退票。排除伤亡、行李损害。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 第 820 条及时告知提醒、必要安置、依请求改乘或退票与损害赔偿分开 | `delay`、`service`、`damages` | `service_independent`、`nonattributable_still_assist`、`damages_iff`、`uncertain_causation` |
| 第 821 条擅自降级按请求退票或减收，升级不得加收。减收金额以分计，须为正且不超过已付票款 | `fare` | `downgrade_refund`、`reduction_iff`、`missing_reduction`、`upgrade_no_surcharge` |

## 委托事务预付与必要垫款（`CnLaw/Semantics/CivilCommercial/Contracts/MandateAdvance.lean`）

[《民法典》第 921 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限已成立委托关系中同一笔事务支出。台账按分记录实际用于该项支出的预付款和受托人独立垫款，二者不得重叠。缺台账或来源无法核实则待核。排除报酬和转委托。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 委托人预付义务与事后偿还分开，不从资金缺口推定垫付 | `assess`、`Ledger` | `prepayment_duty`、`no_gap_inference`、`missing_ledger`、`inconsistent` |
| 仅对实际必要垫款确认本金与利息义务，利率或期间未知不计算利息金额 | `reimbursement`、`interestBasis` | `necessity_pending`、`actual_outlay`、`no_double_count`、`missing_interest_basis` |

## 物业费拒付与催收（`CnLaw/Semantics/CivilCommercial/Contracts/PropertyFeeCollection.lean`）

[《民法典》第 944 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。服务合规须同时满足约定和有关规定。以核定的违约逾期余额（分）及有效催告后的合理期限阶段为输入，不裁判服务质量、诉讼受理或仲裁权限。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 仅以未接受或无需接受服务拒付，其他理由或缺证待核 | `objection` | `sole_ground_iff`、`missing_service` |
| 催告、等待、届满仍未付及付清 | `route` | `unpaid_timeline`、`escalation_iff`、`paid_in_full`、`unknown_arrears` |
| 物业服务人不得停电、停水、停热或停气催费 | `cutoffAllowed` | `cutoff_never_authorized` |

## 行纪交易指定价（`CnLaw/Semantics/CivilCommercial/Contracts/CommissionPrice.lean`）

[《民法典》第 955、510 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。指定价、实际价和补偿额为同一交易的可比金额（分）。特别价格指示及遵守情况由外部核实。补偿不足仅报告尚差金额，不推导交易无效。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 低卖、高买的同意及补差下界 | `assess` | `trade_symmetry`、`consent_suffices`、`payment_threshold`、`buy_payment_threshold`、`one_fen_short` |
| 有利差额按约处理增酬，依第 510 条仍无法确定时利益归委托人 | `Bonus` | `favorable_branches` |
| 特别指示与价差分别报告 | `Report` | `special_instruction`、`pending_instruction`、`instruction_independent_of_price`、`simultaneous_findings_examples` |
| 缺证、证据冲突与待人工判断分列 | `Fact` | `unverified_price`、`adverse_pending_evidence` |
| 价差、剩余补偿额与对委托人的效力 | `PriceResult` | `adverse_calculation`、`shortfall_requires_review`、`at_target`、`price_examples` |

## 中介报酬和费用（`CnLaw/Semantics/CivilCommercial/Contracts/BrokerRemuneration.lean`）

[《民法典》第 963、964、510 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。是否因中介促成合同成立由外部认定。媒介分摊限合同双方，金额单位为分。排除第 965 条跳单。

| 规则 | 模型 | 定理 |
| --- | --- | --- |
| 促成时委托人付酬，媒介促成时双方均摊，活动费用归中介人 | `allocate`、`assess` | `client_only`、`equal_iff`、`successful_split`、`odd_fee_preserved`、`success_costs` |
| 依第 510 条仍不能确定报酬时根据劳务合理确定，缺证另列 | `FeeBasis` | `unresolved_fee`、`unknown_success` |
| 未促成时无报酬请求，仅按约请求已核实且受约定覆盖的必要支出 | `Expenses` | `failure_bars_fee`、`necessary_expense_iff`、`missing_expense_evidence` |

## 民事合伙损益分配与追偿（`CnLaw/Semantics/CivilCommercial/Contracts/PartnershipRecourse.lean`）

[《民法典》第 972、973 条](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)（2021 年 1 月 1 日起施行）。限已核实成员名册的民事合伙。将追偿人列在首位，其余成员按固定顺序输入。利润和亏损分别选用相应权重，内部债务分担比例须另行确认。

| 核验事项 | 模型 | 定理 |
| --- | --- | --- |
| 约定优先，无约定或不明确时协商，协商不成看实缴，确认比例无法确定才平均分担 | `allocate` | `contract_first`、`consultation_next`、`paid_in_next`、`equal_last` |
| 缺证、人数不符、权重和为零时待核，各份额分子之和等于总额乘共同分母 | `checked`、`parts` | `missing_stops`、`invalid_weights`、`share_conservation` |
| 对外连带与内部追偿分开；本次实付须对应同一笔债务，超债务额待核 | `assessDebt`、`recover` | `external_independent`、`unknown_internal`、`inconsistent_payment`、`within_iff`、`exact_threshold`、`excess_exact` |

分子以分计，分母为正权重和。超额仅核算相对本人份额的差额，不决定对各合伙人的最终执行金额。
