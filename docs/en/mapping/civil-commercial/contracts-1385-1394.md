## Excess quantities in a sale (`CnLaw/Semantics/CivilCommercial/Contracts/SaleExcess.lean`)

[Civil Code Art. 629](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Assume homogeneous goods, consistent units and a single decision covering the entire excess. The agreed unit price and incremental payment are in fen.

| Rule | Model | Theorems |
| --- | --- | --- |
| A short or exact delivery falls outside the excess rule | `assess` | `no_excess_iff` |
| On acceptance, the price of the agreed quantity plus the increment equals the price of the full delivery | `extraPrice` | `accepted_price`, `price_conservation`, `only_acceptance_charges` |
| Refusal requires timely notice. Missing choice, price or timeliness evidence remains distinct | `noticeDue` | `refusal_notice_iff`, `unresolved_inputs`, `excess_examples` |

## Power interruptions for maintenance and disaster outages (`CnLaw/Semantics/CivilCommercial/Contracts/PowerInterruption.lean`)

[Civil Code Arts. 652–653](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Assume an actual interruption for planned maintenance or an outage caused by a natural disaster. Compliance with applicable national requirements for notice and repair is determined externally. Causation links breach of the relevant duty to the user's loss. Arrears and the quantum of damages are outside scope.

| Rule | Model | Theorems |
| --- | --- | --- |
| Prior notice for maintenance, timely repair for disasters | `duty`, `performed` | `maintenance_route`, `disaster_route` |
| Liability requires breach, positive loss in fen and causation | `assess` | `liability_iff`, `same_loss_switch` |
| Preserve performance of the relevant duty, loss and causation separately. Each field can flag missing evidence, conflicting evidence or a pending judgment | `Evidence`, `Report` | `evidence_preserved`, `simultaneous_review` |
| A claim that this breach caused loss conflicts with confirmed performance or zero loss. Flag liability for review while preserving the performance finding | `screen` | `inconsistent_iff`, `loss_boundaries`, `interruption_examples` |

## Failure to assist under a contract for work (`CnLaw/Semantics/CivilCommercial/Contracts/WorkAssistance.lean`)

[Civil Code Art. 778](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. First assess the need for assistance, initial failure and whether that failure prevented completion. Then assess termination in light of progress after a valid demand. Reasonableness of the period, performance and expiry are external facts. Demand and extension record initial eligibility. The model excludes extension length and third-party work.

| Rule | Model | Theorems |
| --- | --- | --- |
| Duty to assist and conditions for demand and extension | `assess`, `both` | `duty_tracks_need`, `both_true`, `demand_iff`, `extension_matches_demand` |
| Termination requires grounds for a demand and continued nonperformance after the reasonable period | `mayTerminate` | `termination_iff`, `mere_delay`, `early_or_cured` |
| Preserve uncertainty and contrast pre-demand and overdue cases | `Stage`, `Result` | `incomplete_record`, `assistance_examples` |

## Remuneration for work delivered in batches (`CnLaw/Semantics/CivilCommercial/Contracts/WorkDeliveryFee.lean`)

[Civil Code Arts. 782 and 510](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Use the basis for amounts due under one contract and only verified payments available against the remuneration due on the assessment date, in fen. Exclude funds reserved for future batches. Pass `none` if allocation is unclear and leave the balance unresolved. Delivery-based assessment requires a complete ledger with verified remuneration and delivery status per batch. Unique IDs do not establish physical separation. Liens are outside scope.

| Rule | Model | Theorems |
| --- | --- | --- |
| Agreed dates take priority, followed by dates resolved under Art. 510. Missing evidence does not establish exhaustion of that procedure | `Schedule`, `assess` | `agreed_priority`, `resolved_priority`, `unknown_schedule` |
| Only if unresolved, accrue remuneration corresponding to delivered work. Missing ledger or duplicate IDs require review | `deliveredFee` | `fallback_due`, `delivered_append`, `skip_undelivered`, `missing_ledger`, `repeated_id` |
| Reconcile outstanding and unapplied amounts, preserving uncertainty about payments | `settle` | `settlement_conservation`, `positive_balance_iff`, `missing_paid`, `partial_example` |

## Passenger disruption and changes in service standard (`CnLaw/Semantics/CivilCommercial/Contracts/PassengerDisruption.lean`)

[Civil Code Arts. 820 and 821](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Assume a valid ticket. Establish delay or other disruption, causal loss, attribution, unauthorized downgrade and applicable reduction externally. Assess requests separately without adding two refunds. Personal injury, death and baggage damage are excluded.

| Rule | Model | Theorems |
| --- | --- | --- |
| Art. 820 separates timely information and reminders, necessary arrangements and requested rebooking or refund from damages | `delay`, `service`, `damages` | `service_independent`, `nonattributable_still_assist`, `damages_iff`, `uncertain_causation` |
| Art. 821 requires refund or fare reduction as requested for unauthorized downgrade, and bars upgrade surcharges. A quantified reduction must be positive and within the paid fare in fen | `fare` | `downgrade_refund`, `reduction_iff`, `missing_reduction`, `upgrade_no_surcharge` |

## Mandate prepayment and necessary advances (`CnLaw/Semantics/CivilCommercial/Contracts/MandateAdvance.lean`)

[Civil Code Art. 921](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Assess one expense under an established mandate. The ledger records prepaid funds actually applied and the agent's separate outlay in fen. They must not overlap. Missing records or unverified sources require review. Remuneration and subdelegation are excluded.

| Rule | Model | Theorems |
| --- | --- | --- |
| Separate prepayment duty from later reimbursement. A funding gap does not prove an advance | `assess`, `Ledger` | `prepayment_duty`, `no_gap_inference`, `missing_ledger`, `inconsistent` |
| Only actual necessary advances trigger repayment with interest. An unknown rate or period leaves interest unquantified | `reimbursement`, `interestBasis` | `necessity_pending`, `actual_outlay`, `no_double_count`, `missing_interest_basis` |

## Property fee collection (`CnLaw/Semantics/CivilCommercial/Contracts/PropertyFeeCollection.lean`)

[Civil Code Art. 944](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Compliance requires both contractual and regulatory performance. Inputs are verified overdue arrears in breach of contract (fen) and the reasonable period following a valid demand. Service quality, court acceptance and arbitral jurisdiction are outside scope.

| Rule | Model | Theorems |
| --- | --- | --- |
| Sole ground of non-receipt or lack of need, with other grounds and missing evidence reserved | `objection` | `sole_ground_iff`, `missing_service` |
| Demand, waiting period, unpaid balance after expiry and payment in full | `route` | `unpaid_timeline`, `escalation_iff`, `paid_in_full`, `unknown_arrears` |
| No power, water, heating or gas cutoff by the provider for collection | `cutoffAllowed` | `cutoff_never_authorized` |

## Commission agent trading prices (`CnLaw/Semantics/CivilCommercial/Contracts/CommissionPrice.lean`)

[Civil Code Arts. 955 and 510](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Target price, actual price and compensation use comparable amounts in fen for one transaction. Special instructions and compliance are established externally. A shortfall reports the remaining amount without inferring invalidity.

| Rule | Model | Theorems |
| --- | --- | --- |
| Consent and compensation threshold for selling low or buying high | `assess` | `trade_symmetry`, `consent_suffices`, `payment_threshold`, `buy_payment_threshold`, `one_fen_short` |
| Agreed extra remuneration for a favorable difference, with the gain going to the principal if terms remain unresolved after Art. 510 | `Bonus` | `favorable_branches` |
| Special instructions and price calculations are independent | `Report` | `special_instruction`, `pending_instruction`, `instruction_independent_of_price`, `simultaneous_findings_examples` |
| Keep missing, conflicting and unresolved judgments distinct | `Fact` | `unverified_price`, `adverse_pending_evidence` |
| Price gap, remaining compensation and effect on the principal | `PriceResult` | `adverse_calculation`, `shortfall_requires_review`, `at_target`, `price_examples` |

## Brokerage remuneration and expenses (`CnLaw/Semantics/CivilCommercial/Contracts/BrokerRemuneration.lean`)

[Civil Code Arts. 963, 964 and 510](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Causal procurement of contract formation is determined externally. Equal shares cover two contracting parties. Amounts use fen. Circumvention under Art. 965 is excluded.

| Rule | Model | Theorems |
| --- | --- | --- |
| Client pays on success, both parties share equally for mediation, broker bears expenses | `allocate`, `assess` | `client_only`, `equal_iff`, `successful_split`, `odd_fee_preserved`, `success_costs` |
| Reasonable remuneration based on work if unresolved after Art. 510, separate from missing evidence | `FeeBasis` | `unresolved_fee`, `unknown_success` |
| No remuneration on failure, only verified necessary expenses covered by agreement | `Expenses` | `failure_bars_fee`, `necessary_expense_iff`, `missing_expense_evidence` |

## Civil partnership allocations and recourse (`CnLaw/Semantics/CivilCommercial/Contracts/PartnershipRecourse.lean`)

[Civil Code Arts. 972–973](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Use a verified civil partnership roster with the claimant first and all other members in a fixed order. Select weights separately for profits and losses. Internal debt shares require independent confirmation.

| Check | Model | Theorems |
| --- | --- | --- |
| Contract first, then consultation where terms are absent or unclear. After failed consultation use paid-in ratios, then equal shares only if ratios are indeterminable | `allocate` | `contract_first`, `consultation_next`, `paid_in_next`, `equal_last` |
| Missing evidence, wrong roster length and zero total weight require review. Numerators sum to the amount times the common denominator | `checked`, `parts` | `missing_stops`, `invalid_weights`, `share_conservation` |
| External joint and several liability is separate from internal recourse. Payment must concern the same debt. Payment exceeding the debt requires review | `assessDebt`, `recover` | `external_independent`, `unknown_internal`, `inconsistent_payment`, `within_iff`, `exact_threshold`, `excess_exact` |

Numerators use fen and the denominator is the positive sum of weights. The excess over the claimant’s share does not determine the amount enforceable against each other partner.
