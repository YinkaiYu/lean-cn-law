## Warehouse collection and eligibility for deposit in lieu of performance (`CnLaw/Semantics/CivilCommercial/Contracts/WarehousePickup.lean`)

[Civil Code Arts. 914–916](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Warehouse contracts only. Verify standing, term, document validity, preparation time, effective demand, reasonable period and surcharge externally. Amounts use fen.

| Rule | Model | Theorems |
| --- | --- | --- |
| Absent or unclear term permits collection at any time by the depositor or warehouse receipt holder. The keeper must allow necessary preparation time when requesting collection. Missing evidence is distinct | `access` | `open_term_parties`, `unknown_timing` |
| A valid warehouse receipt, entry slip or other accepted document suffices at expiry. Early pickup brings no discount. Late pickup requires a surcharge even if its amount remains pending | `access`, `fee` | `sufficient_voucher`, `no_early_reduction`, `late_unpriced`, `positive_increment` |
| Uncollected goods at expiry permit a demand. Noncollection after the reasonable period permits deposit. Fees are assessed separately | `nextStep`, `assess` | `deposit_iff`, `picked_ends_notice`, `fee_ignores_notice`, `notice_ignores_fees`, `collection_examples` |

Pickup timing affects the fee screen only after actual collection. Eligibility alone establishes neither actual deposit nor its validity or discharge of the debt.

## Defective gifts (`CnLaw/Semantics/CivilCommercial/Contracts/GiftDefect.lean`)

[Civil Code Art. 662](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Monetary claims only, excluding revocation. Verify the burden limit, seller-equivalent liability, loss caused by intentional nondisclosure or assurance of no defects, and overlap externally. Amounts use fen.

| Rule | Model | Theorems |
| --- | --- | --- |
| No first-paragraph liability for ordinary gifts. The burden limits seller-equivalent liability | `seller` | `ordinary_no_seller`, `burden_limit`, `unknown_burden` |
| The second paragraph tests grounds and causation independently of the first paragraph’s cap | `damages`, `assess` | `damages_independent`, `ground_suffices`, `missing_link`, `cause_excluded` |
| Deduct verified overlap when both amounts are positive. Missing overlap or overlap exceeding either amount leaves the total pending | `combine` | `unknown_overlap`, `invalid_overlap`, `net_conservation`, `full_overlap`, `defect_examples` |

This arithmetic check avoids duplicate recovery on verified amounts without deciding how a court should resolve competing claims.

## Civil Code Articles 712–713, lease repair, self-repair expenses and interference with use

[Official text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) · [Corpus](../../../../corpus/civil_code_contracts.md) · [Model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/LeaseRepair.lean) · [Acceptance cases](../../../../scripts/judgments/lease_repair_rule_examples.lean) · [Issue scope](https://github.com/lean-cn-law/lean-cn-law/issues/1428)

The edition was adopted on 28 May 2020 and took effect on 1 January 2021. This is rule verification, with no legislative defect registered. The caller must establish the same lease, the same repair episode and the edition's applicability to the facts; the effective date alone does not determine transitional application.

| Provision | Established facts and result | Principal proofs |
|---|---|---|
| Article 712 and Article 713(2) | The statutory lessor duty requires established applicability, a repair need, no different agreement and no causal tenant fault. An effective different agreement requires its actual terms; its existence alone does not identify the tenant as expense payer. | `repair_duty_iff`, `other_agreement_controls`, `other_agreement_does_not_identify_payer` |
| Article 713(1), sentence 1 | Request time, the last reasonable instant, observation time and performance record are separate inputs. Reasonableness is externally established; no fixed number of days is imposed. The last instant is still within the period. | `within_period`, `cutoff_is_still_in_period`, `first_instant_after_cutoff`, `timely_fulfillment`, `late_fulfillment` |
| Article 713(1), sentence 2 | For the ordinary requested-repair route, a lessor duty, nonperformance beyond the reasonable period when self-repair starts, actual self-repair and a verified expense support lessor payment. RMB800 equals 80000 fen. | `lessor_expense_iff`, `expense_exact`, `acceptance_800_yuan`, `ordinary_family`, `nonempty_reimbursement` |
| Article 713(2) | Established tenant fault causing the repair need is not overridden by a request, elapsed time, self-repair or any expense amount. Any voluntarily assumed contractual liability is assessed separately. | `fault_never_creates_default_duty`, `notice_cannot_override_fault` |
| Article 713(1), sentence 3 | In the ordinary established case, actual repair causing interference with use supports a corresponding rent reduction or term extension, separately from repair expense. Specific adjustment terms are distinct from repair-allocation terms. | `relief_iff`, `relief_independent_of_notice_and_expense`, `repair_allocation_does_not_set_adjustment_terms`, `expense_independent_of_use_impact` |

Money is represented in exact natural-number fen. The external amount accepts an integer and rejects negatives; unknown is distinct from verified zero or one fen. `missing_amount_is_not_zero` retains established expense liability while leaving quantum pending. `zero_and_one_fen`, `negative_amount_rejected` and `one_fen_sensitivity` cover the monetary boundaries. `ordinary_family` constructs a satisfying positive input for every natural-number amount, rather than relying solely on the RMB800 example or unsatisfiable premises.

`stageAt` queries the actual start of self-repair on one verified chronological scale, rather than inferring eligibility from default observed later. `premature_repair_not_cured_by_later_delay` rejects retrospective validation of premature repair; `later_completion_preserves_history` retains the historical state before later performance. If only a calendar day is known and within-day order is unresolved, refine the scale or retain unknown performance. `completedAt` is a verified fact of completed performance at that instant; it does not guess within-day order.

`missing_reasonable_deadline` preserves an unestablished reasonable period as pending; unknown requests and performance are likewise separate. No request, an open period, completed performance or unproved self-repair does not establish expense shifting through this model. Independent emergency-repair or other claims remain outside the route. Reversed deadlines, future requests, future completion, future self-repair and same-episode completion recorded before the request have explicit error branches.

Article 713(2) expressly addresses the repair duty. The model does not expand that wording into denial of every use-related remedy: tenant-fault cases produce `faultInteractionReview` for rent/term adjustment, and different adjustment terms also require review. The ordinary branch supplies only the direction of corresponding rent reduction or term extension. It does not elect a remedy, quantify it, infer an RMB800 rent reduction from an RMB800 repair bill, or automatically cumulate both remedies. Causation between actual repair and interference with use must be established; unknown impact is not absence of impact.

## Route deviation and extra freight (`CnLaw/Semantics/CivilCommercial/Contracts/RouteFreight.lean`)

[Civil Code Arts. 812–813](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Limited to single-leg freight. Establish the applicable agreed or usual route, compliance and causal increment externally. Amounts are in fen. Excludes through carriage and force majeure refunds.

| Rule | Model | Theorems |
| --- | --- | --- |
| Compliance or no increase yields zero under this defense. Missing route or performance evidence requires review | `Route`, `assess` | `compliant_route`, `no_extra`, `missing_route`, `missing_compliance` |
| Only the causal increment is refusable. Review missing causation for a positive increase or attribution above the increase | `Bill`, `Assessment` | `causal_split`, `cap_and_conservation`, `missing_causation`, `inconsistent_increment` |

## Consignor instructions before delivery (`CnLaw/Semantics/CivilCommercial/Contracts/ConsignorInstructions.lean`)

[Civil Code Art. 829](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. The cutoff is the carrier’s delivery to the consignee. The consignor makes the request. Supply a complete, non-overlapping ledger of carrier losses in fen with externally assessed causation.

| Rule | Model | Theorems |
| --- | --- | --- |
| Before delivery the consignor may request suspension, return, a changed destination or delivery to another consignee. Later requests fall outside the article. Uncertain timing requires review | `Instruction`, `assess` | `before_all_instructions`, `permission_iff`, `delivery_cutoff` |
| Advance compensation is not required for the request. Exclude unrelated losses. Missing records or uncertain causation for a positive item leave the total pending | `compensation` | `missing_ledger`, `causal_addition`, `unrelated_excluded`, `unknown_positive_loss`, `zero_neutral` |

## Collection and return of the original property and fruits in ordinary custody (`CnLaw/Semantics/CivilCommercial/Contracts/CustodyCollection.lean`)

[Civil Code Arts. 899–900](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Ordinary custody only. Excludes warehousing, substitutes under Art. 901 and fault determinations. Verify identity, fruits and quantities returned. Where special reasons exist, review the effect of the request separately. Under Art. 896, a third party’s claim alone does not excuse return. Check lawful preservation or enforcement measures separately, as well as a lien for unpaid fees and any contrary agreement under Art. 903. `returnBoth` reports outstanding quantities of the original property and fruits without deciding whether immediate delivery is possible.

| Rule | Model | Theorems |
| --- | --- | --- |
| Depositor may collect at any time. Distinguish no term, unclear terms, a fixed term and missing evidence for custodian requests | `collection` | `depositor_anytime`, `unbounded_request`, `asymmetry_iff`, `missing_term`, `fixed_exceptions` |
| Expiry or early collection triggers return. Account separately for property and fruits. Excess returns require review | `assess`, `outstanding` | `due_iff`, `incomplete_trigger`, `separate_accounts`, `item_conservation`, `invalid_count` |

## Joint development and patent applications (`CnLaw/Semantics/CivilCommercial/Contracts/JointPatent.lean`)

[Civil Code Art. 860](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Assume an invention from joint development and a complete, deduplicated roster. Record one position per party. The default waiver route covers a single declared waiver. Check filing and transfer agreements separately.

| Rule | Model | Theorems |
| --- | --- | --- |
| Shared entitlement by default, sole or joint filing by remaining parties after one waiver, confirmed objection bars filing | `file` | `single_waiver`, `objection_blocks`, `three_party_example` |
| Insufficient roster, conflicting declarations by one party and missing evidence | `Position` | `bad_roster`, `conflict_separate`, `missing_position` |
| Free implementation by the waiving party after grant to the applicants on this route. Separately check other co-developers’ priority on equal terms for a transfer of the shared application right | `freeUse`, `priority` | `free_use_iff`, `grant_missing`, `priority_iff` |

## Use and transfer of technical secrets (`CnLaw/Semantics/CivilCommercial/Contracts/DevelopmentSecret.lean`)

[Civil Code Arts. 861 and 510](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Covers completed technical secrets from commissioned or joint development. Assess agreements and supplementary determinations for each act. Revenue allocation is excluded. Check the pre-delivery transfer restriction separately first. A grant for the same technical solution ends only the default permission screen.

| Rule | Model | Theorems |
| --- | --- | --- |
| Delivery restriction specific to transfers to third parties by the commissioned developer | `deliveryBar` | `prior_delivery_bar`, `delivery_pending`, `use_independent`, `other_actors` |
| Absent that restriction, check agreements and Art. 510 first. Check patent status for the default only if terms remain undetermined | `assess` | `terms_priority`, `default_iff`, `patent_boundary`, `transfer_example` |

## Technical consulting and services, new results and costs (`CnLaw/Semantics/CivilCommercial/Contracts/ConsultingOutcome.lean`)

[Civil Code Arts. 885–886](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. Covers new technical results during performance and expenses necessary for the provider’s normal work. Establish authorship, inputs and applicable terms externally. Amounts use fen.

| Rule | Model | Theorems |
| --- | --- | --- |
| Apply ownership terms first. Distinguish provider use of client data and working conditions from client use of provider work product | `ownership` | `terms_priority`, `provider_iff`, `client_iff`, `joint_separate`, `missing_evidence` |
| Absent or unclear cost terms put normal expenses on the provider. Unknown evidence requires review. Costs and ownership are independent | `costs`, `assess` | `normal_costs`, `normality_boundary`, `cost_terms_independent`, `creator_independent`, `consulting_example` |
