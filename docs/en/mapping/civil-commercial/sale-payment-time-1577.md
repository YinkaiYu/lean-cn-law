### Civil Code Article 628: payment time and actual receipt in a sale (#1577)

The [official text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) was checked verbatim against the [contracts corpus](../../../../corpus/civil_code_contracts.md#L637). This is the text effective from 1 January 2021 under Article 1260. Article 628 requires payment at the agreed time. If the time is absent or unclear and still cannot be determined under Article 510, payment is simultaneous with receipt of the goods or documents for taking delivery of them. This paragraph is an explanatory translation, not an official English quotation.

The model is [`SalePaymentTime.lean`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/SalePaymentTime.lean), namespace `CnLaw.Semantics.SalePaymentTime`. It checks the payment time for one price obligation already established to fall within Article 628. A `Nat` time is an exactly ordered instant on a common scale. The numbers 19, 20 and 21 are not statutory day counts, and distinct instants within one day are not collapsed.

`Evidence (Option Nat)` distinguishes a verified time (`known (some t)`), a completed inquiry that cannot determine a time (`known none`), missing evidence, conflicting evidence, and a pending external assessment. At the agreement stage, `known none` means the absence or lack of clarity of an agreement has been established. At the Article 510 stage it requires completion of the [Article 510](../../../../corpus/civil_code_contracts.md#L209) inquiry: a supplementary agreement and, if none can be reached, relevant contractual provisions or trade usage. An unperformed inquiry cannot be entered as `known none`.

| Statutory requirement or boundary | Executable interface | Universal theorems and witnesses |
|---|---|---|
| Agreed time takes priority over all lower-stage facts | `resolveTime`, `atTime` | `art628_agreement_priority` |
| Use the time established under Article 510 when agreement cannot determine it | `resolveTime` | `art628_article510_priority` |
| Actual-receipt fallback requires both prior inquiries to be completed without a time | `Decision.stage` | `art628_default_requires_both_checks` |
| Missing, conflicting or assessment-pending higher-stage evidence blocks fallback | `Evidence`, `Status` | `art628_agreement_unresolved_stops`, `art628_article510_unresolved_stops` |
| Either actual receipt of goods or delivery documents suffices | `receiptStatus`, `eitherReceipt` | `receiptStatus_reached_iff`, `eitherReceipt_reached_iff`, `art628_either_actual_receipt_suffices` |
| Verified nonreceipt, missing evidence, conflict and pending assessment remain distinct | `defaultReceipt` | `eitherReceipt_notReached_iff`, `eitherReceipt_unresolved_states`, `art628_receipt_absence_and_unresolved` |
| Dispatch does not substitute for actual receipt | `goodsDispatched`, `documentsDispatched` | `art628_dispatch_is_not_receipt` |
| Complete characterization of reaching the payment time; equality and subsequent instants are included | `resolveTime` | `art628_reached_iff`, `atTime_reached_iff`, `atTime_notReached_iff`, `art628_exact_boundary`, `art628_reached_persists` |
| Integer-fen price evidence is preserved; unknown does not become zero | `assess`, `Assessment.priceFen` | `art628_price_evidence_preserved`, `art628_price_does_not_determine_time`, `art628_zero_one_and_unknown_price` |
| All three normal paths have satisfiable witnesses for arbitrary times and amounts | `receivedGoods` | `art628_nonempty_default`, `art628_nonempty_priority_paths` |

For receipt records, `known none` means nonreceipt through the evaluated instant has been verified for that route. `known (some t)` records actual receipt at t and may be used for a retrospective query before t. An established receipt by either route at or before the evaluated instant suffices; an unresolved alternative route does not negate that sufficient evidence. Without a sufficient receipt witness, conflict takes reporting priority over pending assessment, then missing evidence. A definite not-reached result requires both routes to establish nonreceipt by that instant. An evidential conflict is not a legislative contradiction.

#### Acceptance examples and limits

The fixed illustrative price is CNY 800.00 (80,000 fen). `art628_acceptance_priority_and_receipt` and `art628_acceptance_unresolved` check:

| Input and evaluation instant | Result |
|---|---|
| Both prior inquiries completed without a time; goods received at 20; evaluate at 19 / 20 / 21 | Not reached / reached / reached |
| Agreement fixes 30, Article 510 candidate is 25, goods received at 20; evaluate at 20 | Agreed time not reached |
| Agreement fixes 30, goods received only at 40; evaluate at 30 | Agreed time reached |
| No determinate agreement; Article 510 fixes 25; evaluate at 20 / 25 | Article 510 time not reached / reached |
| Goods not yet received; documents for taking delivery actually received at 20; evaluate at 20 | Receipt fallback reached |
| Both routes have dispatch information only; both receipts lack evidence | Missing evidence; neither reached nor not reached is inferred |
| Both routes verified not received, even if dispatched | Receipt fallback not reached |
| Goods received at 20, document receipt unknown; evaluate at 19 / 20 | Missing evidence / reached |
| Whether agreement determines the time, or the Article 510 result, remains unknown despite receipt | Missing evidence at the relevant higher stage |
| Necessary agreement or receipt material conflicts / requires assessment | Conflicting evidence / pending assessment |
| Payment time reached but price evidence missing | Time reached, price still unknown |

Validity of the agreement, the recipient and legal character of receipt, qualification of delivery documents, contested evidence and trade usage are externally assessed. `needsAssessment` preserves discretionary or classificatory questions without labelling them normative gaps. Zero fen, one fen, missing, conflicting and assessment-pending price evidence have universal specifications. The model calculates no unpaid balance and infers neither payment nor breach from reaching the time. Article 627 payment location, instalments, performance defences, risk transfer and interest are outside this claim. This positive rule check adds no defect or amendment proposal.
