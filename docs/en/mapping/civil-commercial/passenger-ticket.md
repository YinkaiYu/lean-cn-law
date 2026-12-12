## Formation, supplementary fares, lost tickets and changes to passenger carriage

[PRC Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html), adopted on 28 May 2020 and effective from 1 January 2021, [Articles 814–816](../../../../corpus/civil_code_contracts.md#L1209-L1215), govern the [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PassengerTicket.lean), namespace `CnLaw.Semantics.PassengerTicket`.

### Factual premises

Boolean facts concerning formation, valid tickets, travel, real-name ticketing and loss are established. The four supplementary-fare grounds may coexist. Any surcharge must independently satisfy applicable rules. Nonpayment concerns lawfully payable fares, not refusal to pay unlawful charges. Ticket loss does not automatically constitute ticketless travel. The cause of missing the scheduled departure, agreed deadline and actual processing time are assessed separately.

### Theorem mapping

| Article and theorem | Premises and conclusion |
|---|---|
| 814–816 `articles_live` | All three generated provisions are marked in force. |
| 814 `formation_default` | Formation upon ticket issuance holds iff the ticket has been issued and neither a different agreement nor a different trade usage applies. |
| 814 `formation_exception` | Regardless of issuance, a different agreement or trade usage refers formation to the exceptional rule. |
| 814 `formation_no_issue` | Without issuance or either exception, formation is not established under the issuance rule. |
| 815 para. 1 `ride_compliant` | Compliance holds iff the ticket is valid and the recorded time, service and seat all match. |
| 815 para. 1 `ride_deviation` | Deviation holds iff the ticket is valid and at least one of those requirements is not met. |
| 815 para. 1 `ride_outside` | Without a valid ticket, the three-item valid-ticket assessment does not apply. |
| 815 para. 1 `supplement_iff` | Supplementary fare is mandatory iff there is ticketless travel, travel beyond the paid distance, travel in a higher class, or travel on a discounted ticket without eligibility. |
| 815 para. 1 `surcharge_iff` | The model permits a surcharge iff supplementary fare is required and the proposed surcharge conforms to applicable rules. |
| 815 para. 1 `supplement_without_surcharge` | An established supplementary-fare duty remains when the proposed surcharge is not permitted by the rules; that surcharge permission does not arise. |
| 815 para. 1 `refusal_iff` | Permission to refuse carriage under this provision arises iff lawfully payable fare remains unpaid. |
| 815 para. 2 `replacement_iff` | The passenger may request loss reporting and ticket replacement iff the carriage contract uses real-name ticketing and the ticket is lost. |
| 815 para. 2 `loss_charge_iff` | For a lost ticket under a real-name carriage contract, charging the fare again or imposing other unreasonable fees is prohibited. Only these charge categories trigger this prohibition in the model. |
| 815 para. 2 `other_charge_undetermined` | Charges outside those two categories are not determined lawful or unlawful by this paragraph alone. |
| 815 `lost_ticket_alone` | With real-name ticket loss, no supplementary-fare ground and fare paid, replacement may be requested; supplementary fare, surcharge and nonpayment-based refusal are not triggered, regardless of the surcharge-rule input. |
| 815 `lost_overdistance` | With real-name ticket loss and excess distance as the sole supplementary-fare ground, replacement may be requested, supplementary fare is required, surcharge permission depends on applicable rules, and charging the fare again remains prohibited. |
| 816 `timing_within` | Processing no later than the agreed deadline is timely. |
| 816 `timing_late` | Processing after the agreed deadline is late. |
| 816 `deadline_boundary` | Processing exactly at the deadline is timely; one time unit later is late. |
| 816 `timing_unknown` | An undetermined deadline remains pending; a known deadline without an actual processing time yields an unhandled status, not established late processing. |
| 816 `change_duty_iff` | The statutory duty to complete refund or change procedures within the agreed period arises iff the passenger cannot travel at the recorded time for their own reasons. |
| 816 `change_late_iff` | The carrier may retain the fare and no longer owes carriage iff the passenger misses the recorded time for their own reasons and completes the procedures late. |
| 816 `change_carrier_outside` | A carrier-caused missed departure triggers neither the passenger's Article 816 procedural duty nor its late-processing consequences, regardless of timing. |
| 816 `change_timely` | Timely processing following a passenger-caused missed departure does not trigger the late-processing consequences. |
| 816 `change_pending` | An unresolved cause remains pending; where the passenger's own cause is established, an undetermined deadline and unhandled procedures retain their respective statuses. |

### Boundaries

Permission does not impose a duty to exercise it. Prohibition is distinct from permission. Late processing ends the carriage obligation and permits, but does not require, retention of the fare. Timely processing does not establish entitlement to a full refund.

The validity, interaction and formation effects of exceptional agreements and trade usages require separate analysis. Supplementary-fare amounts, surcharge standards and legality of other fees are not calculated. Supplementary fare does not authorize charging previously paid fare again.

Absent actual processing, the model does not presume late processing or determine the consequences of never completing procedures after expiry. Applicable deadline calculations are externally established.

Carrier delay and other disruptions under Article 820 are excluded, as are other grounds for refusing carriage, damages and actual refund outcomes. Negative results indicate that the modeled rule is not triggered, rather than excluding other legal grounds.
