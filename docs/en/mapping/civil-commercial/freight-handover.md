---

## Freight handover: variation, collection, retention and deposit

### Legal sources and model

[PRC Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html),
adopted on 28 May 2020 and effective from 1 January 2021:
[Articles 829 and 830](../../../../corpus/civil_code_contracts.md#L1255-L1257)
and [Articles 836 and 837](../../../../corpus/civil_code_contracts.md#L1269-L1271).

Model: [FreightHandover.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/FreightHandover.lean).

Namespace: `CnLaw.Semantics.FreightHandover`.

Unlike the [single-mode through carriage model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/ThroughFreight.lean),
this model does not determine cargo damage or loss liability
or recovery of freight.

### Factual premises

The carriage relationship and relevant parties are assumed
established. Each rule receives independently assessed facts.
One legal consequence does not establish another factual premise.

`Fact.pending` covers missing evidence and unresolved conflicts.
A negative finding requires an established negative fact.

Amounts are natural numbers in RMB fen.
`none` denotes an unestablished amount, while `some 0`
denotes an established zero amount.
Applicable time limits and their commencement are determined
externally; no uniform number of days is imposed.

### Article 829: pre-delivery requests and compensation

Before delivery to the consignee, the consignor may request
suspension of carriage, return of the goods, a change of destination,
or delivery to another consignee.
Arrival and delivery are distinct events.

Compensation covers only the carrier's loss caused by that request.
Causation and quantum require external assessment.
Unrelated losses are excluded.
An eligible request does not establish its actual execution.

| Theorem | Premises and conclusion |
| --- | --- |
| `four_requests` | Each of the four requests is subject to the pre-delivery condition at the time of the request. |
| `after_delivery` | A request made after delivery fails that temporal condition. |
| `no_request` | No request means this rule is not triggered. |
| `request_pending` | The request assessment remains pending when a request has been made but delivery status is unresolved, or when non-delivery is established but the request itself remains unresolved. |
| `compensation_exact` | For a qualifying pre-delivery request, compensation equals the established request-caused loss, including zero. |
| `unrelated_loss_irrelevant` | Changing unrelated losses cannot change compensation under this rule. |
| `compensation_missing` | An unestablished request-caused loss amount is not treated as zero. |
| `compensation_after_delivery` | A post-delivery request does not trigger this compensation route. |

### Article 830: notice, collection and overdue charges

After arrival, a carrier who knows the consignee must give timely
notice. The consignee's duty of timely collection is assessed
separately.

Collection timing must be established with reference to the
particular consignee, relevant notice and collection conditions.
Late notice does not automatically establish late collection.
Timely performance, a deadline not yet reached, overdue performance
and unresolved timing are distinguished.
Overdue performance includes continued non-performance after
expiry of the applicable deadline.

| Theorem | Premises and conclusion |
| --- | --- |
| `notice_overdue_iff` | Notice is overdue exactly when the goods have arrived, the carrier knows the consignee and the applicable notice deadline has been breached. |
| `notice_unknown_consignee` | Established lack of carrier knowledge does not trigger this notice route. |
| `notice_knowledge_pending` | After arrival, unresolved carrier knowledge leaves the notice assessment pending. |
| `pickup_overdue_iff` | Collection is overdue exactly when the goods have arrived and the applicable collection deadline has been breached. |
| `before_arrival` | Before arrival, these notice, collection and overdue-charge routes are not triggered. |
| `late_fee_exact` | Established overdue collection after arrival gives rise to the assessed storage and other applicable charges. |
| `late_fee_missing` | Established lateness with unestablished charges leaves the amount pending. |
| `no_late_fee` | Timely collection or a deadline not yet reached does not trigger overdue charges under this article. |
| `pickup_pending` | When the goods have arrived and collection timing remains unresolved, the overdue-charge assessment remains pending. |
| `arrival_pending` | Unresolved arrival leaves collection and charge assessments pending. |

### Article 836: basis for retention of corresponding goods

The debtor must be the consignor or consignee.
Qualifying charges comprise freight, storage and other charges
externally established as falling within this article.
The input is the outstanding balance already due, not the original
invoice amount.

Only goods corresponding to the unpaid charges are considered.
A different agreement refers the matter to that agreement;
neither permission nor prohibition is inferred automatically.

| Theorem | Premises and conclusion |
| --- | --- |
| `debtor_yes_iff` | The qualifying debtor is exactly the consignor or consignee. |
| `fee_kind_yes_iff` | Qualifying charges are freight, storage or established other applicable charges. |
| `unpaid_yes_iff` | An established unpaid balance must be positive in integer fen. |
| `debt_gate_yes` | The qualifying debtor, charge category, positive outstanding balance and correspondence of goods must all be established. |
| `lien_iff` | These conditions and absence of a different agreement are necessary and sufficient for the default statutory basis under this article. |
| `paid_no_lien` | A zero outstanding balance excludes this non-payment basis. |
| `unrelated_goods_no_lien` | Non-corresponding goods are excluded from this retention basis. |
| `agreement_controls` | With the debt conditions established, a different agreement requires separate assessment; unresolved agreement status remains pending. |
| `debt_pending` | An unresolved combined debt and correspondence assessment leaves the retention basis pending. |

The model does not establish every requirement for a lien,
priority, proportionality of retained goods, enforcement or sale.
Other legal grounds are outside this inquiry.

### Article 837: special conditions for statutory deposit

The carrier is assumed still to hold goods available for delivery.
Either an established unidentified consignee or refusal to accept
without a justified reason satisfies the special condition.

Unresolved evidence about identity is not an established finding
that the consignee is unidentified.
Lack of carrier knowledge does not automatically establish that
the consignee is unidentified.
Overdue collection, refusal and justification are separate facts.

| Theorem | Premises and conclusion |
| --- | --- |
| `deposit_yes_iff` | The special condition holds exactly when the consignee is unidentified or refuses acceptance without justification. |
| `deposit_no_iff` | An identified consignee with no refusal or a justified refusal does not satisfy this special condition. |
| `deposit_pending_identity` | Unresolved identity with no refusal leaves the assessment pending. |
| `deposit_pending_reason` | An identified consignee with unresolved refusal or justification leaves the assessment pending. |
| `delay_not_refusal` | Mere lateness may trigger charges but does not constitute unjustified refusal. |

### Shared proofs and examples

`articles_live` anchors the effective status of all four
generated statutory provisions.

`Fact.both_yes` establishes that conjunction succeeds exactly
when both premises are established.
`Fact.both_no_left` and `Fact.both_no_right` establish that an
established negative necessary premise defeats the conjunction.
Other unresolved cases remain pending.

Examples cover all four requests, pre- and post-delivery states,
RMB 800 of request-caused loss and RMB 200 of unrelated loss,
established zero and missing amounts, notice status,
RMB 50 of overdue charges, a one-fen outstanding balance,
payment, unrelated goods, different agreements and both
special deposit grounds.

### Limits

Articles 831–835, including inspection, cargo liability and
valuation, through-carriage liability and freight following
force-majeure loss, are outside this model.

The complete legal regimes of retention and statutory deposit
are not established. Satisfaction of a special deposit condition
does not establish completed deposit, transfer of ownership
or discharge of obligations.

The theorems establish conditional conclusions within the
specified factual model, not factual findings or final
adjudication in individual disputes.
