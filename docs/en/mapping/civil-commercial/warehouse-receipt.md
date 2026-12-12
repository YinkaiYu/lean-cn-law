## Warehouse acceptance, documents and transfer of withdrawal rights

[PRC Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html),
adopted on 28 May 2020 and effective from 1 January 2021,
[Articles 907–911](../../../../corpus/civil_code_contracts.md#L1491-L1515)
govern the [warehouse receipt model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/WarehouseReceipt.lean).

Namespace: `CnLaw.Semantics.WarehouseReceipt`.

### Assumptions and scope

The model assumes a warehousing relationship and established,
consistent facts. False means established absence, not missing
evidence. Unknown or conflicting facts require separate assessment.

Article 907 distinguishes inbound acceptance inspection, notice
of discrepancies discovered during inspection, and compensation
for discrepancies in kind, quantity or quality arising after
acceptance. Timeliness is externally determined without a fixed
deadline. The notice recipient is the depositor. Giving timely
notice does not necessarily discharge compensation liability.
Quantum, other defenses and Article 912 deterioration or damage
notifications are outside scope.

Article 908 permits warehouse receipts, inbound slips and other
qualifying documents. It does not require every document type
to be issued simultaneously. Article 909 requires the keeper's
signature or seal, not necessarily both.

The eight groups of particulars are checked individually.
A group is complete only if all applicable particulars are present:

| Item | Particulars |
| --- | --- |
| (1) | Depositor's personal or entity name and domicile |
| (2) | Kind, quantity, quality, packaging, package count and markings |
| (3) | Wastage standard |
| (4) | Storage location |
| (5) | Storage period |
| (6) | Warehousing fee |
| (7) | If insured: insured amount, insurance period and insurer's name |
| (8) | Issuer, place and date of issuance |

Missing particulars and authentication are assessed separately.
An omission does not automatically invalidate a warehouse receipt.

Article 910 identifies warehouse receipts as withdrawal documents
and specifies conditions for transferring withdrawal rights.
The depositor or receipt holder must endorse the receipt, with
the keeper's signature or seal authenticating the transfer.
Authentication at issuance does not automatically authenticate
a subsequent transfer. Meeting these conditions establishes
neither completed transfer nor transfer of ownership.

Article 911 treats inspection and sampling requests separately.
The depositor need not additionally hold a warehouse receipt.
An ineligible third party lacks both statutory standing and
authorization.

### Theorem mapping

| Theorem | Preconditions and conclusions |
| --- | --- |
| `articles_live` | Generated article-level statuses for Articles 907–911 are all in force. |
| `duty_rules` | For arbitrary trigger and performance facts, non-triggering is equivalent to an absent trigger; fulfillment to triggering with performance; breach to triggering without performance. |
| `acceptance_breach_iff` | Article 907, sentence 1: acceptance duty is breached iff goods were delivered and acceptance inspection was not performed as agreed. |
| `notice_trigger_iff` | Article 907, sentence 2: notice duty is triggered iff goods were delivered and a discrepancy was discovered during acceptance inspection. |
| `notice_breach_iff` | Notice duty is breached iff delivery and discovery during acceptance inspection occurred and timely notice to the depositor was not given. |
| `notice_fulfilled_iff` | Notice duty is fulfilled iff delivery and discovery during acceptance inspection occurred and timely notice was given to the depositor. |
| `compensation_iff` | Article 907, sentence 3: modeled compensation liability arises iff acceptance was completed and at least one post-acceptance discrepancy in kind, quantity or quality arose. |
| `voucher_rules` | Article 908: no delivery iff the document duty is not triggered; delivery with a qualifying document issued iff fulfilled; delivery without such a document iff breached. |
| `mark_iff` | Authentication under Articles 909 and 910 is satisfied iff the keeper signs or seals. |
| `required_field_iff` | Article 909: a group of particulars is required iff it is not the insurance group or the goods are insured. |
| `missing_field_iff` | A statutory omission exists for a group iff the group is required and its particulars are incomplete. |
| `missing_list_iff` | A group appears in the omissions list iff it constitutes a statutory omission. |
| `uninsured_omission` | If the goods are uninsured, the insurance group is never listed as missing, regardless of its recorded particulars. |
| `insured_omission_iff` | If the goods are insured, the insurance group appears in the omissions list iff its particulars are incomplete. |
| `receipt_evidence_iff` | Article 910, sentence 1: a document qualifies under this sentence iff it is a warehouse receipt; other statutory documentary grounds remain possible. |
| `transfer_iff` | Article 910, sentence 2: the stated withdrawal-right transfer conditions are met iff there is a warehouse receipt, the party is the depositor or receipt holder, endorsement occurred, and the keeper signed or sealed the transfer. |
| `inspection_iff` | Article 911: the keeper must consent to inspection iff the depositor or receipt holder requests inspection, including a combined request for inspection and sampling. |
| `sampling_iff` | Article 911: the keeper must consent to sampling iff the depositor or receipt holder requests sampling, including a combined request for inspection and sampling. |

### Boundary examples

The source includes non-delivery, non-compliant acceptance,
untimely notice, timely notice alongside compensation liability,
incomplete acceptance, each discrepancy category and no discrepancy;
three document categories and non-issuance; alternative authentication
methods, conditional insurance particulars and ordinary omissions;
both eligible transfer parties, absent endorsement, absent
authentication, third parties and non-receipt documents; independent
omission and transfer-condition assessments; inspection, sampling,
combined requests and absence of an eligible request.

The model does not determine ultimate receipt validity, actual
withdrawal, ownership, competing third-party rights or compensation
quantum. Failure to satisfy one modeled statutory rule does not
exclude other legal grounds.
