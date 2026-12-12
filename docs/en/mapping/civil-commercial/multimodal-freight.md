## Multimodal carriage: whole-journey obligations, documents and compensation

[PRC Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html),
adopted on 28 May 2020 and effective from 1 January 2021,
[Articles 838–842](../../../../corpus/civil_code_contracts.md#L1275-L1283)
govern the [multimodal carriage model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/MultimodalFreight.lean).

Additional official source:
[Ministry of Industry and Information Technology](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html).

Namespace: `CnLaw.Semantics.MultimodalFreight`.
Generated statutory module:
`CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004`.
Baseline: `332ed8862de76cb34043000ea71645a4da2d3190`.

### Factual prerequisites and scope

The classification of the contract, the identity of the multimodal
transport operator, the actual transport modes and the relevant
segments are established externally.

The number of carriers does not determine whether carriage is multimodal.

`Fact.yes`, `Fact.no` and `Fact.pending` represent established,
negated and unresolved facts. Conflicting evidence must be addressed
before evaluation. The model does not authenticate evidence or
validate its overall consistency.

`Location.undeterminable` means that the affected segment cannot
be established after investigation. It differs from
`Location.pending`, where the investigation remains incomplete.

The consignor's liability to the operator and the governing law
for cargo damage or loss are separate inquiries.

### Articles 838–839: whole-journey rights and obligations

Whether the operator performs carriage directly or organizes its
performance, it retains carrier rights and obligations throughout
the journey. Internal arrangements concerning segment responsibilities
do not diminish those obligations.
The multimodal transport operator may agree with the participating carriers of the respective segments on their mutual responsibilities for carriage on those segments.

`journey` records the performance method, whole-journey rights and
obligations, and the existence of an internal agreement.

A performance method does not establish completed performance.
An existing agreement is not necessarily legally effective.

| Theorem | Statutory basis and proven result |
| --- | --- |
| `journey_whole` | Art. 838: whole-journey carrier rights and obligations remain present for either performance method and either agreement status. |
| `journey_method` | Art. 838: the specified direct or organized performance method is preserved. |
| `journey_internal_independent` | Art. 839: changing the internal agreement status leaves whole-journey rights, obligations and the specified method unchanged. |
| `journey_agreement` | Art. 839: internal allocation is permitted and the existence of an agreement is recorded independently. |

### Article 840: issuance and negotiability

The issuance duty is triggered when the operator receives goods
delivered by the consignor. The document type is checked against
the consignor's established request.

`requestedKind = none` means that no document-type request has
been established. It neither creates a default document type
nor removes the issuance duty.

| Theorem | Statutory basis and proven result |
| --- | --- |
| `document_receipt_trigger` | Art. 840, first sentence: confirmed non-receipt leaves the duty untriggered; unresolved receipt remains pending. |
| `document_due` | Art. 840, first sentence: confirmed receipt with non-issuance triggers the duty; unresolved issuance remains pending. |
| `document_matches` | Art. 840, second sentence: either document type can satisfy the corresponding request. |
| `document_mismatch` | Art. 840, second sentence: a difference between the requested and actual types is expressly recorded. |
| `document_no_request` | Art. 840, second sentence: without an established request, the actual type is preserved without declaring compliance or mismatch. |

### Article 841: consignor fault and document transfer

The model separately examines the consignor's fault at consignment,
the causal connection and actual loss suffered by the operator.

Liability under Article 841 is established when all three
conditions are confirmed.

A negated necessary condition defeats this particular basis
of liability. Otherwise, unresolved conditions produce a pending
assessment. Transfer of the document does not alter these results.

| Theorem | Statutory basis and proven result |
| --- | --- |
| `consignor_owed_iff` | Art. 841: liability is established exactly when fault, causation and actual loss are all confirmed. |
| `consignor_negative_iff` | Art. 841: liability under this article is not established exactly when at least one necessary condition is negated. |
| `consignor_pending_iff` | Art. 841: the result is pending exactly when no necessary condition is negated and at least one remains unresolved. |
| `consignor_transfer_independent` | Art. 841: document transfer does not change the result for any combination of the modeled facts. |
| `transferred_still_liable` | Art. 841: a consignor satisfying all three conditions remains liable after transferring the document. |

### Article 842: location of cargo harm and governing law

For established cargo damage or loss:

- A located segment directs both compensation liability and
  liability limits to the laws governing its transport mode.
- A segment that cannot be determined directs the inquiry to
  Chapter XIX of the Civil Code.
- An incomplete investigation leaves the applicable-law inquiry
  pending rather than prematurely selecting Chapter XIX.

| Theorem | Statutory basis and proven result |
| --- | --- |
| `located_damage_loss` | Art. 842, first clause: both damage and loss preserve the identified segment and direct the inquiry to the corresponding law. |
| `undeterminable_damage_loss` | Art. 842, second clause: damage or loss on an undeterminable segment follows the Chapter XIX route. |
| `pending_location_damage_loss` | Art. 842: an unresolved investigation does not establish that the segment is undeterminable. |
| `chapter19_iff` | Art. 842, second clause: the Chapter XIX routing result occurs exactly when cargo damage or loss is established and the segment is undeterminable. |
| `no_harm_or_pending` | Art. 842: absent or unresolved cargo harm does not trigger the selection of compensation law. |

### Unified entry point and composition

| Theorem | Statutory basis and proven result |
| --- | --- |
| `articles_live` | Arts. 838–842: generated provisions are marked in force. This does not replace independent verification of official legislation. |
| `assess_in_scope` | Arts. 838–842: an established multimodal classification enables the unified assessment. |
| `assess_outside_iff` | Art. 834 versus Arts. 838–842: single-mode through carriage and other contracts are outside this model. |
| `assess_scope_pending` | Arts. 838–842: unresolved contract classification remains pending. |
| `evaluate_internal_independent` | Arts. 839 and 842: changing the internal agreement status changes neither whole-journey obligations nor the cargo applicable-law route. |
| `evaluate_transfer_independent` | Art. 841: document transfer does not alter the consignor assessment within the unified evaluation. |
| `evaluate_location_preserves_obligations` | Arts. 838 and 842: changing the segment-location status does not alter whole-journey carrier rights and obligations. |

### Examples and boundaries

Consider multimodal rail and sea carriage. The operator organizes
performance and has an internal responsibility agreement.
It receives the goods and issues the requested negotiable document.

The consignor's fault causes actual loss to the operator, and the
consignor has transferred the document. Cargo damage is located
on the sea segment.

The unified entry point independently preserves:

- Whole-journey carrier rights and obligations.
- Compliance with the established document-type request.
- Consignor liability under Article 841.
- The applicable-law route for the sea segment.

Negative and boundary examples cover non-receipt, unresolved
issuance, mismatches in both document-type directions, absent fault,
absent causation, absent loss, unresolved liability conditions,
undeterminable and pending segment locations, absent cargo harm
and excluded single-mode through carriage.

### Exclusions

The model does not calculate compensation or liability limits
under segment-specific legislation, determine exemptions under
such legislation, resolve internal recourse, validate internal
agreements, establish the validity or proprietary effects of
document transfer, or allocate mixed causes and multi-segment harm.

`segmentLaw` and `chapter19` are applicable-law routing results,
not final determinations that compensation must be paid.

Single-mode through carriage is covered separately by
[ThroughFreight](through-freight.md).
Article 834 joint and several liability is not imported into
this multimodal carriage model.
