---

## Freight Inspection, Objections and Compensation Valuation

### Sources and module

- Official source: [Civil Code of the People's Republic of China](https://ipc.court.gov.cn/zh-cn/news/view-371.html), adopted on 28 May 2020 and effective from 1 January 2021.
- Provisions: [Articles 831 and 833](../../../../corpus/civil_code_contracts.md), with Article 510 governing supplementary determination.
- Semantic module: [FreightEvidence.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/FreightEvidence.lean).
- Namespace: `CnLaw.Semantics.FreightEvidence`.
- Generated source: `CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004`.
- Related topic: [ThroughFreight](through-freight.md), addressing Articles 832, 834 and 835. This module does not duplicate its liability assessment.

### Factual prerequisites

The model covers inspection upon collection, the evidentiary effect of objections, and valuation of compensation for damaged or lost goods under ordinary freight contracts.

Deadlines, contractual validity, supplementary determinations under Article 510, reasonable periods, applicable special provisions and monetary amounts must be established externally.

`Finding` distinguishes four states:

- `known`: an established value, including zero.
- `unavailable`: confirmed absence of an applicable basis or inability to determine it after the required legal steps.
- `missing`: insufficient evidence.
- `conflict`: conflicting evidence.

Missing evidence does not establish absence and does not authorize fallback.

Deadlines use a common discrete time coordinate with an inclusive endpoint. `now` is the observation time. `raisedAt` records the first qualifying objection. `noneRaised` confirms that no objection has been raised by the observation time.

Transport documents, the objecting party and the relevant quantity or damage issues must have been verified externally.

Amounts are expressed in integer fen. Market-based amounts must reflect established cargo loss and the market price at the destination when delivery occurred or should have occurred. Arbitrary prices from other places or times are excluded.

### Article 831, first and second sentences: inspection deadline

`inspectionDeadline` selects the agreed deadline, the supplementary determination under Article 510, or the established reasonable deadline, in that order.

| Theorem | Prerequisite and conclusion |
| --- | --- |
| `articles_live` | The generated provisions for Articles 831 and 833 are both marked as in force. |
| `agreed_deadline` | An established agreed deadline takes priority. |
| `supplementary_deadline` | An established supplementary deadline applies when the original agreement cannot determine the deadline. |
| `reasonable_deadline` | An established reasonable deadline applies when neither preceding basis can determine it. |
| `deadline_missing_blocks` | Missing evidence at the agreement or relevant supplementary stage blocks fallback. |
| `deadline_conflict_blocks` | Conflicting evidence at the agreement or relevant supplementary stage blocks fallback. |

No fixed statutory duration is assumed. The internal factual application of the supplementary methods under Article 510 is outside the model.

### Article 831, third sentence: evidentiary effect of objections

`deliveryEvidence` distinguishes cases outside the collection scope, pending deadlines, timely objections, prima facie evidence and unresolved evidence.

| Theorem | Prerequisite and conclusion |
| --- | --- |
| `no_pickup` | Without actual collection, the model produces no Article 831 evidentiary conclusion. |
| `timely_objection` | An observed first qualifying objection at or before the deadline is timely. |
| `late_objection` | An observed first qualifying objection after the deadline produces prima facie evidence. |
| `silence_before_expiry` | Confirmed silence at or before the deadline does not yet produce prima facie evidence. |
| `silence_after_expiry` | Confirmed silence after expiry produces prima facie evidence. |
| `silence_prima_facie_iff` | Given collection, an established deadline and confirmed silence, prima facie evidence arises exactly when the observation time exceeds the deadline. |
| `missing_objection_not_silence` | Missing objection evidence cannot be treated as confirmed silence. |
| `future_objection_conflicts` | An objection recorded after the observation time is inconsistent. |

`primaFacie` represents only prima facie evidence of delivery in accordance with the transport documents. It is not a final factual determination, an irrebuttable presumption, forfeiture of rights or exemption from liability.

A timely objection does not itself establish cargo damage or compensation liability.

### Article 833, first and second sentences: valuation basis

`ordinaryAmount` selects the ordinary valuation basis.

`amountBasis` checks applicable special statutory calculation rules before applying the ordinary hierarchy.

| Theorem | Prerequisite and conclusion |
| --- | --- |
| `special_method_controls` | An established applicable special calculation method and amount take priority. |
| `agreed_amount` | An established agreed amount applies when no special calculation rule applies. |
| `supplementary_amount` | An established supplementary amount applies when no special calculation rule applies and the original agreement cannot determine the amount. |
| `destination_market_amount` | The established destination-market amount applies when all three preceding bases are confirmed unavailable. |
| `amount_missing_blocks` | Missing evidence concerning the special, agreed or supplementary basis blocks fallback. |
| `amount_conflict_blocks` | Conflicting evidence concerning the special, agreed or supplementary basis blocks fallback. |

Special provisions must originate from applicable laws or administrative regulations. General industry documents are not automatically treated as special statutory rules.

### Article 833, second sentence: special compensation limits

`assessAmount` retains the calculation basis and special compensation limit separately.

`boundedAmount` performs numerical adjustment only where the applicable special limit has been established as an ordinary numerical upper bound.

| Theorem | Prerequisite and conclusion |
| --- | --- |
| `limit_preserves_basis` | Changing the limit does not change the calculation basis. |
| `basis_preserves_limit` | Selecting a calculation basis preserves the supplied limit. |
| `limit_coexists_with_agreement` | A special limit can coexist with an agreed calculation basis. |
| `limit_coexists_with_market` | A special limit can coexist with destination-market valuation. |
| `limit_coexists_with_special_method` | A special limit can coexist with a special calculation method. |
| `bounded_by_limit` | Given an established amount and numerical upper bound, their minimum exceeds neither value. |
| `no_limit_preserves_amount` | Confirmed absence of an applicable special limit preserves the calculated amount. |
| `missing_limit_blocks_amount` | Missing limit evidence prevents a determinate adjusted amount. |
| `conflicting_limit_blocks_amount` | Conflicting limit evidence produces a conflict result. |

The model does not interpret particular statutory limit units, exceptions, loss-of-limitation conditions or applicability requirements. Those matters must be established externally.

An adjusted valuation is not a determination of final compensation liability.

### Articles 831 and 833: independence

| Theorem | Prerequisite and conclusion |
| --- | --- |
| `evidence_independent_of_amount` | Arbitrary changes to valuation facts and limits leave the evidentiary result unchanged when inspection facts are fixed. |
| `amount_independent_of_evidence` | Arbitrary changes to collection, deadlines, observation times and objections leave the valuation assessment unchanged when monetary facts are fixed. |
| `prima_facie_preserves_amount` | Prima facie evidence does not remove or alter the independent valuation assessment. |

### Executable examples and boundaries

- Agreed deadline 3, supplementary deadline 5 and reasonable deadline 7: select 3.
- When the original agreement cannot determine the deadline, select supplementary deadline 5; when neither preceding basis can determine it, select reasonable deadline 7.
- With deadline 5, confirmed silence at times 4 and 5 produces no prima facie evidence yet; confirmed silence at time 6 does.
- A first objection at time 5 is timely; a first objection at time 6 is late.
- Missing objection evidence is not silence. Future objection records produce a conflict.
- Special valuation of CNY 600, agreed valuation of CNY 800, supplementary valuation of CNY 900 and destination-market valuation of CNY 1,000 illustrate the four priority levels.
- An established zero amount does not trigger fallback.
- Agreed valuation of CNY 800 and a special limit of CNY 500 coexist, producing an adjusted valuation of CNY 500.
- Special valuation of CNY 600 and a special limit of CNY 700 coexist, producing an adjusted valuation of CNY 600.
- Switching between a timely objection and prima facie evidence leaves an otherwise identical valuation assessment unchanged.

### Exclusions

The model does not determine liability, exemptions, causation or the ultimate burden of proof under Article 832, joint liability under Article 834, freight entitlement under Article 835, or segment-specific applicable law under Article 842.

Actual completion of inspection, rebuttal of prima facie evidence, limitation periods, contractual validity and complex calculations under particular special laws remain outside the model.

All monetary outputs are conditional valuations rather than final compensation awards.
