---

## Civil Code Article 926: Disclosure, Intervention, Election and Defenses under Mandate Contracts

Module: [MandateDisclosure.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/MandateDisclosure.lean).

Sources: [Official Civil Code published by the SPC Intellectual Property Court](https://ipc.court.gov.cn/zh-cn/news/view-371.html) and [repository corpus, Article 926](../../../../corpus/civil_code_contracts.md#L1547-L1551). Adopted on 28 May 2020 and effective from 1 January 2021. All three paragraphs were checked against the repository corpus. This module verifies rules rather than identifying legislative defects.

### Statutory Rules and Factual Preconditions

The mandate relationship and conclusion of the relevant contract are assumed to have been established.

- Paragraph 1: Where an agent contracts in its own name and the third party is unaware of the agency relationship at conclusion, nonperformance toward the principal caused by the third party triggers the duty to disclose the third party to the principal. The principal may consequently exercise the agent's rights against the third party, subject to the statutory refusal-to-contract exception.
- Paragraph 2: Nonperformance toward the third party caused by the principal triggers the duty to disclose the principal to the third party. The third party may consequently elect either the agent or the principal as its counterparty, but may not change that election.
- Paragraph 3: Upon actual intervention by the principal, the third party may assert against the principal its defenses against the agent. Where the third party elects the principal, the principal may assert its defenses against the agent and the agent's defenses against the third party.

`Evidence` distinguishes `established`, `refuted`, `missing`, `conflict`, and `requiresAssessment`.

`Case` separately records contracting in one's own name, lack of awareness of the agency relationship at conclusion, nonperformance and its cause in each direction, actual disclosure to the appropriate recipient, and the refusal-to-contract exception.

`wouldRefuseIfKnown` means that the third party would not have concluded the contract had it known the identity of that principal at conclusion. Subsequent dissatisfaction is insufficient. Missing evidence does not establish that the exception is absent, and the model creates no reverse burden of proof.

### Theorem-by-Theorem Mapping

| Provision and verification purpose | Universal theorem and precise conclusion |
|---|---|
| Evidence conjunction | `both_established_iff`: A conjunction is established if and only if both propositions are established. |
| Established blocker | `both_refuted_right`: A refuted second proposition makes the conjunction refuted. |
| Established prerequisite | `both_established_left`: An established first proposition preserves the second proposition's status. |
| Negated proposition | `flip_established_iff`: The negated proposition is established if and only if the original proposition is refuted. |
| Unresolved evidence | `flip_preserves_unresolved`: Negation preserves missing, conflicting, and assessment-pending evidence. |
| Shared contextual prerequisites | `common_scope_iff`: The common scope is established if and only if contracting in one's own name and lack of awareness of the agency relationship at conclusion are both established. |
| Paragraph 1 disclosure duty | `duty_to_principal_iff`: The duty to disclose the third party to the principal is established if and only if own-name contracting, lack of awareness at conclusion, nonperformance toward the principal, and causation by the third party are established. |
| Paragraph 2 disclosure duty | `duty_to_third_iff`: The duty to disclose the principal to the third party is established if and only if both common prerequisites, nonperformance toward the third party, and causation by the principal are established. |
| Paragraph 1 intervention entitlement | `intervention_right_iff`: Intervention entitlement is established if and only if the disclosure duty and actual disclosure of the third party to the principal are established and the refusal-to-contract exception is refuted. |
| Paragraph 2 election entitlement | `choice_right_iff`: Election entitlement is established if and only if the disclosure duty and actual disclosure of the principal to the third party are established. |
| Scope boundary | `scope_unconfirmed_no_duties`: If the common scope is not established, neither disclosure duty is established. |
| Duty versus performance | `duties_independent_of_disclosures_and_exception`: Arbitrary changes to both actual disclosure statuses and the refusal exception leave both disclosure duties unchanged. |
| Independent routes | `intervention_independent_of_second_route`: Arbitrary changes to nonperformance toward the third party, causation by the principal, and disclosure to the third party leave intervention entitlement unchanged. |
| Independent routes | `choice_independent_of_first_route`: Arbitrary changes to nonperformance toward the principal, causation by the third party, disclosure to the principal, and the refusal exception leave election entitlement unchanged. |
| Paragraph 1 exception | `refusal_blocks_intervention`: An established refusal-to-contract exception makes intervention entitlement refuted. |
| Missing paragraph 1 disclosure | `missing_third_disclosure_pending`: An established disclosure duty and refuted exception, together with missing evidence of actual disclosure of the third party, produce missing intervention entitlement. |
| Missing exception evidence | `missing_refusal_evidence_pending`: Established disclosure duty and actual disclosure, together with missing exception evidence, produce missing intervention entitlement. |
| Missing paragraph 2 disclosure | `missing_principal_disclosure_pending`: An established disclosure duty and missing evidence of actual disclosure of the principal produce missing election entitlement. |
| Initial election | `first_selection_iff`: With no previous election established as a fact, a successful initial election storing either requested counterparty occurs if and only if election entitlement is established. |
| Same election | `same_selection_unchanged`: Re-electing the same counterparty after an effective election preserves the existing state. |
| Prohibited change | `change_selection_forbidden`: Attempting to elect a different counterparty after an effective election is prohibited and preserves the original counterparty, regardless of the newly supplied entitlement status. |
| Sequential election | `first_selection_then_locked`: After a successful initial election with established entitlement, an attempt to elect the other counterparty preserves the initial election and reports a prohibited change. |
| Refuted entitlement | `refuted_choice_unavailable`: Refuted election entitlement with no previous election produces no initial election. |
| Unresolved entitlement | `unresolved_choice_right_pending`: Missing, conflicting, or assessment-pending entitlement preserves the no-election state and reports the respective unresolved reason. |
| Unresolved election history | `unresolved_selection_history_preserved`: Missing, conflicting, or assessment-pending election history prevents a new election from being automatically established, regardless of entitlement or requested counterparty. |
| Actual election of principal | `chosen_principal_iff`: Election of the principal is established if and only if the state records an actual effective election of the principal. |
| Paragraph 3, first sentence | `third_defense_iff`: The third party's source of defenses against the agent is established if and only if intervention entitlement and actual exercise are both established. |
| No actual intervention | `no_actual_exercise_no_third_defense`: Refuted actual exercise makes that defense route refuted. |
| Missing actual intervention | `missing_actual_exercise_pending`: Established intervention entitlement and missing evidence of actual exercise produce a missing defense-route status. |
| Paragraph 3, second sentence | `principal_defenses_iff`: Each of the principal's two defense sources—its defenses against the agent and the agent's defenses against the third party—is established if and only if the third party has effectively elected the principal. |
| Principal not elected | `no_principal_selection_no_principal_defenses`: Neither of those two defense sources is established; both are refuted when no election has occurred or the agent has effectively been elected. |
| Missing election evidence | `missing_selection_defenses_pending`: Missing election history produces missing statuses for both of the principal's defense sources. |
| Independent defense routes | `third_defense_independent_of_selection`: Arbitrary changes to paragraph 2 election history leave the third party's intervention-related defense route unchanged. |
| Independent defense routes | `principal_defenses_independent_of_intervention`: Holding effective election history fixed, arbitrary changes to case inputs and actual exercise leave both of the principal's defense sources unchanged. |

### Acceptance Cases

| Scenario | Expected model result |
|---|---|
| Paragraph 1 facts established and exception refuted | Disclosure duty and intervention entitlement established; no automatic paragraph 2 election entitlement |
| Refusal-to-contract exception established | Intervention blocked; disclosure duty preserved |
| Actual disclosure refuted or missing | Intervention entitlement respectively refuted or missing |
| Nonperformance toward principal but third-party causation refuted | Paragraph 1 disclosure duty refuted |
| Third-party causation missing, conflicting, or requiring assessment | Each unresolved status preserved |
| Paragraph 2 facts established, paragraph 1 exception missing | Election entitlement established |
| Causation by principal refuted | Paragraph 2 disclosure duty refuted |
| Established duty but missing actual disclosure of principal | Election entitlement missing |
| Other-name contracting or established awareness at conclusion | Relevant route blocked |
| Lack of awareness at conclusion missing, other route facts established | Relevant entitlement missing |
| Agent elected first, then principal, or vice versa | Both changes prohibited; original election preserved |
| Intervention entitlement established but not exercised | Third party's corresponding defense source not established |
| Established entitlement and actual intervention | Third party's defenses against the agent available as a source |
| Principal effectively elected | Both of the principal's statutory defense sources available |
| Election history missing | No automatic initial election; both principal defense sources remain unresolved |

### Interpretive and Modeling Boundaries

Paragraph 2 does not repeat paragraph 1's own-name contracting and lack-of-awareness prerequisites. This model carries them forward as contextual requirements of the same undisclosed-agency setting. This is an explicit interpretive scope, not a claim that paragraph 2 independently states those requirements or that alternative interpretations have been adjudicated.

The paragraph 1 refusal-to-contract exception limits intervention entitlement in this model. It neither extinguishes the disclosure duty nor extends to paragraph 2. Actual disclosure is a conservative verification condition for the statutory consequential route. Whether knowledge acquired through another channel produces equivalent legal effects remains outside the model.

`Selection.chosen` represents an externally verified effective initial election or the state produced by `select` after election entitlement is established. It does not represent mere intention, a proposed counterparty, or an unverified litigation request. Missing current entitlement evidence does not automatically undo a previously verified effective election. Cross-temporal consistency of historical and current inputs requires external verification. Invalidity or rescission of an election is outside the model.

Actual exercise under paragraph 1 must be established separately from entitlement. The paragraph 3 outputs identify permitted sources of defenses, not the existence, substantive merits, or universal effectiveness of particular defenses. Other legal grounds for defenses are not excluded.

Evidence conjunction prioritizes an established negative condition, then conflict, missing evidence, and pending assessment. A definite blocker may produce a refuted conclusion without altering unresolved original inputs. This computational convention is not a statutory rule of evidentiary priority.

The model does not implement Article 925 direct binding, apparent authority, ratification, contract formation or validity, substantive entitlement to underlying claims, damages, or liability amounts. It prescribes no particular disclosure form, period, or method of election.
