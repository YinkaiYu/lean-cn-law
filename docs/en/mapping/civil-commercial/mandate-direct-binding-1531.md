---

## Civil Code Article 925: contracts made by an agent in the agent's own name (#1531)

Module: [MandateDirectBinding.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/MandateDirectBinding.lean). Sources: the [official Civil Code](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) and [corpus Article 925](../../../../corpus/civil_code_contracts.md#L1545), adopted on 28 May 2020 and effective from 1 January 2021. Apart from layout whitespace after the article number, the Chinese text and punctuation match exactly. SHA-256 of the UTF-8 article, including its Chinese number, one separating space and no final newline: `1ed5059e81779b3f63c6f29b95ebdc97e52acd545fd2cf4de9f06d8fee768e74`. This is rule verification, with no legislative-defect finding or amendment proposal.

**Working translation, not authoritative statutory text:** Where an agent concludes a contract with a third party in the agent's own name and within the principal's authorization, and the third party knows of the agency relationship when concluding the contract, the contract directly binds the principal and the third party, except where definite evidence establishes that the contract binds only the agent and the third party.

The mandate relationship and conclusion of the relevant contract are established scope assumptions. This model checks only the parties bound under Article 925; it does not determine contract formation or validity. The five `Evidence` values are `established`, `refuted`, `missing`, `conflict`, and `requiresAssessment`: an established proposition, a refuted proposition, missing material, conflicting factual assessments, and material whose evidentiary weight or legal evaluation awaits human assessment. These categories are kept distinct.

| Statutory point or verification purpose | Input or function | Universal theorems and boundary proofs |
|---|---|---|
| Own name, within authorization, and knowledge of the agency relationship at conclusion | `Case`, `coreReady` | `coreReady_iff`, `direct_binding_requires_all_three` |
| Exact conditions for the main rule and definite-evidence exception; mutual exclusion | `evaluate`, `exceptionOutcome` | `direct_binding_iff`, `exclusive_exception_iff`, `direct_and_exception_exclusive` |
| Another name, outside authorization, no knowledge at conclusion, or any unestablished prerequisite | `ownName`, `withinAuthority`, `knowledgeAtConclusion` | `core_unready_no_binding`, `not_own_name_no_binding`, `outside_authority_no_binding`, `not_known_at_conclusion_no_binding`, `unestablished_core_no_binding` |
| Missing, conflicting or unassessed exception evidence cannot establish or negate the exception | `exclusiveException`, `unresolved` | `unresolved_exception_no_binding`, `missing_exception_pending`, `conflicting_exception_pending`, `unassessed_exception_pending` |
| Conflicting, refuted, missing and unassessed main-rule facts | `coreHas` | `core_conflict_reported`, `refuted_core_outside`, `missing_core_pending`, `unassessed_core_pending` |
| Later records cannot supply knowledge at conclusion; first learning later differs from merely having a later record | `laterKnowledgeRecorded` | `later_knowledge_irrelevant`, `only_later_known_outside`, `later_record_alone_pending` |
| All unresolved items retained, including exception issues when a prerequisite is refuted | `review`, `reviewIssues` | `review_issues_exact`, `unresolved_exception_retained`, `mixed_review_preserves_diagnostics` |
| Constructive witnesses for normal and abnormal branches | `readyCase` | `ready_cases_all_exception_states`, `authority_outside_case`, `other_name_case`, `all_outcomes_inhabited`, `core_review_boundaries` |

### Acceptance cases

Unchanged main-rule facts are established. The first five rows vary only the exception status. All cases are encoded in Lean, and `Main.lean` demonstrates the principal branches.

| Changed input | Result |
|---|---|
| Exception reviewed and refuted | Directly binds principal and third party |
| Definite evidence establishes that only agent and third party are bound | The statutory exception applies |
| Exception material missing | Evidence pending; neither binding conclusion is returned |
| Conflicting exception facts | Factual conflict pending |
| Exception evidence requires human assessment | Assessment pending |
| Outside authorization, with any exception status | Article 925 does not determine the parties bound; unresolved exception items remain recorded |
| Contract not made in the agent's own name, with any exception status | Article 925 does not determine the parties bound |
| First learning after conclusion, with lack of knowledge at conclusion established | Article 925 does not determine the parties bound |
| Only a later knowledge record exists, with knowledge at conclusion unverified | Evidence pending; the later record establishes neither knowledge nor lack of knowledge at conclusion |
| Separately: own-name evidence missing, authorization facts conflicting, knowledge at conclusion awaiting assessment | Respectively: evidence pending, factual conflict pending, assessment pending |
| Own-name prerequisite refuted; authorization awaiting assessment and exception evidence missing | Main result outside Article 925; both unresolved items are retained |

**Evidence and scope:** `exclusiveException.established` specifically means that definite evidence has been assessed as establishing that the contract binds **only** the agent and the third party. An own-name signature, a unilateral assertion or ordinary material does not automatically establish that proposition. `.refuted` means a completed review has rejected the exception, not that exception material is missing. This input convention creates no substantive obligation for the principal to disprove every exception. Evidence sufficiency, the scope of authorization and knowledge remain external assessments.

`evaluate` checks the three main-rule prerequisites first. If all are established, it assesses the exception. Otherwise it reports main-rule conflict, a refuted prerequisite, missing evidence, or pending assessment, in that order. This is a workflow priority, not a statutory ranking of evidence. `reviewIssues` independently retains every unresolved item across all four propositions. A main result therefore does not imply that all other material has been resolved. `laterKnowledgeRecorded=false` means that no later record has been entered, not that the third party lacked later knowledge.

The model does not infer that a contract outside authorization is invalid, that the principal can never be bound, or that the agent necessarily bears all liability. It implements neither Article 926 disclosure, intervention and election nor ratification or apparent authority. Article 925 contains no monetary computation, so no fictitious price or loss field is added. Any future price context must use integer fen and must not alter this article's prerequisites.
