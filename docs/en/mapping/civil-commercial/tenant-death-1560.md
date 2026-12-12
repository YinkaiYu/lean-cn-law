---

## Eligibility to lease on the original contract after a tenant's death (Civil Code Article 732)

The [official text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) was checked verbatim against Article 732 of the [Contracts Book corpus](../../../../corpus/civil_code_contracts.md), in the text effective from 1 January 2021:

> 第七百三十二条 承租人在房屋租赁期限内死亡的，与其生前共同居住的人或者共同经营人可以按照原租赁合同租赁该房屋。

Working translation: If a tenant dies during the lease period of the premises, a person who lived with the tenant before death or jointly operated a business with the tenant may lease the premises under the original lease contract. The Chinese official text controls.

[Model and proofs](../../../../CnLaw/Semantics/CivilCommercial/Contracts/TenantDeath.lean) · [Scope and acceptance issue #1560](https://github.com/lean-cn-law/lean-cn-law/issues/1560)

| Provision or verification purpose | Fields, functions and outcomes | Theorems |
|---|---|---|
| Lease of premises, including business premises | `Facts.housing` does not restrict use to residential accommodation | `non_housing_refutes`, `permission_requires_statutory_facts` |
| Original tenant dies during the original lease period | `deathDuringTerm` is an externally established finding; refuted, missing and conflicting findings remain distinct | `death_outside_term_refutes`, `unresolved_time_blocks_permission` |
| Living together before death or jointly operating a business: independent routes | `livedTogetherBeforeDeath`, `operatedTogetherBeforeDeath`, `eitherEvidence` | `co_resident_qualifies`, `co_operator_qualifies`, `eligibility_established_iff` |
| Kinship does not replace either relationship, and being unrelated does not disqualify | `kinship` is comparative metadata, excluded from eligibility and Article 732 diagnostics | `kinship_irrelevant`, `neither_relationship_refutes` |
| No affirmative eligibility if neither route is established | `refuted` requires an established negative finding, not merely absent documents | `unresolved_relationships_block_permission`, `eligibility_refuted_iff` |
| Exhaustive four-state conjunction and disjunction | `established`, `refuted`, `missing`, `conflicting` | `either_*_iff`, `both_*_iff` (four each) |
| One-to-one mapping from evidence result to eligibility decision | `mayLeaseOnOriginalContract`, `noEligibilityUnder732`, `needsEvidence`, `conflictingEvidence` | `permission_iff`, `no_eligibility_iff`, `needs_evidence_iff`, `conflicting_evidence_iff` |
| Preserve every missing and conflicting fact; distinguish time from relationships | `missingFacts` and `conflictingFacts` identify individual input fields | `diagnostic_membership_iff`, `time_and_relationship_missing_separately`, `independent_route_retains_conflict` |
| Original contract remains unchanged, including its term and rent | `Terms` is the externally established original contract, returned unchanged on an affirmative result | `original_contract_preserved`, `contract_projection_preserved` |
| Evaluate multiple people without priority or selection of a sole tenant | `assessPeople` follows presentation order only, not a legal ranking | `people_assessed_independently`, `multiple_people_no_selection` |
| Nonempty witnesses for affirmative, negative, missing and conflicting branches | Co-resident, co-operator, relative only, missing time and conflicting time, for every supplied original contract | `outcome_witnesses` |

**Reproducible acceptance cases:** The sample original-contract payload is last day 300 and rent 12345 fen (RMB 123.45); both numbers are test data. With death during the lease period established, a co-resident and a co-operator independently qualify under the original contract, without requiring kinship. A relative for whom both qualifying relationships are affirmatively refuted has no Article 732 eligibility. Established death outside the period defeats this ground; missing timing and missing relationships identify their respective fields. A relative with both relationships missing still needs evidence and is not treated as having both relationships refuted. Conflicting timing, or a conflicting relationship without another established route, is reported as conflicting evidence. Both relationships established still yield one original-contract permission; two people satisfying the separate routes are both assessed without choosing a winner.

**Evidence policy and discretion:** An established independent relationship route suffices despite missing or conflicting evidence for the other route, whose diagnostics remain visible. A refuted necessary condition can defeat Article 732 eligibility while all other missing/conflicting facts stay listed. Where no affirmative or negative finding settles the result, conflict takes display precedence over missing evidence. This disclosed diagnostic policy does not determine evidentiary weight, burdens of proof or judicial discretion. The original contract's existence, applicability, term, the death and relationships must be established externally. The model does not infer a lease-period finding from unassessed dates or introduce a fixed cohabitation duration, additional landlord consent or kinship rank. Article 732 does not calculate money; the sample simply carries original rent in integer fen, and every payload projection remains unchanged.

**Limits:** Permission models eligibility only; it does not establish an election to lease or completed tenancy formalities. Coordination among candidates, actual exercise, renewal and other post-expiry grounds require separate review. A negative result does not exclude other legal grounds. This is rule verification, not a `legislativeDefect` finding; factual uncertainty is not classified as an `interpretiveGap`, and case-specific assessments are not reported as legislative flaws.
