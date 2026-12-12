## Improvements and additions to leased property (Civil Code Article 715)

This model covers Article 715(1)–(2) of the [Civil Code of the People's Republic of China](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), adopted on 28 May 2020 and effective from 1 January 2021 under Article 1260. See the [Contracts Book corpus](../../../../corpus/civil_code_contracts.md).

`CnLaw.Semantics.LeaseImprovement`

- `assessLease` evaluates an improvement and an addition to the same leased property separately. First establish the lease, the nature and occurrence of each act, and whether the lessor's consent covered that act. The model distinguishes an act found to have never occurred from an unresolved occurrence. If the act occurred and consent remains unresolved, it returns `consentPending`.
- `permitted_iff` and `restoration_ground_iff` correspond to the two paragraphs. The lessee may make a change with consent. If an act occurred without consent, the lessor has a statutory ground to request restoration or seek compensation for attributable loss. The remedies are alternatives, and their application and the amount recoverable still require review. The loss field distinguishes unresolved loss, established zero loss, and an established positive amount.
- Amounts are recorded in whole fen. `expense_irrelevant` proves that changing the lessee's expenditure alone leaves the assessment unchanged. With the lessee's expenditure at CNY 500, the examples show that the lessor's loss can remain unresolved or be established at CNY 120 or zero. Consent for one act is assessed separately from consent for the other.

Special settlement rules for renovations of leased buildings, factual loss findings, and the outcome of an individual case are outside scope. The examples test the rule's boundaries and make no finding of a legislative defect.
