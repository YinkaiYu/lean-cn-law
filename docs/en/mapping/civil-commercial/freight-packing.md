---

## Freight declarations, procedural documents and packaging

### Sources and module

- Civil Code of the People's Republic of China, Articles 825–827, 619 and 510.
- Adopted on 28 May 2020; effective from 1 January 2021.
- [Official Chinese text (Supreme People's Court)](https://www.court.gov.cn/zixun/xiangqing/233181.html)
- Corpus: `corpus/civil_code_contracts.md`.
- Module: `CnLaw/Semantics/CivilCommercial/Contracts/FreightPacking.lean`.
- Namespace: `CnLaw.Semantics.FreightPacking`.

### Factual premises

Ordinary freight transport only. Party identities and applicability are externally established. `Fact` distinguishes confirmed affirmative, confirmed negative and pending findings.

Article 825(1) covers the consignee's personal or entity name, or consignee designated by instructions, goods name, nature, weight, quantity, place of receipt and other necessary transport information. Each field assesses accuracy and completeness.

Article 825(2) separately assesses inaccurate declarations, material omissions and resulting loss to the carrier. Either reporting ground suffices if causation and loss are established. Compensation amounts are excluded.

Article 826 distinguishes procedural necessity, completion and submission of the required documents to the carrier.

Article 827(1) prioritizes an agreed packaging method and refers absent or unclear agreements to Article 619. Article 510 first permits a supplementary agreement; failing agreement, relevant contractual provisions or trade usages determine the method. If still undetermined, a general packaging method applies. If none exists, packaging must adequately protect the goods and facilitate resource conservation and ecological protection.

Applicable standards and compliance are externally assessed. Pending determination is not established inability to determine. Article 827(2) grants permission, not an obligation, to refuse carriage.

### Theorem mapping

| Lean theorem | Premises and conclusion |
|---|---|
| `articles_live` | The generated provisions for Articles 825, 826, 827 and 619 all satisfy `live "" = true`. |
| `declaration_fulfilled_iff` | Article 825(1): the declaration duty is fulfilled iff all seven categories are confirmed accurate and complete. |
| `consignee_violation` | Article 825(1): confirmed noncompliance of consignee information establishes violation of the declaration duty. |
| `compensation_iff` | Article 825(2): compensation liability arises iff an inaccurate declaration or material omission is confirmed and the conduct is confirmed to have caused loss to the carrier. |
| `no_causal_loss` | Article 825(2): confirmed absence of carrier loss caused by the conduct excludes liability under this paragraph. |
| `no_reporting_ground` | Article 825(2): confirmed absence of both reporting grounds excludes liability under this paragraph, regardless of the causal field. |
| `causal_loss_pending` | Article 825(2): if either reporting ground is confirmed but resulting causal loss remains pending, compensation liability remains pending. |
| `documents_not_required` | Article 826: confirmed absence of required procedures makes this document duty inapplicable. |
| `documents_requirement_pending` | Article 826: pending procedural necessity leaves the document duty status pending. |
| `documents_fulfilled_iff` | Article 826: fulfillment holds iff procedures are required, completed and the necessary documents submitted to the carrier, all confirmed. |
| `documents_violation_iff` | Article 826: violation holds iff procedures are confirmed required and either completion or submission is confirmed absent. |
| `agreed_priority` | Article 827(1): an established agreed packaging method controls regardless of subsequent layers. |
| `supplemented_iff` | Articles 827, 619 and 510: the supplementary basis applies iff no clear agreement exists and Article 510 determines the method. |
| `general_method_iff` | Articles 827 and 619: the general method applies iff no clear agreement exists, Article 510 cannot determine the method and a general method exists. |
| `protective_eco_iff` | Articles 827 and 619: the protective and ecological fallback applies iff no clear agreement exists, Article 510 cannot determine the method and no general method exists. |
| `basis_pending_iff` | The basis is pending iff agreement status is pending, or no clear agreement exists and supplementary determination is pending, or both preceding layers are confirmed unresolved and existence of a general method is pending. |
| `agreed_compliance` | Under the agreed basis, duty status follows compliance with the agreed method. |
| `supplemented_compliance` | Under the supplementary basis, duty status follows compliance with the method determined through Article 510. |
| `general_compliance` | Under the general-method basis, duty status follows compliance with that method. |
| `eco_fulfilled_iff` | Under the fallback basis, fulfillment holds iff goods protection, resource conservation and ecological protection are all confirmed satisfied. |
| `eco_violation_iff` | Under the fallback basis, violation holds iff at least one of those three requirements is confirmed unsatisfied. |
| `refusal_iff` | Article 827(2): permission to refuse carriage under this paragraph holds iff packaging duty violation is established. |
| `packing_refusal_iff` | For arbitrary basis inputs and compliance facts, the combined packaging result grants refusal permission iff the packaging duty under the applicable standard is violated. |
| `pending_basis_no_refusal` | A pending packaging basis leaves both duty status and refusal permission under this paragraph pending. |
| `no_agreement_general_ok` | With no clear agreement, unsuccessful Article 510 determination, an existing general method and confirmed compliance with it, the duty is fulfilled and this paragraph supplies no refusal basis. |
| `no_agreement_eco_ok` | With no clear agreement, unsuccessful Article 510 determination, confirmed absence of a general method and compliance with all three fallback requirements, the duty is fulfilled and this paragraph supplies no refusal basis. |

### Boundaries and examples

`assess` independently returns declaration duty, compensation liability for reporting-related loss, procedural document duty, and packaging duty with refusal permission.

Examples cover inaccurate declarations, material omissions, absence of causal loss, pending facts, incomplete procedures, missing submissions, agreed and supplementary method violations, general-method compliance, each fallback requirement's violation and unresolved evidence.

Absence of a clear packaging agreement does not itself authorize refusal. Violation of Article 826 does not directly trigger Article 827(2). Permission to refuse neither requires refusal nor establishes that refusal occurred.

Excluded: Article 828 dangerous-goods rules, other refusal grounds, compensation amounts, contract validity and other remedies. `noBasis` excludes only the specified statutory basis. Pending findings do not establish factual absence.
