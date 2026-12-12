## Lease duration, return on expiry and priority to re-lease

[PRC Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html),
adopted on 28 May 2020 and effective from 1 January 2021,
[Articles 730, 733 and 734](../../../../corpus/civil_code_contracts.md#L961-L971)
govern the [lease expiry model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/LeaseExpiry.lean).

### Assumptions and scope

The underlying lease is valid. `Fact` distinguishes established positive facts, established negative facts and unresolved facts. Missing evidence is not a negative finding.

Article 730 deems the lease indefinite where its duration remains indeterminable under Article 510. Either party may terminate at any time but must notify the other party reasonably in advance. Reasonableness and the outcome of supplementation under Article 510 are external findings. No completed termination is inferred.

Article 733 is read together with Article 734, paragraph 1, for return on expiry of the original term. Where statutory continuation applies, the original contract remains effective for an indefinite term. Return is not deemed due merely because the original term expired. The applicable agreed or nature-based post-use condition and conformity are externally established.

Article 734, paragraph 2, distinguishes the residential or other building tenant's entitlement to priority on equal terms from a particular priority claim. The latter presupposes a comparable re-letting opportunity. Equality of terms is externally assessed. No compulsory re-letting, automatic contract formation or fixed renewal term is inferred.

### Theorem mapping

| Theorem | Provision and verified proposition |
| --- | --- |
| `articles_live` | The generated anchors for Articles 730, 733 and 734 are in force. |
| `indefinite_iff` | Article 730, first limb: this indefinite-lease ground holds iff the duration is absent or unclear and remains indeterminable under Article 510. |
| `indefinite_excluded_iff` | Article 730, first limb: this ground is excluded iff either necessary condition is established false. |
| `indefinite_pending_iff` | Article 730, first limb: the classification is pending iff neither condition is denied and at least one is unresolved. |
| `termination_notice_cases` | Article 730, latter limb: for an established indefinite lease, the option to terminate coexists with the notice duty, which may be satisfied, unsatisfied or unresolved. |
| `termination_scope` | Article 730, latter limb: this termination route is outside scope iff indefinite status is established false, and pending iff that status is unresolved. |
| `termination_satisfied_iff` | Article 730, latter limb: the termination option with satisfied notice duty holds iff indefinite status and reasonable advance notice are established. |
| `continuation_iff` | Article 734(1): the original contract continues indefinitely iff expiry, continued use and absence of lessor objection are established. |
| `continuation_excluded_iff` | Article 734(1): statutory continuation is not triggered iff non-expiry, absence of continued use or lessor objection is established. |
| `continuation_pending_iff` | Article 734(1): continuation is pending iff no excluding fact is established and at least one condition is unresolved. |
| `return_due_iff` | Article 733, sentence 1, with Article 734(1): return on expiry is due in this model iff expiry is established and either continued use is absent or the lessor objects. |
| `continued_no_return_due` | Article 733 with Article 734(1): the return-duty continuation branch holds iff the original contract continues indefinitely. |
| `return_not_expired_iff` | Article 733, sentence 1: the non-expiry status holds iff non-expiry is established. |
| `return_pending_iff` | Article 733, sentence 1, with Article 734(1): return maturity is pending iff expiry is unresolved or expiry is established but continuation is unresolved. |
| `outstanding_iff` | Article 733, sentence 1: return remains outstanding iff it is due and non-return is established. |
| `return_condition_iff` | Article 733, sentence 2: conformity and nonconformity respectively hold iff return is due, return occurred and the applicable condition assessment is respectively positive or negative. |
| `condition_bases` | Article 733, sentence 2: both agreed and nature-based standards preserve their respective external conformity findings. |
| `continued_return_not_assessed` | Article 734(1): established expiry and continued use without objection preclude assessment of return performance merely on the original expiry. |
| `returned_unknown_basis` | Article 733, sentence 2: where return is due and has occurred but the applicable condition standard is unresolved, performance assessment remains pending. |
| `priority_right_iff` | Article 734(2): entitlement to priority on equal terms holds iff expiry and a building lease are established. |
| `priority_equal_iff` | Article 734(2): the modeled conditions for a particular priority claim hold iff expiry, a building lease and equal terms are established. |
| `priority_excluded_iff` | Article 734(2): the modeled conditions for that claim fail iff any of those three conditions is established false. |
| `priority_pending_iff` | Article 734(2): the particular priority claim is pending iff no condition is denied and at least one is unresolved. |
| `objection_switch` | Article 734, both paragraphs: given expiry and continued use of a leased building, changing objection status while retaining the terms input changes statutory continuation but preserves the priority assessment. |
| `equal_terms_switch` | Article 734, both paragraphs: given expiry and continued use of a leased building, changing equal terms while retaining objection status changes the particular priority claim but preserves continuation and priority entitlement. |

### Examples and exclusions

Examples cover successful, unsuccessful and unresolved supplementation under Article 510, unsatisfied termination notice, independent changes in objection and equal terms, continued use of non-building property, priority without continued use, and conforming, nonconforming, outstanding or unresolved return.

This module does not duplicate Articles 705, 707 and 716–718
in `LeaseTerms` or Articles 726–728 in `FirstPurchaseRightLease`.
Article 732, fixed notice periods, independent termination
or return grounds, new renewal agreements, liability for delay
and damages are outside scope.

Priority to re-lease is not priority to purchase and does not
replace the conditions for statutory continuation.
