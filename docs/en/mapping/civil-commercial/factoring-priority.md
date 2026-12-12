---

## Factoring defenses, notices and competing-factor priority

[PRC Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html),
adopted on 28 May 2020 and effective from 1 January 2021,
Articles 763–765 and 768.
[Corpus](../../../../corpus/civil_code_contracts.md).
[Model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/FactoringPriority.lean).

### Facts and scope

Article 763 concerns joint fabrication by the receivable creditor and debtor
for transfer under a factoring contract.
Actual knowledge is established externally, not inferred from constructive knowledge.

Article 764 separately checks dispatch by the factor, disclosure of its identity
and necessary supporting documents.
Article 765 checks receipt before the agreed modification or termination,
absence of justification and adverse impact on the factor.
Failure to trigger either protective rule does not establish another defense
or the general validity of a contractual change.

Article 768 covers two distinct factors asserting rights under two factoring
contracts concerning the same receivable of the same creditor.
Registration and notice evidence remain separate.
Notice priority follows debtor receipt time and the factor identified in the
notice, not dispatch time or sender identity.
Qualification and earliest receipt are externally established.
Confirmed absence, confirmed occurrence with unknown time, known occurrence
time and unknown occurrence are distinct.
Equal times do not automatically trigger the next priority tier.

Weights use a common applicable basis: factoring financing or service remuneration.
Amounts are nonnegative integers in the same monetary unit.
Allocations are exact fractions sharing a positive denominator, without rounding.

### Theorem mapping

| Theorem | Preconditions and conclusion |
|---|---|
| `articles_live` | The four generated provisions are live in the default version. |
| `both_yes` | A conjunction is affirmative iff both facts are affirmative. |
| `barred_iff` | The Article 763 defense is barred iff joint fabrication and contracting are confirmed and the factor lacks actual knowledge. |
| `knowing_exception` | Actual knowledge excludes this defense bar. |
| `knowledge_pending` | Confirmed joint fabrication and contracting with unknown knowledge leaves the result pending. |
| `notice_compliant_iff` | Article 764 compliance holds iff factor dispatch, identity disclosure and necessary documents are confirmed. |
| `notice_deficient_iff` | A deficiency exists iff factor dispatch is confirmed and either identity disclosure or necessary documents are deficient. |
| `notice_outside` | Confirmed absence of dispatch by the factor falls outside this inquiry. |
| `change_ineffective_iff` | Relative ineffectiveness under Article 765 holds iff all four statutory facts are confirmed. |
| `justified_change` | Justification prevents this relative-ineffectiveness rule from applying. |
| `prior_change` | A change not occurring after receipt does not trigger this rule. |
| `scope_gate` | Confirmed, excluded and unresolved scope yield ranking, outside scope and pending respectively. |
| `registered_precedes` | Confirmed registration defeats confirmed nonregistration, even if its time is unknown. |
| `registration_earlier` | With both registrations strictly ordered, the earlier registrant prevails independently of notices and weights. |
| `registration_tie` | Equal registration times yield a registration tie. |
| `registration_pending` | Unknown registration occurrence on either side leaves registration priority pending. |
| `registration_undated` | Both registered with either registration time unknown leaves priority pending. |
| `notice_precedes` | With neither registered and only one qualifying received notice, its identified factor prevails. |
| `notice_earlier` | With neither registered and strictly ordered receipts, the factor identified in the earliest notice prevails. |
| `notice_tie` | With neither registered, equal receipt times yield a notice tie. |
| `notice_pending` | With neither registered, unknown qualifying notice occurrence on either side leaves priority pending. |
| `notice_undated` | With neither registered and both notices received, either unknown receipt time leaves priority pending. |
| `neither_iff` | Event comparison yields neither iff both absences are confirmed. |
| `ratio_only_absent` | A proportional ranking result requires confirmed absence of both registrations and both notices. |
| `absent_route` | Confirmed absence of all four events invokes weight-based allocation. |
| `matching_weights` | Two financing weights or two remuneration weights invoke numerical allocation. |
| `mixed_weights` | Different weight bases do not directly yield an allocation. |
| `missing_weights` | Either unknown weight leaves weight allocation pending. |
| `zero_denominator` | Numerical allocation yields zero-weight status iff the weights sum to zero. |
| `allocation_positive` | A positive weight sum yields the specified exact proportional allocation. |
| `conservation` | For all natural weights and amounts, numerator sum equals amount times denominator. |
| `allocation_sound` | Any proportional numerical output equals the specified fractions, has a positive denominator and conserves the amount. |

### Boundaries

An amount of 100 with weights 1:2 gives 100/3 and 200/3,
summing exactly to 100. One zero weight is permissible with a positive sum.
Ties do not imply proportional allocation.
Missing evidence does not establish absence.
Notice deficiencies do not automatically invalidate the transfer.
Article 765 does not determine general contractual validity.
Excluded are mixed competitions under Article 66 of the security
interpretation, surplus collections under Articles 766–767,
competitions involving more than two factors, currency rounding and other claims.
