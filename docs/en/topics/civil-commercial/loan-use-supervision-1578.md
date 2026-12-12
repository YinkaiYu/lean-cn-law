---

### Civil Code Art. 672: Agreed Loan-Use Supervision and Periodic Reporting (#1578)

The [corpus text](../../../../corpus/civil_code_contracts.md#L777) matches the [official Guangdong Communications Administration publication](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) verbatim, using the version effective on 1 January 2021. [LoanUseSupervision.lean](../../../../CnLaw/Semantics/CivilCommercial/Contracts/LoanUseSupervision.lean) provides positive rule verification with 40 public theorems, without registering a legislative defect or proposing amendments.

Inspection and supervision are checked separately against the agreed mode and matter. Permission to inspect matter 1 does not authorize supervision of matter 1 or inspection of matter 2. Unresolved relevance to loan use preserves missing evidence; established irrelevance falls outside this article's authority. Reporting terms are assessed independently: other material 9 or financial statements 8 cannot substitute for agreed statements 7. If the agreement permits either statements 7 or other material 9, either suffices. Both are required only when a joint requirement has independently been established. Inclusion among agreed alternatives does not authorize the lender to compel all alternatives unilaterally.

The deadlines below are inputs from this example's quarterly reporting agreement on one common timeline, assessed as of day 370. Article 672 supplies no fixed 90-day quarter. Recorded times are the externally established completion times of the borrower's provision to the lender under the agreement. Dispatch or receipt is the completion criterion only when that agreement establishes it; an unresolved criterion remains `requiresAssessment`. Completeness and attribution to the relevant period are also externally established.

| Period | Agreed deadline | Agreed completion of statements 7 / evidence | Retained result |
|---|---:|---|---|
| Quarter 1 | 90 | 89 | On time: `onTime` |
| Quarter 2 | 181 | 181 | Completed at the deadline: `onTime` |
| Quarter 3 | 273 | 276 | Late: `late` |
| Quarter 4 | 365 | Insufficient evidence of reporting | Missing evidence: `missingEvidence` |

`four_quarter_acceptance` checks all four rows. `all_quarters_retained` and `fourth_period_keeps_first_three` prove that the unresolved period is retained without overwriting the first three results. Permission and reporting outcomes are also independent. `on_time_iff`, `late_iff`, and `single_provision_deadline_boundary` quantify completion before, at, and after the agreed deadline. Nonempty witnesses rule out reliance solely on unsatisfiable premises.

Missing evidence is distinct from established non-provision: only an established complete empty provision history supports `overdueUnprovided` after the deadline. Provided but insufficient materials yield `overdueIncomplete` once the deadline has passed; otherwise the result is `pending`. These states remain separate from `conflictingEvidence` and `requiresAssessment` for unresolved contractual interpretation or discretion. Multiple provisions may cumulatively complete a requirement. Later irrelevant additions do not erase earlier timely completion. A purported actual provision later than the assessment time is a factual conflict.

The applicable version, loan relationship, parties, validity of terms, material and matter identifiers, and completeness of provision histories are external determinations. This topic has no monetary calculation. It does not infer misuse of the loan from late reporting, produce Article 673 remedies (stopping advances, early recovery, or termination), resolve evidentiary disputes, or adjudicate other claims.


Regression `agreed_completion_basis_examples` uses a day-365 deadline, dispatch on day 365, and arrival on day 366: an established dispatch-completes term yields `onTime`, an established receipt-completes term yields `late`, and an unresolved completion criterion yields `requiresAssessment`.
