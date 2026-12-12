## Extending and releasing freezes on deposits and remittances

[Administrative Compulsion Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_c5b6bfc45a5e45ca91b4a1ad2a1d2d93.html), Arts. 32, 33 and 69 (adopted in 2011, effective 1 January 2012). The [Lean model](../../../../CnLaw/Semantics/Administrative/Enforcement/FreezeRelease.lean) covers lawful freezes without a special statutory period. The freeze date is day zero. Inputs use verified period indices. Observation occurs at the close of the stated date, including decisions made that day. Article 69 addresses statutory periods of up to ten days. The thirty-day rule is not converted to working days. Calendar treatment of short extensions is resolved externally.

| Authority | Scope | Theorems |
|---|---|---|
| Art. 32(1) | A single extension decided within the original thirty days adds the actual 1–30 days approved by the agency head in a complex case. Unsupported extensions require review. | `valid_extension`, `needs_review`, `capped`, `zero_days`, `upper_edge` |
| Art. 32(2) | Timely written notice stating reasons is checked independently. No conclusion is drawn about how notice defects affect validity. | `notice_iff` |
| Art. 33(1)–(2) | No violation, unrelated funds, disposition with no further need to freeze, expiry or another established ground requires prompt release. A release decision triggers prompt notice to both institution and party. | `agency_release_iff`, `processing_alone`, `release_requires_notice` |
| Art. 33(2)–(3) | The institution must release immediately on notice. If neither a disposition nor a release decision was made by expiry, its duty starts on the expiry date. Later decisions preserve that earlier trigger. | `bank_expiry_iff`, `last_day_processing`, `timely_release`, `late_decisions`, `no_decisions` |

Only the first disposition, release decision and notice receipt are recorded. `invalid_iff` and `bad_receipt` reject future events and receipt before a decision. Even if the period requires review, receipt triggers immediate release (`unresolved_period_notice`). Outputs indicate duties, leaving actual compliance and the meaning of promptness open.
