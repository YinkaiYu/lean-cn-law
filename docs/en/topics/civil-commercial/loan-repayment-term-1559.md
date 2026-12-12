### Civil Code Contract Verification: Loan Repayment Term and the Two Indefinite-Term Paths (Art. 675)

[The official text of Articles 675 and 510](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) took effect on 1 January 2021. The [executable model and universal proofs](../../../../CnLaw/Semantics/CivilCommercial/Contracts/LoanRepaymentTerm.lean) first check the original agreement. Once its absence or lack of clarity is established, they check a supplemental agreement, then the relevant contract terms or trade usage. Only completed inquiries that still fail to determine a term activate the borrower's right to repay at any time and the lender's right to call for repayment within a reasonable period. Missing evidence and conflicting facts do not establish that the term is indeterminable.

The endpoint of the reasonable period is assessed externally for the particular case. The acceptance example has an effective call on day 10 and day 20 as the established last performance day. The ten-day distance is an example, not a statutory grace period.

| Observation day | Timing under the lender's call | Borrower's anytime repayment path |
|---|---|---|
| Day 19 | Within the period | Available |
| Day 20 | Last performance day, not after expiry | Available |
| Day 21 | After the established period | Available |

An established absence of a call, missing or conflicting call evidence, missing endpoint evidence, pending reasonableness assessment and a rejected proposed endpoint have distinct outputs. None removes the established anytime repayment path or the lender's right to make a call. A term fixed by agreement or Article 510 controls without replacement by another call. That branch makes no decision about early repayment under other rules.

The model assumes an independently established, effective loan obligation governed by this version. Day zero is a valid origin; the last performance day includes externally verified calendar and period adjustments, with intraday cutoffs assessed separately. A purported completed call after the observation day, or an endpoint before the call, produces a chronology conflict. Same-day reasonableness remains an external assessment, without an added minimum number of whole days. A time classification does not establish nonpayment. A separate integer-fen ledger checks amounts already allocated to principal: RMB 10,000.01 less RMB 10,000.00 leaves exactly RMB 0.01. An over-allocation produces an account conflict instead of a truncated zero. Interest, extension, acceleration, payment effects and limitation are outside this topic. Reasonableness is not classified as a legislative defect. [Bilingual statutory mapping](../../mapping/civil-commercial/loan-repayment-term-1559.md)
