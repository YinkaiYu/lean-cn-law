## Orders, fines and additional compensation for Shenzhen wage violations

[ShenzhenWageSanctions](../../../../CnLaw/Semantics/Social/WagePayment/ShenzhenSanctions.lean) covers Articles 52–53 of the [Shenzhen Employee Wage Payment Regulation](https://www.sz.gov.cn/zfgb/2026/gb1402/content/post_12621646.html) (fourth amendment adopted October 30, 2025, effective December 5, 2025). Each run assumes one established violation by an employer after checking coverage and the nature of the payment under Articles 2–3. The human resources authority acts under both provisions.

| Violation | Initial action | Discretionary fine for failure to correct by the deadline |
| --- | --- | --- |
| Article 52, failing to prepare or keep the required payroll table, provide an itemized pay slip or offer the payroll table for signature when paying cash | Warning and a correction deadline | CNY 20,000–50,000 |
| Article 53, first paragraph, paying below minimum wage, withholding wages or delaying them without cause, or paying in kind or another nonmonetary form | Correction deadline | CNY 30,000–50,000 according to severity |

`checkFine` checks proposed amounts in integer fen, including both endpoints. It rules out amounts outside the range immediately. An amount within range returns `none` if the deadline outcome remains unknown. A pending deadline or timely correction does not trigger either fine. The model leaves the actual use of discretion and concurrent violations open.

Article 53, second paragraph, also requires an order for additional compensation according to law. `additionalOrder` checks only the reference to items 1 and 2 of the first paragraph. Where Article 85 of the [Labor Contract Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html) (2012 amendment) applies, the payment order and failure to pay by its deadline require separate checks. The fine range does not determine compensation.
