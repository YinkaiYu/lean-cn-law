## Per-worker and fixed fines under special protection rules for female employees

[WomenWorkerPenalty](../../../../CnLaw/Semantics/Social/LaborContract/WomenWorkerPenalty.lean) covers Article 13 of the [Special Provisions on Labor Protection of Female Employees](https://xzfg.moj.gov.cn/front/law/detail?LawID=343) (State Council Order No. 619, effective April 28, 2012). Each run assumes one established employer violation. Department names follow the original text and refer to authorities at county level or above. Current institutional responsibilities and multiple violations require separate review.

| Provision cited by Article 13 | Authority and order | Fine |
| --- | --- | --- |
| Articles 6(2), 7 and 9(1) | Human resources and social security department orders correction by a deadline | CNY 1,000–5,000 per affected female employee |
| Appendix sections I and II | Work safety supervision department orders correction by a deadline | Same per-worker range |
| Appendix sections III and IV | Work safety supervision department orders remediation by a deadline | CNY 50,000–300,000 regardless of headcount |

Appendix sections III and IV cover prohibited work during pregnancy and breastfeeding. Serious cases also require an order to stop the relevant operations or a request to the relevant government to order closure within the authority prescribed by the State Council. `further` preserves these alternatives and flags unresolved severity. Articles 6(1), 6(3) and 9(2) alone fall outside the list in Article 13. Other remedies require separate checks.

`band` reports inclusive ranges in integer fen. For per-worker fines it distinguishes a missing count from zero. `sum_iff` proves that individual amounts can sum to every fen between the scaled endpoints. The induction starts at zero workers, while `amount_iff` requires a positive count. The arithmetic leaves the actual exercise of discretion open.
