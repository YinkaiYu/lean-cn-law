## Witness identity across the pages of a printed will

[Civil Code Articles 1136 and 1140](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html) and [Article 24 of the Supreme People's Court's Interpretation (I) on Succession](https://www.court.gov.cn/zixun/xiangqing/282091.html) took effect on 1 January 2021. [PrintedWillWitnesses.lean](../../../../CnLaw/Semantics/CivilCommercial/Succession/PrintedWillWitnesses.lean) assumes that these rules apply and each identifier refers to the same person across pages.

| Check | Model | Theorems |
|---|---|---|
| Article 1140 and Interpretation Article 24 exclude a creditor, debtor or joint business partner of an heir or legatee, while retaining other established interests | `Witness.assessed` | `qualified_iff` |
| A duplicate witness ID or the testator on the witness roster returns `none` for clarification. Repeated signatures add no witnesses and absent signers do not count | `check` | `check_none_iff`, `identity_boundaries` |
| Article 1136. The result is `some true` exactly when the roster is consistent, there is at least one page, each page bears the testator's signature and the year, month and day, and at least two distinct qualified witnesses present each signed every page | `check`, `witnessedEveryPage` | `check_iff`, `empty_pages`, `incomplete_page` |
| Passing implies the original headcount check passes. The converse fails. Even when each pair of pages shares two witnesses, only one may have signed all three | `toCounts`, `twoPages` | `implies_counts`, `same_counts_different_signers`, `pairwise_is_not_global` |

`some false` means a consistent roster but an unmet necessary condition. Identity, presence as a witness, signature authenticity and relationships are externally established facts. The model checks date completeness only. Calendar validity, the effect of additional witnesses missing a page and the ultimate validity of the will remain outside its scope.
