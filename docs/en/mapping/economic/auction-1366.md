## Auction commissions and party-specific refunds (`CnLaw/Semantics/Economic/MarketRegulation/AuctionCommission.lean`)

[Auction Law of the PRC](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_b0cc21115c3545a58f3c27cdea7912b3.html), second amendment of 24 April 2015. Classification, validity of terms and lawful amounts due are external findings. This single-auction model excludes judicial online auctions, resale differences and administrative fines.

| Provision and check | Model | Theorems |
| --- | --- | --- |
| Arts. 9, 56 and 57. Both rates must be confirmed absent for the ordinary two-sided default. In mixed cases review the unagreed side. For Art. 9 goods check only the buyer under Art. 57 | `basis`, `sold` | `ordinary_default`, `special_buyer_only`, `unknown_category`, `invalid_zero_price` |
| Arts. 56 and 57. On failure check agreed expenses of the principal, otherwise actual reasonable expenses. Missing evidence remains pending | `unsold` | `unsold_priority` |
| Arts. 56, 57 and 66. Check each payment against 5% and determine the refund after independent verification of lawful dues | `minimum20`, `checkSide`, `settle` | `positive_iff`, `exact_at_cap`, `separate_accounts`, `minimum_sound`, `reject_excess_due`, `known_due_conservation` |

Use fen for price and receipts. The lower bound in twentieths of a fen equals twenty times the payment less the price, floored at zero. A zero bound still requires checking the inverse relationship between rate and price. One sale cannot fix a unique rate. Exact refunds require verified lawful dues, also checked against any applicable statutory cap.
