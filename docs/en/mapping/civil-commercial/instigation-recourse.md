## Compensation and a guardian’s recourse in cases of instigation or assistance

[Civil Code Article 1169(2)](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html) took effect on 1 January 2021. [Articles 11 and 12 of the SPC Tort Interpretation (I)](https://www.court.gov.cn/fabu/xiangqing/443891.html) took effect on 27 September 2024. Assume applicability under Article 26. The victim claims against one instigator or aider and one guardian in the same action. The actor lacks civil capacity or has limited civil capacity.

[Instigation.lean](../../../../CnLaw/Semantics/CivilCommercial/Tort/Instigation.lean) records payments in fen, first by the guardian and then by the instigator or aider. The compensable loss and the amount attributable to inadequate supervision are externally established. The model excludes entrusted caregivers, other payment sources and prior settlement of recourse.

| Check | Model and theorems |
|---|---|
| Article 11. Neither exemption nor joint and several liability with the guardian may be claimed solely because the instigator or aider neither knew nor should have known of the actor’s capacity status. Neither plea changes the amounts | `Plea`, `plea_iff`, `plea_preserves_amounts` |
| Article 12(1). The instigator or aider bears full liability. The guardian’s remaining limit is the lesser of the victim’s outstanding balance and the unpaid part of the guardian’s responsibility. Further payments together cannot exceed the balance | `fits`, `fits_iff`, `full_balance` |
| Article 12(2). The guardian has recourse only for the excess over the guardian’s own responsibility. Once the instigator or aider pays the outstanding balance and reimburses the excess, the parties’ net costs sum to the loss | `recourse_amount`, `recourse_iff`, `recourse_one_fen`, `net_conservation` |
| `assess` returns `none` for review if either the guardian’s responsibility or the total already paid to the victim exceeds the loss. Checks also cover zero loss, zero responsibility and a one-fen excess | `invalid_iff`, `zero_loss`, `zero_share`, `payment_examples` |
