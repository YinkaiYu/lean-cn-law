## Lien over or refusal to deliver completed work (Civil Code Article 783)

This model covers Article 783 of the [Civil Code of the People's Republic of China](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), adopted on 28 May 2020 and effective from 1 January 2021 under Article 1260. See the [Contracts Book corpus](../../../../corpus/civil_code_contracts.md).

`CnLaw.Semantics.WorkRetention`

- `assess` first checks whether the work under the contract is complete and whether an agreement affecting the default rule applies to this result. A different agreement requires separate review of its terms and effect. The model preserves uncertainty about completion and agreement, and returns `pricePending` if the work is complete, the default rule applies, and the payment facts remain unresolved.
- Enter the amounts due for remuneration, materials and any other relevant charges together with the payments credited to those amounts, all in whole fen. Establish the amounts due and allocation of payments first. Each balance is deducted separately and missing payment facts remain unresolved. Payment deadlines under Article 782 and the staged calculation in [#1388](https://github.com/lean-cn-law/lean-cn-law/issues/1388) are separate.
- `statutory_ground_iff` and `no_unpaid_price_iff` prove that, once work is complete, no different agreement applies and the account is established, any unpaid balance triggers the Article 783 default rule. Full payment of all items removes that ground. With CNY 2,000 remuneration and CNY 500 materials charges both due, payment of CNY 2,000 credited to remuneration leaves CNY 500 unpaid. Full payment of both items ends this ground.

A positive result establishes the statutory basis for a lien over the completed work or refusal to deliver it. The general requirements and exercise of a lien still require review under Articles 447–457 and the facts of the case. The contract and delivery facts must also be assessed before refusing delivery. The examples test the rule's boundaries and make no finding of a legislative defect.
