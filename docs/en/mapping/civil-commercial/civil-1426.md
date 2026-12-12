## Fruits of goods sold (`CnLaw/Semantics/CivilCommercial/Contracts/SaleFruits.lean`)

[Civil Code Art. 630](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. See the [contracts corpus](../../../../corpus/civil_code_contracts.md). The caller establishes the nature of the fruits, physical separation of batches, legally effective delivery and the validity and scope of any agreement. Keys encode order alone. Quantities use whole units of one kind.

| Rule or check | Model | Theorems |
| --- | --- | --- |
| Absent an agreement, the seller takes pre-delivery fruits and the buyer takes post-delivery fruits | `defaultDecision` | `default_seller_iff`, `default_buyer_iff`, `delivery_order_changes_allocation` |
| With known quantity and production time, an unconditional agreement covering that batch prevails. Mismatched totals remain pending | `decideBatch` | `agreement_priority`, `inconsistent_agreement_pending` |
| Tied keys, missing delivery evidence or uncertain agreement | `PendingReason` | `default_coincident`, `missing_delivery`, `unknown_agreement` |
| Unknown or excluded scope, duplicate IDs, conservation of known units and separate counts for missing quantities | `assess` | `applicability_unknown`, `applicability_excluded`, `duplicate_ids_rejected`, `case_quantity_conserved`, `case_unknown_quantities_preserved`, `positive_case_witness` |
