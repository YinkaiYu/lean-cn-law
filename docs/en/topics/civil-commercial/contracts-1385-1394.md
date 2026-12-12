### How much extra is due for 12 additional units?

Under Civil Code Art. 629, suppose the buyer orders 100 units at CNY 25 each and receives a shipment of 112. Accepting the extra 12 costs CNY 300. Refusing them requires timely notice to the seller. The [excess delivery model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/SaleExcess.lean) checks timeliness separately and does not infer acceptance from missing notice. Delivery of only 99 units falls outside this rule.

### Which duty matters when an outage causes loss?

Civil Code Art. 652 addresses prior notice for interruptions due to planned maintenance. Article 653 addresses timely repair after a natural disaster. For a CNY 100 loss and late repair, the [outage model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PowerInterruption.lean) checks whether the delay caused that loss. If the disaster alone caused it, late repair alone cannot establish liability under this rule. Missing causation evidence leaves the question open. If the record confirms timely repair yet attributes the loss to late repair, the model preserves the timely repair finding and flags the contradiction for review. It reports both gaps when repair timeliness and loss amount are missing.

### When may the contractor terminate for lack of assistance?

Under Civil Code Art. 778, if the customer’s failure to provide necessary assistance prevents completion, the contractor may demand performance within a reasonable period and may extend the performance period. The [assistance model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/WorkAssistance.lean) distinguishes the time before demand, the period still running, timely cure and continued nonperformance after expiry. Only the last meets the termination test on those facts. Delay alone is insufficient.

### Do two of three batches make two thirds of the fee due?

Civil Code Art. 782 first looks to the agreed payment dates. Only when Art. 510 still leaves them unresolved does delivery govern. For batches worth CNY 2,000, 3,000 and 5,000, delivering the first two makes CNY 5,000 due. A payment of CNY 1,500 leaves CNY 3,500 due if available for the first two batches. If reserved for the third batch, it leaves CNY 5,000 due. Unclear allocation leaves the balance unresolved. The [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/WorkDeliveryFee.lean) suspends delivery-based calculation for duplicate IDs. If only CNY 1,000 is contractually due, it records CNY 500 unapplied without deciding refund entitlement.

### Must a carrier rebook when the delay is not attributable to it?

Under Civil Code Art. 820, even then the carrier must inform and remind passengers promptly, make necessary arrangements and rebook or refund as requested. Damages depend separately on causal loss and attribution. Under Art. 821 an unauthorized downgrade calls for a refund or reduction as requested. On a CNY 100 fare with a verified CNY 20 reduction, the [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PassengerDisruption.lean) recognizes CNY 20. If the standard is unknown, the requested reduction remains due with its amount pending. Upgrades cannot attract a surcharge.

### What remains payable after partial prepayment under a mandate?

Civil Code Art. 921 requires the principal to prepay expenses. If CNY 600 of prepaid funds covered part of a necessary CNY 1,000 expense and the agent actually advanced the other CNY 400, the [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/MandateAdvance.lean) recognizes repayment of CNY 400 plus interest. An unknown rate or period leaves the interest duty intact. A CNY 400 gap alone does not establish an advance.

### Can water be cut off after the property fee deadline?

Under Civil Code Art. 944, once services meet contractual and regulatory requirements, non-receipt or lack of need alone cannot justify refusal to pay. If one fen remains overdue in breach after the reasonable demand period expires, the provider may sue or apply for arbitration. Full payment clears those arrears. The [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PropertyFeeCollection.lean) excludes cutting off water or electricity for collection regardless of demand or payment.

### Is CNY 99 enough to cover a commission agent’s price deviation?

Under Civil Code Art. 955, assume no special price instruction and a target of CNY 1,000. Selling for 900 or buying for 1,100 without consent requires 100 to meet the compensation threshold. Paying 99 leaves a gap of 1. The [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CommissionPrice.lean) draws no inference of invalidity. Buying for 900 instead allows agreed extra remuneration. If terms remain unresolved after Art. 510, the principal takes the gain of 100. If the sale also violates a special price instruction, the report retains both the violation and the remaining gap of 1. Even full compensation leaves the effect on the principal for review.

### Who pays the brokerage fee and expenses?

Under Civil Code Arts. 963 and 964, successful mediation for two parties splits CNY 3,000 equally at 1,500 each. The broker bears activity costs. Without success the broker cannot claim remuneration but may claim agreed necessary expenses, for example CNY 50. The [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/BrokerRemuneration.lean) preserves totals that cannot be split into whole fen pending resolution.

### A partner paid CNY 8,000. How much exceeds their share?

Under Civil Code Arts. 972–973, assume two civil partners contributed in a 3:2 ratio and their internal shares of a CNY 10,000 debt independently follow that ratio. Paying exactly CNY 6,000 leaves the first partner no excess. Paying CNY 8,000 leaves CNY 2,000 above that share. Uncertainty over internal shares does not remove external joint and several liability.

The [model and examples](../../../../CnLaw/Semantics/CivilCommercial/Contracts/PartnershipRecourse.lean) distinguish missing records from an established inability to determine the contribution ratio. Missing records alone cannot justify equal division.
