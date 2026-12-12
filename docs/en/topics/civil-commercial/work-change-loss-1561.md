---

### Civil Code Article 777: Unrelated expenditure does not become compensable rework loss

[Article 777 of the official Civil Code text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) took effect on 1 January 2021. The [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/WorkChangeLoss.lean) fixes one assessed rework loss of RMB 800.00 and RMB 200.00 already established as unrelated expenditure. If the ordering party's change qualifies as a change during performance and caused that loss, compensation for this item is RMB 800.00. The unrelated RMB 200.00 is excluded. Changing any amount of established unrelated expenditure leaves both the outcome and the amount unchanged.

| Findings for the same rework loss item | Model result |
|---|---|
| Qualifying change and causation established; loss 80000 fen, unrelated expenditure 20000 fen | Compensation of 80000 fen for this item |
| Change fails the mid-performance conditions; other findings settled | Conditions for this Article 777 item fail; 0 fen |
| Qualifying change established, but causation for this loss rejected | This item is not established; 0 fen |
| Qualifying change and causation established; loss assessed at 0 fen | Assessed zero loss, not a 20000-fen award |
| Same conditions, loss assessed at 1 fen | Exactly 1 fen of compensation |
| Any of the three findings is missing, conflicting or awaiting assessment | Corresponding review categories retained; amount unresolved; simultaneous categories all retained |

This is rule verification. Classification of the ordering party's mid-performance change, causation, loss valuation and unrelated expenditure remain external findings; missing evidence is never replaced with zero. The causal object is the same change: a change before performance can cause loss without meeting the timing condition. To preserve complete evidence status, one negative finding with another unresolved finding still produces no definite amount. Universal proofs cover arbitrary integer fen, invariance under unrelated expenditure and exact one-fen increments, with witnesses for both established and unresolved cases. The scope is this item only, excluding termination, assistance duties and remuneration maturity, with no legislative-defect finding. [Statutory and theorem mapping](../../mapping/civil-commercial/work-change-loss-1561.md) · [Issue #1561](https://github.com/lean-cn-law/lean-cn-law/issues/1561)
