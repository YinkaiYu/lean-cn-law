---

### Civil Code Article 894: Unauthorized Transfer and Causation Are Separate Questions (#1530)

An unauthorized transfer of deposited property to a third party for safekeeping does not alone establish compensation merely because a loss also occurred. [Article 894](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) permits an agreement exception in paragraph 1 and separately requires transfer-caused loss in paragraph 2. The [Lean model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CustodyTransfer.lean) verifies both layers with 34 public theorems under the edition effective from 1 January 2021.

Fix the assessed property loss at CNY 800.00 (80000 fen) and assume a transfer occurred:

| Permission for this transfer | Causation for this loss | Paragraph 1 conduct | Paragraph 2 result only |
|---|---|---|---|
| Ascertained absence of agreement | Established | Unauthorized | 80000 fen |
| Ascertained absence of agreement | Excluded | Still unauthorized | No Article 894 basis; amount projection is zero |
| Valid permission covers this transfer | Established | Permitted | No Article 894 basis; other liability remains open |
| Agreement does not permit this transfer | Established | Unauthorized | 80000 fen |
| Permission evidence missing | Established | Missing evidence | Pending evidence; not zero |
| Permission evidence missing | Excluded | Missing evidence | No Article 894 basis |
| Ascertained absence of agreement | Assessment pending | Unauthorized | Pending legal assessment |

The universal `causation_switch` theorem holds for every positive loss: changing only causation leaves the paragraph 1 finding unchanged but changes the paragraph 2 outcome. The CNY 800 counterexample makes the premise inhabited. Conflicting facts, missing evidence and pending assessment have distinct outputs. Claims that a transfer caused positive loss despite no transfer or a zero assessed loss are rejected as conflicts. Boundaries at zero, one, 79999 and 80001 fen are verified. Property value is not automatically the assessed loss; partial causation, recoverable scope and reductions remain external findings. General safekeeping fault under Article 897 and other claims remain outside the model. Permission is not represented as complete immunity, and no legislative defect is asserted.

## Civil Code Article 894: Verification of the Existing Transfer Rule (#1530)

This topic separates permission under paragraph 1 from loss causation under paragraph 2. Keeping the assessed loss at CNY 800 while switching causation verifies that an unauthorized transfer alone is insufficient for compensation. Missing evidence, conflicting facts and pending legal assessment are case-review states, not newly asserted legislative defects or interpretive gaps. No amendment is proposed. General safekeeping fault under Article 897 and other causes of action remain separate. See the [legal mapping](../../mapping/civil-commercial/custody-transfer-1530.md).
