## Civil Code Article 894: Permission for Third-Party Safekeeping and Causation (#1530)

Model: [`CustodyTransfer.lean`](../../../../CnLaw/Semantics/CivilCommercial/Contracts/CustodyTransfer.lean), namespace `CnLaw.Semantics.CustodyTransfer`, 34 public theorems. The [official text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), adopted on 28 May 2020 and effective from 1 January 2021, was compared verbatim with `corpus/civil_code_contracts.md`, lines 1451 and 1453. Working translation, not an official English text: paragraph 1 prohibits handing the deposited property to a third party for safekeeping unless the parties have agreed otherwise; paragraph 2 requires compensation where a transfer in violation of paragraph 1 causes loss to that property.

The applicable safekeeping relationship and edition are externally established. `Agreement.absent` means an ascertained absence of agreement; `permitsThisTransfer` means valid permission covers this third party, manner and conditions; `doesNotPermitThisTransfer` means an agreement does not permit this transfer. None of these is missing evidence. `ReviewReason` keeps missing evidence, conflicting facts and pending legal assessment separate. It does not adjudicate evidence or exercise judicial discretion.

| Provision or verification purpose | Implementation | Universal theorems and inhabited witnesses |
|---|---|---|
| Paragraph 1: occurrence and scope of permission | `transferDecision` | `unauthorized_iff`, `no_transfer_decision`, `transfer_decision_independent_of_loss` |
| Paragraph 1: unresolved transfer or agreement | `Evidence`, `ReviewReason` | `transfer_unresolved`, `agreement_unresolved` |
| Paragraph 2: complete liability conditions and exact assessed loss | `compensation` | `liable_iff`, `causal_loss_payable`, `outside_permission_payable`, `liable_exact_loss` |
| Paragraph 2: an unauthorized transfer alone is insufficient | Independent `causedLoss` input | `unauthorized_without_causation`, `causation_switch`, `unauthorized_alone_insufficient` |
| Permission exception and no-transfer branch | `noArticle894Basis` | `permitted_transfer_no_article894_basis`, `not_transferred_no_article894_basis`, `no_transfer_with_irrelevant_unknowns` |
| Input review: explicit conflicts and incompatible facts | `factsConflict` | `conflict_blocks_amount`, `explicit_conflict_detected`, `impossible_transfer_causation`, `positive_causation_with_zero_loss` |
| Paragraph 2: unresolved occurrence, permission, causation or amount | `needsReview` | `unresolved_transfer_amount`, `unresolved_agreement_amount`, `unresolved_causation_amount`, `unresolved_loss_amount` |
| An unresolved amount is not zero | `article894Amount?` | `review_amount_none`, `amount_none_iff_review`, `distinct_review_reasons_800` |
| Zero loss and irrelevant missing evidence | No fabricated findings for unnecessary conditions | `zero_loss_boundary`, `zero_loss_never_liable`, `zero_loss_with_unresolved_causation`, `unresolved_transfer_zero_loss` |
| Causation excluded while other material remains unresolved | Conduct may remain unresolved while this compensation basis is excluded | `unresolved_permission_no_causation`, `no_causation_with_missing_loss` |
| CNY 800 and one-fen boundaries | `knownFacts`, `demoOutput` | `acceptance_800_fen`, `exact_cent_boundaries` |

**Amounts and causation.** Amounts are externally assessed losses to the deposited property, expressed in integer fen: CNY 800.00 is 80000 fen. Property value or an unreviewed claim is not automatically a loss assessment. `causedLoss = known true` means this transfer caused the entire stated positive loss. Partial causation, the recoverable scope and reductions must be assessed externally; the Boolean switch does not estimate an allocation. `known false` means causation for this loss has been excluded, whereas `unresolved` means no corresponding finding has been made. Positive causation combined with no transfer or zero loss is a factual conflict.

**Limited conclusion.** `noArticle894Basis` and its `some 0` projection only exclude the paragraph 2 basis; other causes of action remain open. `none` means pending review. Explicit conflicts are checked first; non-conflicting unknowns are handled in the relevant branch. General safekeeping fault under Article 897, paid/unpaid custody and intentional/grossly negligent conduct, third-party fault, contract formation and temporal applicability are outside this module. This is positive rule verification, with no defect registration or amendment proposal.
