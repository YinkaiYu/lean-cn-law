## Civil Code Article 777: Mid-performance changes and attribution of rework loss (#1561)

[The official Chinese text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), Article 777, was checked verbatim against [corpus line 1107](../../../../corpus/civil_code_contracts.md#L1107):

> 第七百七十七条 定作人中途变更承揽工作的要求，造成承揽人损失的，应当赔偿损失。

Working translation, not an official English text: where the ordering party changes the requirements for the contracted work during performance and thereby causes loss to the contractor, the ordering party shall compensate that loss. The Civil Code was adopted on 28 May 2020 and took effect on 1 January 2021. The [model](../../../../CnLaw/Semantics/CivilCommercial/Contracts/WorkChangeLoss.lean) concerns one contract for work, one change of requirements and one rework loss item under that version. Temporal applicability, the contractual relationship and all findings require external determination.

| Statutory element or verification boundary | Model symbols and meaning | Universal proofs and acceptance witnesses |
|---|---|---|
| Ordering party changes requirements during performance | `qualifyingChange`: finding on the actor, changed requirements and timing | `no_qualifying_change`, `compensation_iff` |
| Thereby causes the contractor loss | `causation`: attribution of this rework loss to the same change; `reworkLossFen`: assessed loss for this item, in integer fen | `known_values_iff`, `no_causation`, `assessed_amount`, `amount_bounded_by_loss` |
| Compensation for the loss | `resolve`, `compensationFen`: this Article 777 item only; positive compensation, assessed zero loss and failed conditions have distinct outcomes | `compensation_iff`, `assessed_zero`, `one_fen_exact` |
| Expenditure already established as unrelated does not enter this item | `unrelatedExpenseFen`: accepts only externally established unrelated expenditure | `unrelated_expense_invariant`: any two such expenditures leave the full outcome and amount unchanged |
| Missing evidence, conflicting findings and pending assessment remain distinct | `Finding.missing`, `conflicting`, `awaitingAssessment`; `ReviewFlags` preserves simultaneous categories | Three `missing_*`, three `conflicting_*`, three `assessment_*` proofs, `amount_none_iff`, `review_nonempty` |
| RMB 800 / RMB 200, zero / one fen, and satisfiable premises | `acceptanceFacts`, `demoOutput` | `acceptance_switches`, `acceptance_boundaries`, `missing_differs_from_zero`, `nonvacuous_witnesses` |

`qualifyingChange = known false` means that the change fails this article's conditions, for example because it preceded performance; it does not assert that no change occurred at all. The causal field always concerns the same change, so changing the timing classification does not change its meaning. Unresolved contradictory evidence must be supplied as `conflicting`, not resolved by selecting either Boolean value.

The evaluator requires all three findings to be settled before returning a definite amount. A known negative finding together with another unresolved finding therefore still returns review, not a definite zero award. `known 0` is an assessed zero loss; `missing` means that loss evidence is absent. Pending factual evaluation, valuation or judicial assessment does not authorize an arbitrary reduction percentage. The 80000-fen input is an assessed example, not a statutory fixed amount, cap or total contractual liability. Classification as unrelated is also external; disputed loss cannot simply be placed in that field.

This verifies the existing rule and adds no defect or amendment proposal. Article 778 assistance, notice and termination, Article 782 remuneration maturity, Article 787 termination at will, other loss items and adjustments under general damages rules are outside scope. A zero amount for this item does not reject other causes of action.
