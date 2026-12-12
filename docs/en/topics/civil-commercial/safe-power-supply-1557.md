---

### Civil Code Article 651: Separate Verification of Safe Supply and Causal Loss

The [rule module](../../../../CnLaw/Semantics/CivilCommercial/Contracts/SafePowerSupply.lean) implements [#1557](https://github.com/lean-cn-law/lean-cn-law/issues/1557). The [official text](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) and `corpus/civil_code_contracts.md`, line 707, were checked on 12 December 2026 for the Civil Code effective from 1 January 2021. The 30 public theorems verify the existing rule and add no legislative defect or amendment proposal.

National power quality requirements and applicable valid terms are assessed externally. Compliance requires both; an established violation on either side remains a violation if there is no conflicting finding, including when evidence on the other side is missing. Verified absence of additional terms is distinct from missing agreement evidence. Performance status is independent of loss and causation; neither zero loss nor an unrelated loss turns a violation into compliance.

Holding national noncompliance, contractual compliance and a loss of **800 CNY = 80,000 fen** fixed, only the causation input changes:

| Causation finding | Local conclusion under Article 651 | Supply status |
|---|---|---|
| The violation caused this loss | Compensation duty established; assessed loss 80,000 fen | Violated |
| This loss is unrelated to the violation | This Article's compensation trigger is absent | Violated |
| Causation evidence is missing | Preserve missing evidence; no definite amount | Violated |
| Causation evidence conflicts | Preserve the conflict for review | Violated |

Where violation and causal loss are established, missing amount evidence and pending external assessment produce distinct unresolved-amount outcomes while retaining the duty. Neither defaults to zero. Explicit conflicts take priority: full compliance paired with causal breach, or zero monetary loss paired with an affirmative finding of that causal loss, prevents automatic attribution. Without conflicting evidence, one established negative prerequisite yields only a local non-trigger conclusion. Universal theorems cover every positive integer amount in fen; witnesses cover zero, one fen, absent additional terms, violations on either or both sides, and all four liability outcomes.

**Boundaries:** 800 CNY is an acceptance input, not a statutory fixed sum or automatic judicial award. Final damages, foreseeability, mitigation, contributory fault, other defenses and payment require separate handling; partial attribution requires the externally assessed attributable loss. `notTriggered` is not general immunity. The program does not infer national technical thresholds, applicable versions or contractual validity. Article 652 interruption notice and Article 653 repairs (#1386) are excluded. See the [bilingual legal mapping](../../mapping/civil-commercial/safe-power-supply-1557.md) for all declarations.
