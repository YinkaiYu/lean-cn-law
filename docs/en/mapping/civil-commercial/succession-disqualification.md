## Disqualification from inheritance and testamentary gifts

### Sources and module

- [PRC Civil Code](https://ipc.court.gov.cn/zh-cn/news/view-371.html), Article 1125, all three paragraphs; adopted on 28 May 2020 and effective from 1 January 2021.
- [SPC Interpretation (I) on the Succession Book of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/282091.html), Articles 5–9, Judicial Interpretation No. 23 of 2020.
- [SPC Provisions on the Temporal Effect of the Civil Code](https://www.court.gov.cn/zixun/xiangqing/282051.html), Article 13, Judicial Interpretation No. 15 of 2020.
- Repository corpus: [civil_code_succession.md](../../../../corpus/civil_code_succession.md#L31-L45).
- Generated anchor: `CnLaw.Generated.CivilCodeSuccession.sec_1125`.
- Semantic module: [Disqualification.lean](../../../../CnLaw/Semantics/CivilCommercial/Succession/Disqualification.lean).
- Theorem namespace: `CnLaw.Semantics.Succession.Disqualification`.

This module supplements the single-ground, combined-Boolean `retainsRight` model in [Basic.lean](../../../../CnLaw/Semantics/CivilCommercial/Succession/Basic.lean). It does not replace the existing inheritance distribution engine.

### Factual premises and rules

Applicability of the current rules and the claimant's legal capacity as an heir or legatee are established externally. The two rights are assessed separately.

| Input | Statutory ground |
|---|---|
| `intentionalKilling` | Paragraph 1(1): intentional killing of the decedent |
| `estateRivalKilling` | Paragraph 1(2): killing another heir to compete for the estate |
| `abandonmentOrSevereAbuse` | Paragraph 1(3): abandonment of the decedent or serious abuse of the decedent; the seriousness requirement concerns abuse |
| `seriousWillTampering` | Paragraph 1(4): serious forgery, alteration, concealment or destruction of a will |
| `seriousWillInterference` | Paragraph 1(5): serious use of fraud or coercion to compel or obstruct the decedent in making, changing or revoking a will |

Each input concerns whether the complete statutory ground is established, not merely whether an underlying act occurred.

Items (3)–(5) each have three separate exception facts: genuine repentance, forgiveness expressed by the decedent, and subsequent designation as an heir in the decedent's will. Repentance and at least one of the latter two facts are required.

A single expression of forgiveness may cover multiple grounds if its scope is established externally. Coverage of other grounds is not presumed. Where multiple acts fall under one item, the exception facts must cover the relevant acts; individual incidents are not separately modelled.

The paragraph 2 exception does not apply to legatees. Neither of the two absolute grounds is subject to that exception for either claimant type.

`Fact.yes`, `Fact.no` and `Fact.unknown` represent established presence, established absence and unresolved status, respectively. Unresolved conflicting evidence is also represented as unknown.

`loss1125` returns:

- `yes`: loss of the relevant right under Article 1125.
- `no`: no loss of that right under Article 1125.
- `unknown`: the available inputs do not determine whether the right is lost.

Three-valued logic prevents irrelevant uncertainty from blocking an independently established sufficient condition. An unresolved conduct fact may be cleared by an independently established exception covering that conduct. Otherwise, unknown conduct must not be equated with established absence.

### Judicial interpretation and temporal scope

Article 5 of Succession Interpretation (I) concerns judicial determination of disputes between heirs over disqualification. The model does not replace adjudication.

Article 6 permits assessment of serious abuse by reference to duration, means, consequences and social impact. Criminal prosecution is not a necessary condition for disqualification based on serious abuse.

Article 7 expressly covers both completed and attempted intentional killing of the decedent by an heir. Both are included in the first-ground input for heirs. Whether the interpretation extends to attempted killing by legatees is not independently determined here.

Article 8 concerns testamentary designation despite an absolute ground and the validity of the will. The model determines disqualification only, not the invalidity of all or part of a will.

Article 9 establishes a sufficient seriousness condition under item (4): the specified interference with a will harms the interests of an heir lacking both capacity for work and a source of livelihood, thereby causing hardship. This is not an exhaustive definition of seriousness. The seriousness assessment remains external.

Paragraph 1 of Article 13 of the temporal-effect provisions applies Article 1125(1) and (2) to disputes involving an heir's pre-Code conduct under items (4) or (5). Paragraph 2 applies Article 1125(1) and (3) to disputes involving a legatee's pre-Code conduct under paragraph 1.

Applicability of the current rules is a premise of this model. It neither extends these retroactive rules to other circumstances nor independently resolves temporal applicability.

### Theorem mapping

| Theorem | Premises and conclusion |
|---|---|
| `exception_yes_iff` | For every relative-ground record, the exception is established exactly when repentance is established and at least one of forgiveness and subsequent testamentary designation as an heir is established. Paragraph 2. |
| `exception_no_iff` | The exception is conclusively unavailable exactly when repentance is conclusively absent or both forgiveness and subsequent designation are conclusively absent. Paragraph 2. |
| `heir_ground_lost_iff` | A relative ground conclusively disqualifies an heir exactly when the complete statutory conduct ground is established and its own exception is conclusively unavailable. Paragraphs 1 and 2. |
| `heir_ground_clear_iff` | A relative ground conclusively does not disqualify an heir exactly when its conduct is conclusively absent or its own exception is established. Paragraphs 1 and 2. |
| `heir_ground_pending_iff` | The relative-ground decision for an heir remains unresolved exactly when neither the conclusive disqualification condition nor the conclusive clearance condition is satisfied. |
| `legatee_ground_unchanged` | For every relative-ground record, the legatee's ground-level disqualification status equals the conduct status regardless of the three exception facts. Paragraph 3. |
| `loss_yes_iff` | For every claimant type and factual combination, overall disqualification is established exactly when at least one of the two absolute grounds or three role-adjusted relative grounds conclusively disqualifies the claimant. |
| `loss_no_iff` | For every claimant type and factual combination, no disqualification under Article 1125 is established exactly when all five grounds conclusively do not disqualify the claimant. |
| `loss_pending_iff` | For every claimant type and factual combination, overall disqualification remains unresolved exactly when no ground conclusively disqualifies the claimant and not all grounds are conclusively cleared. |
| `absolute_priority` | If either absolute ground is established, the claimant loses the relevant right regardless of claimant type, other conduct or exception facts. |
| `heir_loss_iff` | An heir conclusively loses the right of inheritance exactly when either absolute ground is established or at least one relative conduct ground is established with its own exception conclusively unavailable. |
| `legatee_loss_iff` | A legatee conclusively loses the right to receive a testamentary gift exactly when at least one of the five complete statutory grounds is established. Paragraph 3. |

The six private auxiliary theorems establish the definite branches of three-valued disjunction, conjunction and negation. They make no independent legal claims.

### Boundary examples

- Concurrent conduct under items (3) and (4) is separately excused through forgiveness and subsequent testamentary designation. Neither ground disqualifies the heir.
- Forgiveness for item (3) cannot replace repentance for item (4). An established item (4) ground without its exception still disqualifies the heir.
- Clearance of one relative ground does not establish overall clearance while repentance for another remains unresolved.
- Either established absolute ground is decisive despite other unresolved or excused grounds.
- Identical forgiven conduct can produce different outcomes for an heir and a legatee.
- Unresolved conduct under item (1) or item (5) is not treated as absent.
- When all conduct grounds are conclusively absent, irrelevant exception facts need not be established.
- Neither forgiveness nor subsequent designation substitutes for repentance. They are alternative routes to satisfying the other exception requirement.
- Item (5), established independently and without its exception, is also sufficient to disqualify an heir.

### Limitations

The model does not determine evidential credibility, seriousness, genuine repentance, the scope of forgiveness, the legal effectiveness of testamentary designation or specific temporal facts.

It excludes the validity of all or part of a will, procedural outcomes of inheritance disputes, case-specific judicial discretion, representation in succession, estate shares, and acceptance or renunciation of inheritance or testamentary gifts.

No disqualification under Article 1125 means only that this statutory obstacle is excluded. It does not establish acquisition of estate property.

The theorems establish universal properties of the formalized rules, not the facts or adjudicated outcome of any individual case.
