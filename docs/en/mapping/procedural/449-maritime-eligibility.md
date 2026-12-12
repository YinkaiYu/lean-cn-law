## Who may inspect or value a vessel

[Article 86 of the Special Maritime Procedure Law of the PRC](https://www.gqb.gov.cn/node2/node3/node5/node9/node110/userobject7ai1383.html) (promulgated 1999-12-25, effective 2000-07-01) appears in Chapter VIII, Section 1 on ship collisions. Its [national skeleton](../../../../CnLawNational/S/Procedural/S005.lean) ID is `cn_09_005#art86`. [Norm entry `i_111`](../../../../CnLawNational/N/Procedural/S005/Part001.lean#L119) records both sentences separately. [Article 60 of the SPC interpretation](https://njhsfy.gov.cn/zh/service/detail/id/330.html) (Fa Shi [2003] No. 3, [effective 2003-02-01](https://www.sdcourt.gov.cn/qdhsfy/spgk/sszn31/sszy4575/774849/index.html)) extends Article 86 to other maritime and maritime commercial cases requiring vessel inspection or valuation. It leaves the relationship between the two qualifications open.

The [Lean model](../../../../CnLaw/Semantics/Procedural/Maritime/MaritimeEligibility.lean) assumes Article 86 applies and fixes one institution or individual, task and time. A denotes state authorization and P professional qualification. The first sentence is read as offering two routes, A or P. The second specifies when the maritime court must reject that provider’s inspection or valuation conclusion. The literal hypothesis negates each condition separately (¬A or ¬P). The comparison negates the two routes together (¬A and ¬P). A “No” in either exclusion column leaves the court’s ultimate acceptance open.

| A | P | Meets first sentence | Literal exclusion | Joint absence exclusion |
|---|---|---|---|---|
| No | No | No | Yes | Yes |
| Yes | No | Yes | Yes | No |
| No | Yes | Yes | Yes | No |
| Yes | Yes | Yes | No | No |

- `four_cases` reproduces the table. By `overlap_iff`, the provider meets the first sentence and triggers literal exclusion exactly when one qualification is confirmed present and the other confirmed absent. The sentences address different questions, so this does not establish simultaneous duties to accept and reject.
- `requirement_spec`, `literal_spec` and `joint_absence_spec` cover all nine evidence states. With one fact unknown (`none`) and the other present, the requirement is met, literal exclusion is pending and joint absence is ruled out. With the other absent, the requirement is pending, literal exclusion applies and joint absence is pending. With both unknown, all three results are pending.
- By `disagreement_iff`, on any externally supplied domain the exclusions differ exactly when at least one single-qualification row is feasible. If authorization implies qualification, this rules out only the authorization-only row. Mutual implication eliminates disagreement. By `both_outside_current_rules`, the interpretation kernel keeps the unverified literal hypothesis and the counterfactual comparison outside the current rule set.

**Sources checked on 2026-12-12.** Searches of SPC, maritime court, transport ministry and market regulator publications for vessel inspection, valuation, state authorization and professional qualification identified no direct answer in the provisions checked for conclusions by a provider with just one qualification.

- [Vessel Inspection Administration Provisions, Arts. 7 and 9](https://xxgk.mot.gov.cn/gz/202112/t20211224_3632838.html) (effective 2016-05-01) address the institution’s approved scope and individual inspectors’ credentials separately. Combining these would mix two providers.
- [Asset Appraisal Law, Arts. 3 and 28](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4a57124de6414b9eb2db48bfcdaef0c3.html) (effective 2016-12-01) distinguishes voluntary and statutory appraisals. The latter require the institution to assign at least two appraisers in the relevant professional category. Whether a vessel valuation falls within that category of appraisal requires separate review.
- [SPC Provisions on Evidence in Civil Litigation, Arts. 32 and 40(1)(1)](https://www.court.gov.cn/zixun/xiangqing/212721.html) (2019 revision, effective 2020-05-01) address expert selection and requests for a fresh examination when the expert lacks the requisite qualification. Applicability of the expert examination rules must be established separately.
