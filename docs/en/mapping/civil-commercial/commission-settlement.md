---

## Legal source and scope

- Civil Code of the People's Republic of China, Articles 958 and 959, effective 1 January 2021.
- [Official Chinese text (Tianjin Communications Administration)](https://tjca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_20cf1a2e1b854924b5caa744c8045d1f.html)
- Repository corpus: `corpus/civil_code_contracts.md`
- Module: `CnLaw.Semantics.CivilCommercial.Contracts.CommissionSettlement`
- Namespace: `CnLaw.Semantics.CommissionSettlement`

Article 958 contains two paragraphs. Article 959 contains two sentences within a single paragraph.

## Facts and decisions

`Facts` accepts only established and mutually consistent facts. Boolean `false` means an established negative fact, not missing evidence. Missing or conflicting facts and uncertain agreement validity require further evidence or review.

The constructors `.none`, `.partDone` and `.full` of `Completion` represent no, partial and full completion, respectively.

- Article 958, paragraph 1: the commission agent directly holds rights and owes duties under the contract concluded with a third party. This does not exclude the principal's rights under other rules.
- Article 958, paragraph 2: a third-party contract, third-party nonperformance, damage to the principal and a causal link jointly trigger the statutory compensation rule. A relevant separate agreement requires review rather than automatic exemption.
- Article 959, first sentence: partial or full completion triggers the duty to pay corresponding remuneration, without determining its amount, proportion or payment deadline.
- Article 959, second sentence: independently established overdue and unpaid remuneration, together with property entrusted under the commission, triggers the special lien rule. A relevant separate agreement requires review.

`compensationAgreement` and `lienAgreement` independently represent separate agreements concerning compensation and lien rules, respectively.

`Outcome.notTriggered` means the modeled rule is not triggered; `statutoryDefault` means the statutory default rule is triggered, representing only satisfaction of special conditions in the lien branch; `reviewAgreement` means the relevant agreement requires review.

The remuneration duty and payment maturity are assessed separately. Completion does not establish overdue payment, and overdue payment does not establish completion.

## Theorem mapping

| Article | Theorem | Proposition and boundary |
| --- | --- | --- |
| 958, para. 1 | `direct_rights_and_duties_iff` | Direct rights and duties each correspond to an established contract; specific contractual terms are not decided. |
| 958, para. 2 | `compensation_basis_iff` | All four compensation facts must hold jointly. |
| 958, para. 2 | `compensation_default_iff` | The compensation basis and absence of a relevant separate agreement trigger default statutory compensation. |
| 958, para. 2 | `compensation_review_iff` | The compensation basis and a relevant separate agreement require agreement review. |
| 958, para. 2 | `compensation_not_triggered_iff` | Failure of the compensation basis leaves this rule untriggered. |
| 958, para. 2 | `no_damage_no_compensation` | No damage leaves this compensation rule untriggered. |
| 958, para. 2 | `no_causation_no_compensation` | No causal link leaves this compensation rule untriggered. |
| 959, sentence 1 | `remuneration_duty_iff` | Partial or full completion triggers corresponding remuneration; no amount or deadline is fixed. |
| 959, sentence 1 | `no_completion_no_remuneration` | No completion leaves this sentence's remuneration duty untriggered. |
| 959, sentence 2 | `lien_basis_iff` | Overdue payment, unpaid remuneration and entrusted property are jointly required. |
| 959, sentence 2 | `lien_default_iff` | All three conditions and no relevant separate agreement satisfy the special lien conditions. |
| 959, sentence 2 | `lien_review_iff` | All three conditions and a relevant separate agreement require agreement review. |
| 959, sentence 2 | `lien_not_triggered_iff` | Failure of the special conditions leaves this rule untriggered. |
| 959, sentence 2 | `not_overdue_no_special_lien` | Payment not overdue leaves the special lien rule untriggered. |
| 959, sentence 2 | `paid_no_special_lien` | No unpaid remuneration leaves the special lien rule untriggered. |
| 959, sentence 2 | `other_property_no_special_lien` | Other property does not satisfy the special lien conditions. |
| 958–959 | `compensation_agreement_independent` | Changing only the compensation agreement leaves direct rights and duties, remuneration and lien decisions unchanged. |
| 958–959 | `lien_agreement_independent` | Changing only the lien agreement leaves direct rights and duties, compensation and remuneration decisions unchanged. |
| 958–959 | `positive_witness` | A concrete non-vacuous positive case establishes direct rights and duties, statutory compensation, remuneration and special lien conditions. |
| 958–959 | `agreement_witness` | Separate and simultaneous agreement flags demonstrate independent agreement-review outcomes. |
| 958–959 | `negative_witness` | Concrete boundaries for no contract, no nonperformance, no damage, no causation, no completion, full completion, no overdue payment, paid remuneration and other property. |

## Exclusions and boundaries

The model does not quantify remuneration or compensation, determine agreement validity or specific contractual effects, or equate satisfaction of special conditions with establishment or enforcement of a complete lien.

General lien requirements, including lawful possession, limitations, enforcement procedures and priority, are outside this module. Failure to trigger a modeled rule does not exclude other legal grounds.

Article 955 price deviations and difference compensation, and Article 957 deposit procedures, are excluded.

## Verification command

`lake env lean CnLaw/Semantics/CivilCommercial/Contracts/CommissionSettlement.lean`
