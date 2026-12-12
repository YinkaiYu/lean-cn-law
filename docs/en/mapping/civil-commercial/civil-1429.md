## Damage to or loss of leased property (`CnLaw/Semantics/CivilCommercial/Contracts/LeaseCasualty.lean`)

[Civil Code Art. 729](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html), effective 1 January 2021. See the [contracts corpus](../../../../corpus/civil_code_contracts.md). Assume an applicable lease. Inputs distinguish damage or loss, attribution of its cause to the lessee, and whether that event defeats the contractual purpose.

| Rule and scope | Model | Theorems |
| --- | --- | --- |
| First clause, eligibility to request reduced rent or nonpayment, without quantifying relief | `rentRequest` | `rent_iff`, `rent_independent_of_purpose` |
| Second clause, positive termination screen restricted to established non-attribution | `termination` | `termination_iff`, `purpose_switch`, `partial_and_total_examples` |
| Missing event evidence, intact property, uncertain causation or preserved purpose | `assess` | `missing_event`, `intact_excludes_both`, `missing_purpose`, `purpose_preserved` |
| Missing, disputed or established attribution to the lessee | `Finding.review` | `unresolved_cause`, `attributable_review` |

The second clause does not repeat the attribution language of the first. If the event defeats the purpose but attribution is unknown, disputed or established against the lessee, termination awaits legal review. The equivalence in `termination_iff` describes positive model outputs only. It does not establish a statutory prerequisite of rent relief for termination.
