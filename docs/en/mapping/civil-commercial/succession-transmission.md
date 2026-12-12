---

## Transmission of inheritance and accepted legacy rights: Civil Code Art. 1152 and Succession Interpretation (I) Art. 38

### Authorities and module

- Civil Code of the People's Republic of China, Art. 1152, effective 1 January 2021. [Official text](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958939.html).
- Supreme People's Court Interpretation (I) on Book VI (Succession) of the Civil Code, Art. 38, Fa Shi [2020] No. 23, effective 1 January 2021. [Official SPC text](https://www.court.gov.cn/zixun/xiangqing/282091.html).
- Corpus: `corpus/civil_code_succession.md`, line 163; `corpus/civil_code_succession_interp1.md`, line 107.
- Article anchors: `CnLaw.Generated.CivilCodeSuccession.sec_1152` and `CnLaw.Generated.CivilCodeSuccessionInterp1.sec_38`.
- Module: `CnLaw/Semantics/CivilCommercial/Succession/Transmission.lean`.
- Namespace: `CnLaw.Semantics.SuccessionTransmission`.

### Distinct statutory routes

Under Art. 1152, where an heir dies after succession opens but before the estate is divided, without having renounced the inheritance, the estate that the heir should inherit passes to that heir's heirs, unless the will provides otherwise.

Under Interpretation (I), Art. 38, where a legatee declares acceptance of the legacy after succession opens and dies before division of the estate, the legatee's right arising from acceptance of the legacy passes to the legatee's heirs.

The two routes share a temporal window but differ in their conduct requirements and transmitted objects. An heir's non-renunciation cannot substitute for a legatee's affirmative acceptance. Transmission of an accepted legacy right does not itself establish that ownership of a specific bequeathed asset has already been acquired.

The testamentary exception in Art. 1152 is not mechanically imported into Art. 38. Any effect of a will on the legatee's eligibility or the subsistence of the legacy right requires separate assessment.

### Facts and outcomes

| Input | Meaning |
|---|---|
| `OpeningDeath` | The ordering of the opening of the original succession and the intermediate beneficiary's death, or confirmation that succession has not opened or that the beneficiary remains alive. |
| `EventOrder` | Before, simultaneous, after, established events with unresolved ordering, or missing necessary evidence. |
| `DivisionEvidence` | Confirmed absence of division at death, a recorded ordering of death and division, or missing division evidence. |
| `WaiverEvidence` | Established non-renunciation as of death, effective renunciation, or missing evidence. |
| `Arrangement` | Established absence of an applicable alternative testamentary arrangement, an applicable alternative arrangement, or missing evidence. Used only for Art. 1152. |
| `AcceptanceEvidence` | A recorded declaration of acceptance with its ordering relative to opening and death, established absence of effective acceptance, or missing evidence. |

Eligibility, subsistence of the relevant right, and legal requirements concerning the form and timeliness of declarations are externally established. The module separately checks event ordering and does not resolve inconsistent factual records.

`same` means established simultaneity, not merely occurrence on the same calendar day. Any applicable Art. 1121 presumption of death order must be resolved externally.

`estateToHeirs` denotes transmission of the estate that the intermediate heir should inherit to that heir's heirs. `acceptedLegacyRightToHeirs` denotes transmission of the intermediate legatee's accepted legacy right to that legatee's heirs.

`testamentaryException` excludes the default transmission under Art. 1152 without determining the ultimate recipient. `notTriggered` excludes only the relevant route modeled here. `orderUnclear` and `needsEvidence` distinguish unresolved ordering from missing necessary evidence.

For conjunctive conditions, established failure takes priority over unresolved evidence. In the absence of an established blocker, missing evidence takes priority over unresolved ordering. The testamentary exception is assessed only after the remaining Art. 1152 conditions are satisfied.

### Theorem mapping

All theorems below belong to the namespace identified above.

| Lean theorem | Premises and conclusion | Authority |
|---|---|---|
| `strictly_before_iff` | For every event order, the strict-before condition is met iff the ordering is established as before. | Shared temporal conditions |
| `both_met_iff` | For any two gates, their conjunction is met iff both gates are met. | Conjunctive conditions |
| `both_not_met_iff` | A conjunction is established as unmet iff at least one gate is established as unmet. | Blocking conditions |
| `both_comm` | Exchanging the two gates preserves their conjunction result. | Evidence conjunction |
| `both_pending_priority` | Combining missing evidence with any gate remains missing unless that gate is unmet; combining unresolved ordering with any gate remains unresolved ordering unless that gate is unmet or missing. | Evidence boundaries |
| `opening_met_iff` | The opening condition is met iff original succession opens strictly before the intermediate beneficiary's death. | Art. 1152; Interpretation Art. 38 |
| `division_met_iff` | The division condition is met iff the relevant estate is undivided at death or death strictly precedes division. | Art. 1152; Interpretation Art. 38 |
| `window_met_iff` | The shared temporal window is met iff both the opening and division conditions above are met. | Art. 1152; Interpretation Art. 38 |
| `waiver_met_iff` | The non-renunciation condition is met iff non-renunciation is established. | Art. 1152 |
| `acceptance_met_iff` | The acceptance condition is met iff acceptance is recorded, opening precedes the declaration, and the declaration precedes death. | Interpretation Art. 38 |
| `heir_outcome_transfer_iff` | All remaining conditions are met and no applicable alternative testamentary arrangement exists iff estate transmission is returned. | Art. 1152 |
| `heir_outcome_exception_iff` | All remaining conditions are met and an applicable alternative testamentary arrangement exists iff the testamentary exception is returned. | Art. 1152 |
| `legacy_outcome_transfer_iff` | All legatee-route conditions are met iff transmission of the accepted legacy right is returned. | Interpretation Art. 38 |
| `heir_transfer_iff` | Opening precedes death, the estate is undivided at death or division follows death, non-renunciation is established, and no applicable alternative testamentary arrangement exists, iff estate transmission is returned. | Art. 1152 |
| `heir_exception_iff` | The temporal window is met, non-renunciation is established, and an applicable alternative testamentary arrangement exists iff the testamentary exception is returned. | Art. 1152 |
| `legacy_transfer_iff` | The shared temporal window is met and the recorded effective acceptance lies strictly between opening and death iff transmission of the accepted legacy right is returned. | Interpretation Art. 38 |
| `division_representations_equivalent` | For arbitrary remaining inputs, established absence of division at death and established death before division produce identical outcomes within each route. | Art. 1152; Interpretation Art. 38 |
| `heir_never_legacy` | No heir-route input produces transmission of an accepted legacy right. | Distinct transmitted objects |
| `legacy_never_heir_outcome` | No legatee-route input produces estate transmission under Art. 1152 or its testamentary exception. | Distinct statutory routes |
| `chronology_boundaries` | Earlier or simultaneous death relative to opening, unopened succession, a living beneficiary, and division before or simultaneous with death fail the window. With opening established before death, later division and absence of division at death both satisfy it. | Art. 1152; Interpretation Art. 38 |
| `acceptance_chronology_boundaries` | With a valid death window fixed, acceptance before or simultaneous with opening, or simultaneous with or after death, does not trigger transmission; acceptance strictly between opening and death does. | Interpretation Art. 38 |
| `evidence_boundaries` | Concrete cases distinguish unresolved ordering, missing evidence, and established blockers. An unestablished testamentary arrangement cannot be treated as absent; established renunciation or absence of effective acceptance can block the corresponding route. | Evidence boundaries |
| `role_and_exception_boundaries` | With a valid death window fixed, separate cases distinguish non-renunciation from absence of effective acceptance, and renunciation from effective acceptance. The testamentary exception is returned only when the remaining heir-route conditions are met. | Art. 1152; Interpretation Art. 38 |

### Scope limitations

- The module does not duplicate the representation of inheritance by representation or presumptions of death order in `Basic.lean`, or the acceptance-period calculations in `LegacyAcceptance.lean`.
- It does not determine the commencement, expiration or holiday adjustment of the Art. 1124 period, or independently establish the legal effectiveness of an acceptance declaration.
- It does not determine the intermediate beneficiary's heirs, their eligibility or priority, individual shares, or estate amounts.
- It does not determine testamentary validity, the content of alternative testamentary arrangements, title to specific bequeathed assets, the effects of partial division, or other succession routes following death.
- Inputs concern the relevant estate and presuppose the necessary consistency review of the factual record. The enumerated model does not replace legal or evidentiary adjudication.

The theorems establish rule effects and boundaries within the stated factual model. They do not purport to establish a legislative defect.
