## Whole-Statute Structure and Organisation-Size Thresholds under the Trade Union Law

The [Trade Union Law](https://www.mohrss.gov.cn/xxgk2020/fdzdgknr/zcfg/fl/202011/t20201102_394624.html) (adopted April 3, 1992 by the Fifth Session of the Seventh National People's Congress, amended in 2001, 2009 and 2021, with the 2021 text in force since January 1, 2022) has 7 chapters and 58 articles. Chapter 1 General Provisions (articles 1 to 9), Chapter 2 Trade Union Organisations (articles 10 to 19), Chapter 3 Rights and Obligations of Trade Unions (articles 20 to 35), Chapter 4 Grassroots Trade Union Organisations (articles 36 to 42), Chapter 5 Funds and Property of Trade Unions (articles 43 to 49), Chapter 6 Legal Liability (articles 50 to 56), Chapter 7 Supplementary Provisions (articles 57 to 58).

[`TradeUnionLawFull.lean`](../../../../CnLaw/Semantics/Social/TradeUnions/TradeUnionLawFull.lean) encodes the article intervals of all seven chapters as computable structure, proving that articles 1 to 58 map one-to-one onto the chapter intervals with no gap and no overlap (`articles_covered`, `chapters_contiguous`, `every_article_has_chapter`, `boundary_articles`), and connects the 58 generated structural skeletons to the shape proofs (`skeleton_endpoints`, `skeleton_single_source`).

### Division of labour with the existing topical modules

Five modules under `CnLaw/Semantics/Social/TradeUnions/` cover specific provisions; this module supplies the whole-statute structure and the remaining computable provisions:

| Module | Provisions covered |
|---|---|
| `Committee.lean` | Article 11 paragraph 1 (membership numbers and forms of organisation) |
| `Transfer.lean` | Article 18 paragraph 1, Article 52 paragraph 1 (job transfer and retaliation) |
| `Funds.lean` | Article 43 paragraph 1 items (1) and (2) (membership dues and the two-percent contribution) |
| `PaymentOrder.lean` | Article 44 (payment order and enforcement) |
| `Remedies.lean` | Article 53 items (1) and (2) (reinstatement and twice annual income) |
| This module | Articles 14, 16, 17, 18 paragraph 2, 19, 41, 51, 55, plus the whole-statute structure |

Those five modules import only `CnLaw.Kernel.Basic`, so their article numbers were previously asserted by file-header comments alone. This module pins the locations with the skeleton's paragraph and item counts: Article 11 has five paragraphs and carries a discretion tag (`committee_module_article_shape`), Articles 18 and 52 have two paragraphs each (`transfer_module_article_shape`), Article 43 has three paragraphs with five items under paragraph 1 (`funds_module_article_shape`), Article 44 is a single tagged paragraph (`payment_order_module_article_shape`), and Article 53 is a single paragraph with two items (`remedies_module_article_shape`). The six covered articles sit in Chapters 2, 5 and 6 (`covered_articles_chapters`); the remaining 52 articles have no topical semantic model yet (`uncovered_article_count`).

### Two bases that cannot be substituted for each other

Article 11 uses **membership count** (twenty-five) as its threshold base, while Article 14 uses **staff count** (two hundred). Members are the part of the staff that joined voluntarily, so two hundred staff do not imply twenty-five members. Article 14 reads "the **trade union** of an enterprise, public institution or social organisation with two hundred or more staff may appoint a full-time union chair", so an established union is a precondition; where no union exists the article does not apply.

Hence "two hundred staff and twenty-four members" is a consistent combination: the Article 14 size condition is met while the Article 11 duty to establish a grassroots committee is not triggered (`two_hundred_staff_twenty_four_members`, `member_base_is_not_staff_base`). Below twenty-five members Article 11 offers three parallel options — establish separately, establish jointly, or elect one organiser — rather than a duty; the two branches are exclusive and exhaustive (`committee_regime_exhaustive`, `committee_regime_exclusive`), twenty-four members trigger no duty (`committee_not_required_at_24`) and twenty-five do (`committee_required_at_25`). The "may" in Article 14 is an authorisation, not a duty: 199 staff fail the size condition (`chair_not_at_199`), and without an established union no size triggers it (`chair_requires_union`).

### Threshold arithmetic for terms, proposals and recall

Article 16 makes the term an **enumeration** rather than an interval: a grassroots committee serves three or five years (`grassroots_terms_are_two`), four years is not a lawful term (`grassroots_term_four_not_listed`), and local federations and industrial unions serve five years (`higher_term_is_five`), which happens to be one of the grassroots options (`higher_term_is_a_grassroots_option`); the overlap is not a conflict.

Article 17 requires a proposal by "one third or more" of the members, inclusive, so the threshold rounds up (`proposalThreshold`): one member suffices out of three (`proposal_at_3`), two out of four (`proposal_at_4`), thirty-four out of one hundred (`proposal_at_100`). The threshold really reaches one third (`proposal_threshold_suffices`) and is minimal — one member fewer falls short (`proposal_threshold_tight`); it divides exactly when the membership is a multiple of three (`proposal_threshold_exact_on_multiples`).

Article 18 paragraph 2 requires "more than half" of all members or all delegates, which excludes exactly half, so the threshold is half plus one (`recallThreshold`): one out of one (`recall_at_1`), two out of two (`recall_at_2`), fifty-one out of one hundred (`recall_at_100`). The threshold is a strict majority (`recall_is_strict_majority`) and is minimal (`recall_is_minimal`).

### Two extension bases under Article 19

Article 19 uses two formulations: for full-time officers the contract is extended "for a period equivalent to the tenure", and for part-time officers "until the term expires". When the term is served in full, the tenure length equals the remaining term, so both formulations yield the same extension (`extensions_agree_when_term_served`). On early departure the full-time "tenure" shortens with the departure while the part-time "expiry of the term" does not move, and the two diverge (`extensions_diverge_on_early_departure`).

The part-time branch is fully characterised as follows: where the remaining contract is shorter than the term it extends to the term's expiry (`part_time_extends_when_shorter`), otherwise the original term stands (`part_time_keeps_when_longer`), and in no case does the extension shorten the original term (`part_time_never_shortens`). How the endpoint of a tenure is determined is a finding to be established — union rules and case facts may already fix it — so this module states only the arithmetic and does not register the difference in wording as a legislative defect.

### Cross-references and remaining computable provisions

Article 51 refers to Article 3 (the right to join and organise unions) and Article 12 (establishment requires approval by the higher union, which may send personnel to assist), and the two referenced substantive provisions sit in Chapters 1 and 2 (`art51_cites_across_chapters`), with all cited numbers inside the statute (`art51_cited_in_range`). Article 55 refers to Article 47 (funds and property may not be misappropriated, diverted or arbitrarily reallocated), which belongs to Chapter 5 (`art55_cites_art47`). Article 38 refers to Articles 36 and 37, all three in Chapter 4 (`art38_cites_same_chapter`). The protection in Article 19 and the remedy in Article 53 sit in Chapters 2 and 6 (`protection_and_remedy_in_different_chapters`).

Article 41 paragraph 2 allows part-time members of a grassroots committee to spend at most three working days per month on union meetings or work (`three_days_within`), and four working days exceed the cap (`four_days_beyond`). Article 58 provides that the Law takes effect on the date of promulgation and repeals the Trade Union Law promulgated by the Central People's Government on June 29, 1950 (`prior_law_predates_current`); Article 57 delegates the implementing rules for agency unions to the All-China Federation of Trade Unions together with the relevant state organs (`agency_union_rules_delegated`).

Whether a union exists, the membership roll, the total wage bill, the start and end of a tenure, and what counts as "without justified reason" or "serious circumstances" are all established externally and are not modelled here.
