# Formalization Roadmap for the PRC Legal System

Bridges undergo structural simulation before ground is broken. Microchips undergo formal circuit verification before tape-out. Spacecraft undergo wind-tunnel and digital-twin trials before launch. Yet the statutory legal system governing workplace contracts, annual taxes, family succession, corporate governance, and personal liberty for 1.4 billion people has long lacked an open, rigorous, machine-verified pre-enactment safeguard.

As China's first open-source initiative to formalize statutory law in Lean 4 with machine-checked verification, **LEAN-CHINA-LAW** is building that infrastructure from the ground up. This is not a distant blueprint on paper—**Phase I has already proven the entire pipeline end to end**: we ingested 6 verbatim authoritative texts (284 articles), proved 91 strict theorems inside a pure mathematical theorem prover, pinpointed deep hidden traps ("earn 1 RMB more in monthly salary and lose 240,000 RMB in severance," "receive 1 RMB more in annual bonus and lose up to 87,999.45 RMB after tax," and "a logical deadlock when childless spouses perish together"), and mathematically verified ahead of time that concrete draft amendments eliminate every cliff completely.

That is only the prologue. Across four clear, pragmatic, and ambitious stages, we will extend this battle-tested methodology across the broader edifice of PRC statutory law.

![Watercolor architectural panorama progressing from three everyday-law cornerstones to the full statutory edifice of PRC law](../../site/figures/roadmap-horizon.jpg)

---

## I. Four-Stage Evolution Blueprint

![Four-stage roadmap milestone overview for formalizing the PRC legal system](../../site/figures/en/roadmap-timeline.svg)

| Stage | Core Coverage | Key Capability Leap | Societal & Rule-of-Law Value |
|---|---|---|---|
| **Stage I (`v0.1`, Completed)** | *Labor Contract Law*, *Individual Income Tax Law*, *Civil Code* Book VI (Succession), plus implementing regulations and judicial interpretation (6 texts, 284 articles) | Closed the full loop: verbatim corpus checks, exact modeling, defect proofs, and amendment re-verification | Published Phase-1 Public and Research Reports, proving the methodology is rigorous and practical |
| **Stage II (`v0.2`, Near-Term)** | All 7 books of the *Civil Code* (1,260 articles), plus the *Company Law*, *Enterprise Bankruptcy Law*, and *Criminal Law* General Provisions | Horizontal unification of core civil, commercial, and criminal codes, paired with automated boundary counterexample search | Covers high-risk zones in business operations, secured-creditor priority, corporate governance, and criminal sentencing |
| **Stage III (`v0.3`, Mid-Term)** | Nationwide active statutes, major administrative regulations, and the SPC/SPP judicial-interpretation network | Historical amendment timelines and system-wide cross-statute reference health checks | Traces any textual flaw to its exact historical amendment and systematically exposes dormant clauses and inter-statute conflicts |
| **Stage IV (`v1.0`, Long-Term Vision)** | An open, formally verified public foundation spanning the complete PRC statutory system | Legislative Pre-Flight stress testing for draft bills and a deterministic kernel for trustworthy Legal AI | Shifts legal error-correction ahead of enactment and ends arithmetic and citation hallucinations in Legal AI |

---

## II. Stage I (`v0.1`, Completed): Closing the Loop on Three Everyday Laws

Phase I set out to answer one foundational question using the three statutory domains closest to everyday life: **can formal mathematical theorem proving genuinely comprehend PRC statutory law and deliver results that withstand scrutiny from both legal scholars and frontline practitioners?**

Our answer is an unambiguous yes:

- **Completed**: Verbatim ingestion and cryptographic fingerprinting of 6 authoritative texts (284 articles, 410 paragraphs, 199 items). All 90 in-corpus cross-references are machine-proved live and valid, while 85 articles (29.9%) containing open-texture phrases such as "reasonable period" or "serious circumstances" are transparently reserved for human judicial discretion without mechanical overreach.
- **Completed**: 91 mathematical theorems proved in a zero-dependency pure Lean 4 kernel, cleanly distinguishing 5 technical legislative defects, 3 interpretive and regulatory gaps, and 3 trap-prone institutional asymmetries—accompanied by formally verified amendment proposals for the dual-cap severance cliff, the six annual-bonus cliffs, the simultaneous-death presumption blind spot, and same-day conflicting wills.
- **Completed**: Published the accessible [Phase-1 Public Report](../../site/en/public/phase-1.html) for general readers alongside the technical [Phase-1 Research Report](../../site/en/research/phase-1.html) for legal scholars and lawmakers, achieving unanimous convergence across four independent multi-perspective audit rounds.

---

## III. Stage II (`v0.2`, Near-Term): Unifying the Full Civil Code and Core Commercial & Criminal Law

With the methodology validated in Phase I, Stage II delivers our first major leap in scale and real-world impact—extending mathematical inspection from individual employment and family estates into the central arteries of the market economy and criminal justice:

- **Planned: Full 7-Book Unification of the Civil Code of the PRC (1,260 Articles)**
  - Expand from the completed Book VI (Succession) across General Provisions, Property Rights, Contracts, Personality Rights, Marriage and Family, and Tort Liability, linking every cross-book reference (resolving the out-of-scope pointer to Article 48 of the General Provisions flagged in Phase I).
  - **Underway: Contracts.** All 526 articles of Book III (Articles 463–988) are ingested. Exact models and boundary proofs cover Articles 586–588: the 20% cap, changed amounts through actual delivery, principal separated from double return, and the choice of deposit relief or liquidated damages. This verifies implementation of existing rules without adding a legislative-defect finding; deeper semantics for the remaining contract provisions are still planned. See the [Phase-2 research report](../../site/en/research/phase-2.html).
  - **Payment-allocation increment:** Articles 560–561 separately model valid designation, confirmed priority and exact proportional allocation between two debts, and allocation within one debt to costs, interest and principal. Checks address conservation, caps and priority while leaving legal applicability, factual determinations and settlement of remainders explicit; no legal-defect record is added.
  - **Underway: Real Rights.** All 258 articles of Book II (Articles 205–462) are ingested. The Article 278 owners' collective-voting model checks both area and headcount for participation and approval, distinguishes using from raising maintenance funds, and preserves strict-majority and inclusive 2/3 and 3/4 boundaries. It determines only numerical conditions on confirmed inputs, leaving owner counting, area sources, valid participation, meeting procedure and overall resolution validity to legal and factual review, without adding a legislative-defect finding.
  - **Underway: General Provisions.** All 204 articles of Book I (Articles 1–204) are ingested. Articles 188, 192–197 and 199 now have a whole-month absolute-time-axis model proving 21 semantic theorems on the 36-month general period, the 240-month maximum protection period, last-six-month suspension, and interruption restart. Concrete calendar dates, leap years and statutory-holiday extensions remain external factual inputs; the model verifies only ordering, windows and upper bounds and adds no legislative-defect finding.
  - Building on the started General Provisions limitation framework, focus on the hardest calculation and ordering puzzles in judicial practice: **competing priority of security interests** (interactions among mortgages, pledges, statutory liens, and purchase-money super-priority over movables), **limitation-of-action vs. peremptory-period boundaries**, and **the choice between liquidated damages and earnest-money relief, including supplementary loss compensation**.
- **Planned: Deep Formalization of Three High-Impact, Rule-Dense Pillar Statutes**
  - **Company Law of the PRC (2023 Revision)**: Exhaustively verify capital rules, shareholder capital-call and forfeiture, share buybacks, controlling-shareholder boundaries, authorized capital, and shareholder/board resolution thresholds to detect logical clashes between corporate charters and statutory boundaries early.
    - **Initial Deep Verification Completed**: All 266 articles of the 2023 revised text are ingested and structurally verified (84 intra-statute and 1 cross-statute live in-corpus cross-references with zero errors); 3 positive properties (Art. 214(3) arbitrary finite-round retention floor, Arts. 142/213 no-par capital conservation, and Arts. 236(2)/237 liquidation priority & insolvency branch) and 6 cataloged boundary findings across Arts. 265, 252, 52/66, 15, 152, and 116 (plus an uncataloged Arts. 115/159 scheduling observation; 49 semantic + 2 skeleton theorems) are proved (see the [Phase-2 Research Report (v0.2)](../../site/en/research/phase-2.html)). Pre-2024 5-year transition rules (Art. 266(2)) and multi-class share combinations remain for future expansion.
  - **Enterprise Bankruptcy Law of the PRC**: Use exact rational arithmetic and priority-ordering models to verify conservation in bankruptcy estate distributions (bankruptcy expenses, common-benefit debts, employee claims, tax claims, general unsecured claims, and exclusion rights) alongside the "double majority" creditor-class voting threshold for reorganization plans, guarding against hidden priority inversions in complex restructurings.
    - **Underway**: All 136 articles of the 2006 text currently in force are ingested and structurally verified; conservation and absence of priority inversion in the Article 113 distribution ranking, and no over-distribution under pro rata allocation, are proved, and 4 boundary issues are identified in Article 43, Article 64, Article 113(3), and Articles 31–32 (see the [Phase-2 Research Report (v0.2)](../../site/en/research/phase-2.html)). Article 87(2)(3) now connects the group vote to the liquidation model. The proofs cover equality with the ordinary-creditor recovery floor, a one-fen shortfall, and adoption by the group. The remaining conditions for court-imposed approval and alignment with a revised statute once promulgated remain open.
  - **Criminal Law of the PRC (General Provisions)**: Formally verify stepped age-of-criminal-responsibility thresholds, starting and interruption rules for prosecution limitation periods, sentencing upper and lower bounds under combined punishment for multiple offenses (absorption, restricted aggravation, and cumulative imposition), and the *lex mitior* ("old law unless the new law is lighter") retroactivity rule.
    - **Ingested & Initial Verification Underway**: All 103 official article numbers of Part I (General Provisions, 2023 amended text) have been verified item by item, including inserted Articles 17-1 and 37-1 as individually addressable `ArticleId`s. Article 69(1)'s combined-punishment sentencing interval for multiple ordinary fixed-term imprisonment sentences now has an executable Lean 4 model and proofs covering the 35-year threshold and input-permutation invariance (6 semantic + 2 skeleton theorems; see the [Phase-2 Research Report (v0.2)](../../site/en/research/phase-2.html)).
- **Planned: Automated Boundary Counterexample Search Engine**
  - Pair theorem proving with automated constraint solvers (SMT / Z3) so newly ingested statutes can be scanned across hundreds of millions of extreme parameter combinations from day one—proactively sniffing out non-obvious "earn more, net less" cliffs and regulatory arbitrage gaps before handing them to Lean 4 for airtight mathematical proof.

---

## IV. Stage III (`v0.3`, Mid-Term): Full Historical Amendment Genealogy & Cross-Statute Diagnostics

PRC law is not a collection of static islands; it is an evolving web of statutes, administrative regulations, and thousands of judicial interpretations woven over decades. Stage III lifts our perspective from individual enactments to the entire normative network across time:

- **Planned: Connecting Full Historical Version Lineages for Legislative Archaeology**
  - Integrate deeply with [`lexifina/china-law`](https://github.com/lexifina/china-law) (an article-level historical repository of PRC statutes) and the [`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law) ecosystem, turning every historical amendment into a machine-checkable timeline.
  - Whenever a logical conflict or arithmetic cliff is discovered, the system will trace its provenance with version-control precision: **"In which year and amendment was this flaw introduced? What earlier problem was it solving, and what unintended edge case did it leave behind?"**
- **Planned: Compiler-Grade Cross-Code and Judicial-Interpretation Health Checks**
  - Run large-scale normative-hierarchy verification and cross-reference scans across national statutes, State Council administrative regulations, and Supreme People's Court / Supreme People's Procuratorate judicial interpretations to expose broken citations, dormant clauses, and silent definitional clashes across legal domains—filling the long-standing gap in open-source Chinese legal infrastructure between archiving raw text and verifying legal logic.

---

## V. Stage IV (`v1.0`, Long-Term Vision): Legislative Pre-Flight & a Deterministic Legal AI Kernel

Once an open, formally verified foundation spans the core of PRC statutory law, it unlocks two transformative applications for both governance and technology:

- **Planned: "Legislative Pre-Flight" Stress Testing for Evidence-Based Lawmaking**
  - Envision future public-consultation drafts: the NPC Legislative Affairs Commission, State Council ministries, or university drafting teams feed a proposed statutory amendment or revised tax schedule into an open verification engine and receive an objective mathematical diagnostic report within minutes—**Does this draft accidentally create a new "earn more, net less" cliff at some income or tenure threshold? Which dozens of downstream regulations and judicial interpretations will its edits affect? Is it strictly monotone and smooth across real-world demographic and income distributions?**
  - This moves legal error-correction from years of post-enactment disputes and patchwork judicial interpretations to rigorous pre-enactment verification before a bill ever takes effect.
- **Planned: A Deterministic Normative Kernel Ending Legal AI Hallucinations**
  - Large language models read rapidly and write fluently, yet on exact tax computation, complex subrogated estate shares, bankruptcy waterfalls, and cumulative sentencing—where being off by a single cent or a single day is unacceptable—pure probabilistic generation carries inherent hallucination risk.
  - An open, transparent, theorem-prover-verified PRC legal foundation provides the **deterministic reasoning kernel** for next-generation trustworthy Legal AI: language models interpret real-world facts and retrieve context, while the formal kernel strictly enforces every statutory formula and logical boundary—empowering citizens, enterprises, and courts with accessible rule-of-law tools that are always grounded in statutory text and exact in arithmetic.

---

## VI. Why Now Is the Best Moment to Join

Public infrastructure spanning an entire national legal system cannot be built alone. Today we have lit the first beacon, and every contribution from diverse disciplines helps shape the foundational DNA of this open platform:

- **Legal scholars, faculty, and students**: Turn your doctrinal insights and hard-case analyses into permanently open, independently reproducible formal proofs and high-impact legislative reform proposals.
- **Lawyers, judges, tax specialists, and HR practitioners**: The statutory reefs you encounter firsthand in litigation, arbitration, and annual tax filings are the single most valuable source of real-world leads.
- **Mathematicians, computer scientists, and formal-verification enthusiasts**: Help refine Chinese statutory parsers, Lean 4 domain-modeling patterns, and automated counterexample search tools at the frontier of computational law.
- **Every citizen who cares about fairness and the rule of law**: Simply nominating the next statute you care about, sharing an anonymized real-world calculation, or pasting a single prompt for your AI assistant to file a lead moves this public project forward.

See how easily you can get involved today: [Contributing & Lead Submission Guide](../../CONTRIBUTING_EN.md).
