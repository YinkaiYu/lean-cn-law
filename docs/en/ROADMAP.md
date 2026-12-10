# Formalization Roadmap for the PRC Legal System

Bridges undergo structural simulation before ground is broken. Microchips undergo formal circuit verification before tape-out. Spacecraft undergo wind-tunnel and digital-twin trials before launch. Yet the statutory legal system governing workplace contracts, annual taxes, family succession, corporate governance, and personal liberty for 1.4 billion people has long lacked an open, rigorous, machine-verified pre-enactment safeguard.

As China's first open-source initiative to formalize statutory law in Lean 4 with machine-checked verification, **LEAN-CHINA-LAW** is building that infrastructure from the ground up. This is not a distant blueprint on paper—**Phase I has already proven the entire pipeline end to end**: we ingested 6 verbatim authoritative texts (284 articles), proved 91 strict theorems inside a pure mathematical theorem prover, pinpointed deep hidden traps ("earn 1 RMB more in monthly salary and lose 240,000 RMB in severance" and "receive 1 RMB more in annual bonus and lose up to 87,999.45 RMB after tax"), and mathematically verified ahead of time that concrete draft amendments eliminate every cliff completely.

That is only the prologue. Across four clear, pragmatic, and ambitious stages, we will extend this battle-tested methodology across the broader edifice of PRC statutory law.

![Watercolor architectural panorama progressing from three everyday-law cornerstones to the full statutory edifice of PRC law](../../site/figures/roadmap-horizon.jpg)

> **Collaboration Cadence & Versioning**: With modern LLM and AI-agent collaboration, statutory formalization that once required years can move at a **weekly or even daily** parallel pace. This roadmap preserves our **four-stage strategic horizon** while pairing it with **GitHub Milestones and semantic release tags (`v0.x.y` → `v1.0.0`)** (`v0.x.0` for new statutory domains or capabilities, `v0.x.y` for doctrinal errata and model refinements). See [Project Status](STATUS.md) for the live verified snapshot and active PR queue; to claim any item, comment on the linked issue with the target provision and one concrete acceptance example.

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
- **Completed**: 91 mathematical theorems proved in a zero-dependency pure Lean 4 kernel, with the Phase I report originally registering 5 technical legislative defects, 3 interpretive and regulatory gaps, and 3 trap-prone institutional asymmetries—accompanied by formally verified candidate amendments for the dual-cap severance cliff, the six annual-bonus cliffs, the simultaneous-death presumption blind spot, and same-day conflicting wills. Later legal reviews are recorded below.
- **Completed**: Published the accessible [Phase-1 Public Report](../../site/en/public/phase-1.html) for general readers alongside the technical [Phase-1 Research Report](../../site/en/research/phase-1.html) for legal scholars and lawmakers, achieving unanimous convergence across four independent multi-perspective audit rounds.

### Stage I Deliverables & Doctrinal Follow-Up

- [x] Phase-1 worked examples, statute-to-theorem mappings, and amendment comparisons are archived in the [Phase-1 Research Report](../../site/en/research/phase-1.html).
- [x] **Doctrinal errata**. The revised Civil Code Article 1121 model compares both parties and identifies the branch where neither has other heirs. The original classifications for the simultaneous-death presumption, notice pay and conflicting same-day wills are under review. [Simultaneous death](https://github.com/lean-cn-law/lean-cn-law/pull/25) · [Notice pay and same-day wills](https://github.com/lean-cn-law/lean-cn-law/pull/49)

---

## III. Stage II (`v0.2`, Near-Term): Unifying the Full Civil Code and Core Commercial & Criminal Law

With the methodology validated in Phase I, Stage II delivers our first major leap in scale and real-world impact—extending mathematical inspection from individual employment and family estates into the central arteries of the market economy and criminal justice:

- **Planned: Full 7-Book Unification of the Civil Code of the PRC (1,260 Articles)**
  - Expand from the completed Book VI (Succession) across General Provisions, Property Rights, Contracts, Personality Rights, Marriage and Family, and Tort Liability, linking every cross-book reference (resolving the out-of-scope pointer to Article 48 of the General Provisions flagged in Phase I).
  - **Underway: Contracts.** All 526 articles of Book III (Articles 463–988) are ingested. Exact models and boundary proofs cover Articles 586–588: the 20% cap, changed amounts through actual delivery, principal separated from double return, and the choice of deposit relief or liquidated damages. This verifies implementation of existing rules without adding a legislative-defect finding; deeper semantics for the remaining contract provisions are still planned. See the [Phase-2 research report](../../site/en/research/phase-2.html).
  - **Payment-allocation increment:** Articles 560–561 separately model valid designation, confirmed priority and exact proportional allocation between two debts, and allocation within one debt to costs, interest and principal. Checks address conservation, caps and priority while leaving legal applicability, factual determinations and settlement of remainders explicit; no legal-defect record is added.
  - **Underway: Real Rights.** All 258 articles of Book II (Articles 205–462) are ingested. The Article 278 owners' collective-voting model checks both area and headcount for participation and approval, distinguishes using from raising maintenance funds, and preserves strict-majority and inclusive 2/3 and 3/4 boundaries. It determines only numerical conditions on confirmed inputs, leaving owner counting, area sources, valid participation, meeting procedure and overall resolution validity to legal and factual review, without adding a legislative-defect finding.
  - **Mortgage-priority increment:** The Article 414(1) two-mortgage model distinguishes chronological registration order, registered-over-unregistered priority and proportional distribution between unregistered claims. Proofs cover conservation, caps, strict priority and exact ratios. Equal sequence numbers, unconfirmed applicability and zero claims require review; no legal-defect finding is added.
  - Completed pairwise priority for movable mortgages, pledges, liens and purchase-money security, the choice between liquidated damages and earnest money with supplementary damages, and the link between guarantee periods and the start of limitation. Other interactions between limitation and peremptory periods remain open. [Four topics and their verification scope](https://github.com/lean-cn-law/lean-cn-law/issues/34#issuecomment-7601532743)
- **Planned: Deep Formalization of Three High-Impact, Rule-Dense Pillar Statutes**
  - **Company Law of the PRC (2023 Revision)**: Exhaustively verify capital rules, shareholder capital-call and forfeiture, share buybacks, controlling-shareholder boundaries, authorized capital, and shareholder/board resolution thresholds to detect logical clashes between corporate charters and statutory boundaries early.
    - **Initial Deep Verification Completed**: All 266 articles of the 2023 revised text are ingested and structurally verified (84 intra-statute and 1 cross-statute live in-corpus cross-references with zero errors); 4 positive properties (Art. 214(3) arbitrary finite-round retention floor, Arts. 142/213 no-par capital conservation, Arts. 236(2)/237 liquidation priority & insolvency branch, and separate general and single affected-class votes on a capital reduction under Arts. 116(3)/146(1)) and 6 cataloged boundary findings across Arts. 265, 252, 52/66, 15, 152, and 116 (plus an uncataloged Arts. 115/159 scheduling observation; 55 semantic + 2 skeleton theorems) are proved (see the [Phase-2 Research Report (v0.2)](../../site/en/research/phase-2.html)). Pre-2024 5-year transition rules (Art. 266(2)) and multi-class share combinations remain for future expansion.
  - **Enterprise Bankruptcy Law of the PRC**: Use exact rational arithmetic and priority-ordering models to verify conservation in bankruptcy estate distributions (bankruptcy expenses, common-benefit debts, employee claims, tax claims, general unsecured claims, and exclusion rights) alongside the two voting thresholds for each reorganization group (more than half of the creditors present must vote in favor and together represent at least two thirds of the group’s total claims), guarding against hidden priority inversions in complex restructurings.
    - **Underway**: All 136 articles of the 2006 text currently in force are ingested and structurally verified; conservation and absence of priority inversion in the Article 113 distribution ranking, and no over-distribution under pro rata allocation, are proved, and 4 boundary issues are identified in Article 43, Article 64, Article 113(3), and Articles 31–32 (see the [Phase-2 Research Report (v0.2)](../../site/en/research/phase-2.html)). Article 87(2)(2) now covers separate employee and tax group votes, full payment claim by claim, and a one-fen shortfall. Article 87(2)(3) now connects the group vote to the liquidation model. The proofs cover equality with the ordinary-creditor recovery floor, a one-fen shortfall, and adoption by the group. Item (1) now checks payment claim by claim from the specific collateral and item (5) checks payment across ranks. Items (4) and (6) and alignment with any future enacted revision remain open.
  - **Criminal Law of the PRC (General Provisions)**: Formally verify stepped age-of-criminal-responsibility thresholds, starting and interruption rules for prosecution limitation periods, sentencing upper and lower bounds under combined punishment for multiple offenses (absorption, restricted aggravation, and cumulative imposition), and the *lex mitior* ("old law unless the new law is lighter") retroactivity rule.
    - **Ingested & Initial Verification Underway**: All 103 official article numbers of Part I (General Provisions, 2023 amended text) have been verified item by item, including inserted Articles 17-1 and 37-1 as individually addressable `ArticleId`s. Article 69(1)'s combined-punishment sentencing interval for multiple ordinary fixed-term imprisonment sentences now has an executable Lean 4 model and proofs covering the 35-year threshold and input-permutation invariance (6 semantic + 2 skeleton theorems; see the [Phase-2 Research Report (v0.2)](../../site/en/research/phase-2.html)). The Article 87 prosecution-limitation brackets and the Article 89 start-and-interruption model are also in place, covering the three fixed-term brackets plus the 20-year life/death bracket at their boundaries, the external procuratorial-approval input, the end-date start rule for continuing crimes, and recomputation on the deadline itself with the deadline expression for successive interruptions (21 semantic theorems in this module plus 2 skeleton theorems). Article 88's removal of the limitation bar, stepped age-of-criminal-responsibility thresholds, and the *lex mitior* retroactivity rule remain open.
- **Planned: Automated Boundary Counterexample Search Engine**
  - Pair theorem proving with automated constraint solvers (SMT / Z3) so newly ingested statutes can be scanned across hundreds of millions of extreme parameter combinations from day one—proactively sniffing out non-obvious "earn more, net less" cliffs and regulatory arbitrage gaps before handing them to Lean 4 for airtight mathematical proof.

### Stage II Parallel Claimable Backlog (One PR per Slice)

- [x] *Civil Code* Book III (Contracts: deposits, payment allocation) and Book II (Real Rights: owners' collective voting) are merged on `main` (see the [Phase-2 Research Report](../../site/en/research/phase-2.html)).
- [ ] **Complete the Remaining Four Books of the *Civil Code* (One Book per PR)**: Ingest General Provisions, Personality Rights, Marriage and Family, and Tort Liability in parallel, verify official numbering, and resolve cross-book references (starting with the Phase-1 out-of-scope pointer to General Provisions Article 48).
- [x] **Joint judicial-interpretation review**. Cross-checked 32 judicial texts against all 22 registered findings, then verified the priority of claims for specified returned wages and the starting dates of bankruptcy avoidance periods. Both statutory income tax schedules have also been restored and compared with the model. [Two-way cross-check](interpretation-crosscheck.md) · [Bankruptcy interpretations](https://github.com/lean-cn-law/lean-cn-law/pull/55) · [Tax schedules](https://github.com/lean-cn-law/lean-cn-law/pull/43)
- [x] **Commercial and criminal boundaries**. Verified pairwise security priorities, reorganization class voting and selected Bankruptcy Law Article 87 cramdown conditions, combined sentencing under Criminal Law Articles 69–71, and prosecution limitation under Articles 87 and 89. Equity adjustment and business-plan feasibility under the bankruptcy cramdown rule remain open. [Phase 2 report](../../site/en/research/phase-2.html)
- [ ] **Automated Boundary-Search Loop**: Connect SMT / Z3 solvers to scan newly ingested statutes for extreme parameter cliffs and turn every confirmed counterexample into a pinned Lean 4 theorem.

---

## IV. Stage III (`v0.3`, Mid-Term): Full Historical Amendment Genealogy & Cross-Statute Diagnostics

PRC law is not a collection of static islands; it is an evolving web of statutes, administrative regulations, and thousands of judicial interpretations woven over decades. Stage III lifts our perspective from individual enactments to the entire normative network across time:

- **Planned: Connecting Full Historical Version Lineages for Legislative Archaeology**
  - Integrate deeply with [`lexifina/china-law`](https://github.com/lexifina/china-law) (an article-level historical repository of PRC statutes) and the [`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law) ecosystem, turning every historical amendment into a machine-checkable timeline.
  - Whenever a logical conflict or arithmetic cliff is discovered, the system will trace its provenance with version-control precision: **"In which year and amendment was this flaw introduced? What earlier problem was it solving, and what unintended edge case did it leave behind?"**
- **Planned: Compiler-Grade Cross-Code and Judicial-Interpretation Health Checks**
  - Run large-scale normative-hierarchy verification and cross-reference scans across national statutes, State Council administrative regulations, and Supreme People's Court / Supreme People's Procuratorate judicial interpretations to expose broken citations, dormant clauses, and silent definitional clashes across legal domains—filling the long-standing gap in open-source Chinese legal infrastructure between archiving raw text and verifying legal logic.

### Stage III Infrastructure Milestones

- [x] **First historical edition pair**. Verified effective-date selection for the 2007 and 2012 editions of the Labor Contract Law, with paragraph, item and subitem positions and amendment-event mappings. Initial Legislation Law models cover competence, delegation and conflicts of norms. [Edition history](https://github.com/lean-cn-law/lean-cn-law/pull/54) · [Legislation Law model](https://github.com/lean-cn-law/lean-cn-law/pull/57)
- [ ] **Historical amendment and effective-date timeline**. Extend the verified cross-edition and partial-repeal rules to additional laws, keeping text-level validity distinct from applicability to a particular case. [Architecture discussion #14](https://github.com/lean-cn-law/lean-cn-law/issues/14)
- [ ] **Cross-provision conflict example**. Choose a pair of provisions and their exceptions, fix the applicable editions, parties and facts, and use an external tool to propose candidate cases. Check two outcomes in Lean. An exception can block a rule so that it yields no conclusion. A counterexample to consistency requires two rules that still apply after exceptions and statutory priorities are taken into account and yield mutually exclusive conclusions. Submit reproducible inputs and both proofs. [Proposal by Athanasy-uni in #14](https://github.com/lean-cn-law/lean-cn-law/issues/14#issuecomment-7601123280)
- [ ] **Lexifina Ecosystem Interoperability**: Demonstrate round-trip findings exchange with the [`lexifina/lean-us-law` findings schema](https://github.com/lexifina/lean-us-law/blob/07d1dc154aefdea4e156a0fdb794ed8ac71d43cc/results/SCHEMA.md) and alignment with `lexifina/china-law` historical revisions while preserving Chinese statutory paths and three-tier legal classifications. A [cross-repository lookup and findings-field example](../external-identifiers.md) is available for one Labor Contract Law provision.

### National Statutory Coverage Matrix (15 Parallel Tracks Across All 7 PRC Legal Branches)

Anchored to the [NPC Catalogue of Laws in Force (12 March 2026 snapshot)](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf), Stage III scales systematically across all seven branches of PRC national law (Constitutional & Related, Civil & Commercial, Administrative, Economic, Social, Criminal, and Litigation & Non-Litigation Procedure), linking State Council administrative regulations, SPC/SPP judicial interpretations, and local legislation by issuing authority, territory, and effective date:

| Parallel Domain Track | Core Statutes (Short Names) | First High-Value Verification Targets |
|---|---|---|
| **1. Constitution, State Organs & Legislation** | Constitution, Legislation Law, NPC Organic Law, Election Law, Court & Procuratorate Organic Laws | Formalize the *Legislation Law* normative hierarchy partial order, legislative competence boundaries, and ultra vires conflict checks |
| **2. Civil Capacity, Personality & Family** | *Civil Code* General Provisions / Personality / Marriage & Family / Succession, Minors & Elderly Protection | Guardianship order, kinship changes across succession branches, limitation vs. peremptory period boundaries |
| **3. Corporate Governance & Insolvency** | Company Law, Partnership Enterprise Law, Enterprise Bankruptcy Law, Securities Law | Class-voting double-majority thresholds, liquidation priority conservation, multi-class share conflicts |
| **4. Market Transactions & Consumer Finance** | *Civil Code* Property / Contracts, Consumer Protection, E-Commerce, Insurance, Negotiable Instruments | Purchase-money super-priority vs. competing security interests, liquidated damages vs. deposits, competing claims |
| **5. Intellectual Property** | Patent, Trademark, Copyright, and Anti-Unfair Competition Laws | Acquisition, renewal, and expiry timelines; cross-edition date queries |
| **6. Labor & Social Security** | Labor Law, Labor Contract Law, Social Insurance Law, Trade Union Law, Employment Promotion, Labor Arbitration | Tenure & contribution steps, severance/damages interaction, arbitration limitation start dates |
| **7. Tax & Public Finance** | Budget, Audit, Individual Income Tax, Enterprise Income Tax, VAT, and Tax Collection Administration Laws | Tax-bracket monotonicity scans, preferential vs. standard rate interplay, late-fee and collection limits |
| **8. Financial Regulation & Competition** | PBOC, Commercial Banking, Banking Supervision, Anti-Monopoly, and Pricing Laws | Merger-filing thresholds, financial approval/exemption gates, overlapping regulatory duties |
| **9. Administrative Enforcement & Remedies** | Administrative Licensing, Penalties, Compulsion, Reconsideration, Litigation, and State Compensation Laws | Mandatory reconsideration prerequisites, filing deadlines and tolling, double-jeopardy boundaries |
| **10. Land, Resources & Ecology** | Land Administration, Urban & Rural Planning, Water, Forest, and Ecological-Environment Codification | Tiered territorial permit authority and cross-codification article lineage tracing |
| **11. Data & Digital Governance** | Personal Information Protection, Data Security, Cybersecurity, and Electronic Signature Laws | Lawful processing bases, notice-and-consent exceptions, cross-border transfer preconditions |
| **12. Public Safety & Health** | Work Safety, Fire Protection, Food Safety, Drug Administration, and Occupational Disease Prevention Laws | Multi-party statutory reporting chains, trigger timelines, concurrent administrative/civil duties |
| **13. Criminal Law & Procedure** | Criminal Law & Amendments, Criminal Procedure, Supervision, and Legal Aid Laws | Criminal-responsibility age steps, combined sentencing (Arts. 69–71), limitation interruption, *lex mitior* |
| **14. Civil Procedure & Dispute Resolution** | Civil Procedure, Arbitration, People's Mediation, and Choice of Law for Foreign-Related Civil Relations | Exclusive vs. agreed jurisdiction priority, appeal/retrial deadlines, conflict-of-laws rules |
| **15. Local Implementation & Cross-Region Audits** | Local legislative regulations and paired provincial measures implementing one national statute | Compare two jurisdictions on identical facts and date against their national enabling authority |

**Atomic Contribution Units**: Each track splits cleanly into three independently mergeable PR types: (1) official text ingestion + skeleton/reference verification, (2) a bounded Lean 4 semantic proof paired with its implementing interpretation, and (3) a cross-version or cross-statute regression audit. Open an issue with the official source, target article, and acceptance example to spin up any track.

---

## V. Stage IV (`v1.0`, Long-Term Vision): Legislative Pre-Flight & a Deterministic Legal AI Kernel

Once an open, formally verified foundation spans the core of PRC statutory law, it unlocks two transformative applications for both governance and technology:

- **Planned: "Legislative Pre-Flight" Stress Testing for Evidence-Based Lawmaking**
  - Envision future public-consultation drafts: the NPC Legislative Affairs Commission, State Council ministries, or university drafting teams feed a proposed statutory amendment or revised tax schedule into an open verification engine and receive an objective mathematical diagnostic report within minutes—**Does this draft accidentally create a new "earn more, net less" cliff at some income or tenure threshold? Which dozens of downstream regulations and judicial interpretations will its edits affect? Is it strictly monotone and smooth across real-world demographic and income distributions?**
  - This moves legal error-correction from years of post-enactment disputes and patchwork judicial interpretations to rigorous pre-enactment verification before a bill ever takes effect.
- **Planned: A Deterministic Normative Kernel Ending Legal AI Hallucinations**
  - Large language models read rapidly and write fluently, yet on exact tax computation, complex subrogated estate shares, bankruptcy waterfalls, and cumulative sentencing—where being off by a single cent or a single day is unacceptable—pure probabilistic generation carries inherent hallucination risk.
  - An open, transparent, theorem-prover-verified PRC legal foundation provides the **deterministic reasoning kernel** for next-generation trustworthy Legal AI: language models interpret real-world facts and retrieve context, while the formal kernel strictly enforces every statutory formula and logical boundary—empowering citizens, enterprises, and courts with accessible rule-of-law tools that are always grounded in statutory text and exact in arithmetic.

### Stage IV Rapid Prototypes & Parallel Paper Track

With AI-assisted parallel development, Stage IV prototypes and academic publications do not need to wait for full-code completion—they sprint **in parallel** with Stage II and III coverage:

- [x] **First pre-enactment stress test**. Compared the same votes and claim amounts under the enacted Enterprise Bankruptcy Law and Article 81 of the August 2026 second-reading draft. Also checked the premises of three other registered findings. The official draft, file hash, inputs and proofs are public. [Four-provision comparison and verification](https://github.com/lean-cn-law/lean-cn-law/pull/52)
- [ ] **Deterministic Legal AI Query Interface**: Ship a callable client/agent example (factual inputs → applicable statutory edition, exact computed output, open-texture disclaimers, and supporting Lean 4 theorem ID) enabling zero-hallucination verification.
- [ ] **Parallel Academic Paper Sprint (1–2 Week Cadence)**: Prepare our flagship research manuscript alongside domain expansion—combining representative positive conservation laws, logical/arithmetic counterexamples, and lessons from doctrinal false-positive reviews, all reproduced at a pinned semantic release tag; human maintainers select the target venue once the artifact and draft are complete.

---

## VI. Why Now Is the Best Moment to Join

Public infrastructure spanning an entire national legal system cannot be built alone. Today we have lit the first beacon, and every contribution from diverse disciplines helps shape the foundational DNA of this open platform:

- **Legal scholars, faculty, and students**: Turn your doctrinal insights and hard-case analyses into permanently open, independently reproducible formal proofs and high-impact legislative reform proposals.
- **Lawyers, judges, tax specialists, and HR practitioners**: The statutory reefs you encounter firsthand in litigation, arbitration, and annual tax filings are the single most valuable source of real-world leads.
- **Mathematicians, computer scientists, and formal-verification enthusiasts**: Help refine Chinese statutory parsers, Lean 4 domain-modeling patterns, and automated counterexample search tools at the frontier of computational law.
- **Every citizen who cares about fairness and the rule of law**: Simply nominating the next statute you care about, sharing an anonymized real-world calculation, or pasting a single prompt for your AI assistant to file a lead moves this public project forward.

See how easily you can get involved today: [Contributing & Lead Submission Guide](../../CONTRIBUTING_EN.md).
