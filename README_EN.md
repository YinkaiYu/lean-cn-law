<p><img src="site/assets/logo.svg" height="40" alt="LEAN-CHINA-LAW — 谕示裁定枢机"></p>

# Formal Verification and Legislative Analysis of PRC Law

[**Online Portal (EN)**](https://www.yykspace.com/lean-cn-law/en/) | [**About Lean (Primer)**](https://www.yykspace.com/lean-cn-law/en/docs/about-lean.html) | [**Phase-1 Public Report**](https://www.yykspace.com/lean-cn-law/en/public/phase-1.html) | [**Phase-1 Research Report**](https://www.yykspace.com/lean-cn-law/en/research/phase-1.html) | [**Phase-2 Research Report**](https://www.yykspace.com/lean-cn-law/en/research/phase-2.html) | [**Roadmap**](https://www.yykspace.com/lean-cn-law/en/docs/roadmap.html) | [**简体中文**](README.md)

[![CI](https://img.shields.io/github/actions/workflow/status/YinkaiYu/lean-cn-law/ci.yml?branch=main&label=CI)](https://github.com/YinkaiYu/lean-cn-law/actions/workflows/ci.yml)
[![Pages](https://img.shields.io/github/actions/workflow/status/YinkaiYu/lean-cn-law/pages.yml?branch=main&label=Pages)](https://www.yykspace.com/lean-cn-law/en/)
[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-181830.svg)](lean-toolchain)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-1854C0.svg)](LICENSE)

LEAN-CHINA-LAW is **China's first open-source initiative to formalize statutory law in Lean 4 with machine-checked verification**, progressively building executable logical and mathematical models across PRC statutes, administrative regulations, and judicial interpretations to uncover hidden arithmetic cliffs, textual blind spots, and unintended traps, and to test legislative amendments before they take effect.

The Phase-1 pilot (`v0.1`) covers **6 official texts (284 articles)**: the *Labor Contract Law*, the *Individual Income Tax Law*, and *Book VI (Succession) of the Civil Code*, together with their implementing regulations and judicial interpretation. See the [Evolution Roadmap](https://www.yykspace.com/lean-cn-law/en/docs/roadmap.html) ([Markdown](docs/en/ROADMAP.md)) for the full-system expansion plan.

Stage II (`v0.2`, in progress) has merged the *Enterprise Bankruptcy Law* (136 articles), [six judicial interpretations on labor and public-institution disputes](docs/en/labor-judicial-interpretations.md), [twenty-six *Civil Code* and related civil judicial interpretations](docs/en/civil-judicial-interpretations.md), the *Labor Contract Law* Art. 20 probationary wage-floor supplement, the 2023 revised *Company Law* (266 articles), Part I (General Provisions) of the 2023 amended *Criminal Law* (103 official article numbers including inserted Articles 17-1 and 37-1) with Article 69 combined-punishment range proofs, dated reference windows for explicit partial-repeal clauses, and [Book III (Contracts) of the Civil Code](corpus/civil_code_contracts.md) (526 articles), with proofs of the earnest-money rules in Articles 586–588 and ordinary payment allocation in Articles 560–561, [Book II (Real Rights)](corpus/civil_code_property.md) (258 articles), with proofs of the voting thresholds in Article 278, and skeleton structural verification of [Book IV (Personality Rights)](corpus/civil_code_personality.md) (51 articles), [Book V (Marriage and Family)](corpus/civil_code_family.md) (79 articles), and [Book VII (Tort Liability)](corpus/civil_code_tort.md) (95 articles). Cumulative repository coverage now stands at **46 official texts, 2,647 numbered articles plus 1 unnumbered reply, 737 live in-corpus cross-references plus 1 historical location, 69 `.lean` files, 424 public theorems, and 22 cataloged findings** (see the [Phase-2 Research Report](https://www.yykspace.com/lean-cn-law/en/research/phase-2.html)).

---

## What Is Lean & Legal Formalization—and Why Now?

- **What Lean 4 Is**: Lean 4 is an **interactive theorem prover** at the frontier of mathematics and verification—vividly demonstrated in late 2026 when mathematician Levent Alpöge and Claude produced a ~17-million-line Lean 4 formal proof of the **Riemann Hypothesis and Generalized Riemann Hypothesis** independently machine-verified within days, before pushing AI-assisted formalization toward the **abc conjecture** (with formal statements released ahead of full proof verification). Unlike conventional testing (which only checks samples) or standalone LLMs (which remain prone to hallucination), Lean's incorruptible kernel proves properties across **infinitely many inputs**—or pinpoints exact counterexamples hiding at a 1 RMB boundary.
- **Legal Formalization with Jurisprudential Restraint**: We translate rigid statutory mechanics (formulas, caps, tax schedules, succession tiers, cross-references) into unambiguous Lean types and functions, while explicitly flagging **open-textured clauses** (such as "serious circumstances" or "reasonable period") as human-discretion preserves—never usurping judicial equity.
- **Four-Layer Zero-Trust Architecture**: (1) **Verbatim Corpus & SHA-256 Anchoring** pinned to official PRC repositories; (2) **Normative Skeleton Proofs** verifying contiguous numbering and live internal cross-references (Phase-1 baseline: 284 articles / 90 refs; cumulative: 2,647 articles + 1 reply / 737 live in-corpus refs); (3) **Exact Arithmetic Semantics** banning floating-point math in favor of integer fen/months (`Nat`) and exact rationals (`Frac`), proving defects, positive invariants, and pre-enactment amendment patches; and (4) **Pure Lean 4.36.0 Axiom Audit** with zero Mathlib, zero `sorry`, and `#print axioms` across all 91 Phase-1 baseline and 424 cumulative public theorems.
- **Why Now (LLMs × Lean 4)**: Large language models finally break the centuries-old manual cost barrier of formalizing national codes, while Lean 4's kernel eliminates AI hallucination with mathematical certainty—unlocking **Legislative Pre-Flight Verification** and a **deterministic backbone for trustworthy Legal AI**. Read the full interactive guide: [**What Is Lean: Principles, Architecture & Vision**](https://www.yykspace.com/lean-cn-law/en/docs/about-lean.html).

---

## Phase-1 Pilot Findings (6 Official Texts / 284 Articles / 410 Paragraphs / 199 Items)

Using pure formal theorem proving (Lean 4.36.0, zero external math dependencies, zero `sorry`, zero custom axioms) across verbatim statutory texts sourced from the National Laws and Regulations Database (`284` articles audited with contiguous numbering, `90` unique in-corpus cross-references proved live and valid plus `1` out-of-scope reference to Civil Code Art. 48, and `85` articles transparently flagged as open-texture human discretion), we proved **11** key findings—classified cleanly into **5 technical legislative defects**, **3 interpretive/administrative gaps**, and **3 intentional threshold/asymmetric designs**:

1. **Labor Contract Law Art. 47(2) Dual-Cap Severance Cliff**: Simultaneous triggering of the 3× local average wage cap and the 12-year tenure cap produces a sharp backward drop: for 20 years tenure under a 10,000 RMB local average wage, earning **30,001 RMB/month** cuts statutory severance from **600,000 RMB** to **360,000 RMB** (a 240,000 RMB loss—or 480,000 RMB for unlawful termination double damages). Both coherent reforms (**Option A**: removing the 12-year tenure cap; **Option B**: uniform 36× total payout cap) are formally proved globally monotone.
2. **Labor Contract Law Art. 14(2)(iii), Impl. Reg. Art. 20, and Art. 19(1)**: Formalizes the longstanding Beijing vs. traditional Shanghai split over post-second-term open-ended contract renewal (alongside SPC 2025 Interpretation II), the notice-pay (last single month) vs. severance (12-month average) wage-base mismatch, and the 35-vs-36-month probation jump (`2` months to `6` months).
3. **IIT Comprehensive Tax Integrity vs. 6 Year-End Bonus Cliffs**: Proves the statutory 7-bracket comprehensive income tax table itself has **zero cliffs** (every +1 RMB gross strictly increases net pay). In contrast, the separate annual-bonus shortcut (dividing by 12 to select the tax bracket while subtracting only 1× monthly quick deduction, extended through December 31, 2027) causes **all 6 thresholds** (36k / 144k / 300k / 420k / 660k / 960k RMB) to lose between **2,309.10 RMB** and **87,999.45 RMB** net when a bonus rises by 1 RMB. Both **post-2027 integration into comprehensive income** and **12× annual quick-deduction reform** are proved cliff-free, alongside the low-income filing trap (`900 RMB` separate tax vs. `0 RMB` combined tax for 50k salary + 84k deductions + 30k bonus).
4. **Civil Code Book VI (Succession) Share Conservation & Blind Spots**: Under the Art. 1130(1) equal-share baseline across arbitrary generational subrogation trees, Art. 1129 widowed in-laws, Art. 1155 fetus reserves, and Art. 1160 escheat, distributed shares **always conserve 100% (`1/1`)**. Against that baseline, the proofs uncover two concrete textual defects and two policy asymmetries:
   - **Art. 1121(2) Mutual-Predecease Deadlock**: Omitting the case where *neither* deceased party has other heirs lets literal application infer both die before each other, while 3+-party accidents expose non-transitivity of statutory kinship eligibility.
   - **Art. 1142(3) Same-Day Conflicting Wills**: Because formal wills only require Y-M-D dates, multiple conflicting valid wills executed on the same day lack a unique maximum (resolved without reviving abolished notarized-will supremacy).
   - **Arts. 1124 & 1128 Policy Asymmetries**: Opposite silence defaults (heirs implicitly accept if no written renunciation before estate division vs. non-heir legatees implicitly renounce after 60 days from knowledge) and infinite direct-line subrogation vs. depth-1 collateral subrogation.

---

## Reading Guide (From Foundations to Full Proofs)

- **Online Portal (Bilingual EN / ZH)**: [**https://www.yykspace.com/lean-cn-law/en/**](https://www.yykspace.com/lean-cn-law/en/)
- **Start Here (Zero-Prerequisite Primer)**: [What Is Lean: Principles, Architecture & Vision](https://www.yykspace.com/lean-cn-law/en/docs/about-lean.html)
- **Public Reports Series** (accessible, illustrated, example-driven essays for general readers):
  - [Phase-1 Public Report: *When Mathematical Proof Enters Statutory Law*](https://www.yykspace.com/lean-cn-law/en/public/phase-1.html)
- **Research Reports Series** (comprehensive formal audits, amendment drafts, policy trade-offs, and article-to-theorem mapping):
  - [Phase-1 Research Report: *Formal Verification and Legislative Proposals for Three Everyday PRC Statutes*](https://www.yykspace.com/lean-cn-law/en/research/phase-1.html) ([Whitepaper MD](docs/en/findings-for-public.md) | [Amendment Proposals MD](docs/en/amendment-proposals.md) | [Legal Mapping MD](docs/en/legal-mapping.md))
  - [Phase-2 Research Report (v0.2 In Progress): *Enterprise Bankruptcy Law, Company Law, Criminal Law General Provisions & Judicial Interpretations*](https://www.yykspace.com/lean-cn-law/en/research/phase-2.html) (covering the *Enterprise Bankruptcy Law*, 2023 *Company Law*, *Criminal Law* General Provisions, 6 labor JIs, 26 civil JIs, the *Labor Contract Law* Art. 20 supplement, and skeleton verification of Civil Code Books IV (Personality Rights), V (Marriage and Family) and VII (Tort Liability))
- **Roadmap, Audit Archive & Contributing**:
  - [Evolution Roadmap](https://www.yykspace.com/lean-cn-law/en/docs/roadmap.html) ([Markdown](docs/en/ROADMAP.md))
  - [Multi-Round Independent Audit Log](https://www.yykspace.com/lean-cn-law/en/docs/audit-log.html) ([Markdown](docs/en/audit-log.md))
  - [Contributing Guide](https://www.yykspace.com/lean-cn-law/en/docs/contributing.html) ([Markdown](CONTRIBUTING_EN.md))

---

## How to Contribute

Legal scholars, lawmakers, practitioners, and interested readers can contribute in two ways:

1. **Submit a Legal Lead or Doctrinal Review**: Open an issue using our [Legal Loophole Template](https://github.com/YinkaiYu/lean-cn-law/issues/new?template=legal-loophole.md), [Legal Review Template](https://github.com/YinkaiYu/lean-cn-law/issues/new?template=legal-review.md), or [New Statute Proposal Template](https://github.com/YinkaiYu/lean-cn-law/issues/new?template=new-statute.md).
2. **Contribute via an AI Assistant**: Replace the bracketed note below and send it to your AI assistant (e.g., Qwen Office / 千问办公, Workbuddy, Doubao, DeepSeek Harness, Claude Code, Cursor):

```text
Please help me contribute to https://github.com/YinkaiYu/lean-cn-law: [describe the PRC statute, loophole example, or review fix]. Please clone the repository, read its AGENTS.md first, follow its workflow and checks, and prepare a PR.
```

---

## Related Open-Source Projects

- **[`lexifina/china-law`](https://github.com/lexifina/china-law)**: Preserves historical revisions of PRC statutes in Git, with its bug-detection directory still marked unrun.
- **[`lexifina/lean-us-law`](https://github.com/lexifina/lean-us-law)**: Formalizes U.S. federal statutory law in Lean 4.
- **[`laubeing-droid/legal-math-modeling`](https://github.com/laubeing-droid/legal-math-modeling)**: Focuses on abstract mathematical jurisprudence built on Mathlib alongside legal-practice AI tooling.
- **LEAN-CHINA-LAW (this project)**: Focuses on **lightweight pure Lean 4 (zero Mathlib) verbatim auditing of active PRC statutes, concrete defect and pre-enactment amendment proofs, and dual-track Public & Research Reports**, while remaining data-compatible with `china-law` for expansion across the full Civil Code, Company Law, Bankruptcy Law, and Criminal Law.

---

## Contributors, License & Disclaimer

This project is co-built equally by the open-source community. We sincerely thank every contributor to formal modeling, doctrinal review, issue reporting, and statutory curation (automatically synced in alphabetical order by GitHub username; see [GitHub Contributors](https://github.com/YinkaiYu/lean-cn-law/graphs/contributors) for the live graph):

<!-- contributors:start -->
<table>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/alan-yahya">
        <img src="https://avatars.githubusercontent.com/u/67372285?v=4&amp;s=96" width="64" height="64" alt="alan-yahya" /><br />
        <sub><b>@alan-yahya</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/asecond001">
        <img src="https://avatars.githubusercontent.com/u/45568874?v=4&amp;s=96" width="64" height="64" alt="asecond001" /><br />
        <sub><b>@asecond001</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/congwen-dotcom">
        <img src="https://avatars.githubusercontent.com/u/319395646?v=4&amp;s=96" width="64" height="64" alt="congwen-dotcom" /><br />
        <sub><b>@congwen-dotcom</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/crazywoola">
        <img src="https://avatars.githubusercontent.com/u/100913391?v=4&amp;s=96" width="64" height="64" alt="crazywoola" /><br />
        <sub><b>@crazywoola</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/LianghongMo">
        <img src="https://avatars.githubusercontent.com/u/119024240?v=4&amp;s=96" width="64" height="64" alt="LianghongMo" /><br />
        <sub><b>@LianghongMo</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/maix00">
        <img src="https://avatars.githubusercontent.com/u/59402841?v=4&amp;s=96" width="64" height="64" alt="maix00" /><br />
        <sub><b>@maix00</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/messyqokee">
        <img src="https://avatars.githubusercontent.com/u/59786486?v=4&amp;s=96" width="64" height="64" alt="messyqokee" /><br />
        <sub><b>@messyqokee</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/picasso250">
        <img src="https://avatars.githubusercontent.com/u/1884104?v=4&amp;s=96" width="64" height="64" alt="picasso250" /><br />
        <sub><b>@picasso250</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/weartem13">
        <img src="https://avatars.githubusercontent.com/u/146886523?v=4&amp;s=96" width="64" height="64" alt="weartem13" /><br />
        <sub><b>@weartem13</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/WenjieChenfromChina">
        <img src="https://avatars.githubusercontent.com/u/159882841?v=4&amp;s=96" width="64" height="64" alt="WenjieChenfromChina" /><br />
        <sub><b>@WenjieChenfromChina</b></sub>
      </a>
    </td>
  </tr>
  <tr>
    <td align="center" width="145">
      <a href="https://github.com/YinkaiYu">
        <img src="https://avatars.githubusercontent.com/u/104674783?v=4&amp;s=96" width="64" height="64" alt="YinkaiYu" /><br />
        <sub><b>@YinkaiYu</b></sub>
      </a>
    </td>
    <td align="center" width="145">
      <a href="https://github.com/Zhen1999">
        <img src="https://avatars.githubusercontent.com/u/64884652?v=4&amp;s=96" width="64" height="64" alt="Zhen1999" /><br />
        <sub><b>@Zhen1999</b></sub>
      </a>
    </td>
  </tr>
</table>
<!-- contributors:end -->

- **License**: Code, formalizations, and documentation are licensed under **Apache License 2.0** ([`LICENSE`](LICENSE)). Verbatim PRC statutory and judicial texts in `corpus/` are public-domain state-organ documents under Article 5(1) of the PRC Copyright Law ([`NOTICE`](NOTICE)).
- **Disclaimer**: This repository is strictly for legislative research, legal scholarship, and educational purposes; it does not constitute formal legal, tax, or HR advice for any specific case.
