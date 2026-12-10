# Project Status & Documentation Map

**Snapshot Date**: 11 December 2026 · **Current Stage**: Stage II (`v0.2`) · [Verified `main` Snapshot `cb34d05`](https://github.com/lean-cn-law/lean-cn-law/tree/cb34d0569f1b241def565ba2e2224a2be9bcb767) · [中文](../STATUS.md)

---

## 1. Verified main snapshot

| Metric | Count | Source |
|---|---:|---|
| Current normative texts / separately archived editions | **47 / 1 historical edition** | [Corpus manifest](../../corpus/manifest.json) |
| Current numbered articles / unnumbered replies | **2623 + 1 reply** | [Structural audit](../../reports/skeleton_audit.json) |
| Live in-corpus references / historical locations | **679 / 1** | [Reference proofs](../../CnLaw/Generated/SkeletonProofs.lean) |
| Lean source files / public theorems | **87 / 634** | [Axiom audit](../../CnLaw/AxiomAudit.lean) |
| Registered findings and legal assessments | **22 total, 19 classifications retained, 3 under review** | [Current summary](../../results/summary.json). Retained classifications include **5 legislative technical defects**. |

## 2. Recent results

| Area | Verified results |
|---|---|
| Legal review | The simultaneous-death model compares both parties' other heirs and examines two readings for a three-person case. All registered findings have been cross-checked against 32 judicial texts. The original reasoning and current assessments for notice pay and conflicting same-day wills are recorded. [Model revision](https://github.com/lean-cn-law/lean-cn-law/pull/25) · [Interpretation cross-check](interpretation-crosscheck.md) · [Current errata](https://github.com/lean-cn-law/lean-cn-law/pull/49) |
| Bankruptcy and company law | Verified reorganization class votes, selected Article 87 cramdown conditions, the priority of claims arising from directors’, supervisors’ and senior executives’ return of specified wage income, the starting dates for bankruptcy avoidance periods, and the two votes required for a capital reduction with one affected share class. Four groups of provisions were compared with the second-reading bankruptcy draft. [Phase 2 research report](../../site/en/research/phase-2.html) · [Draft comparison](https://github.com/lean-cn-law/lean-cn-law/pull/52) |
| Civil and criminal law | Merged work on security priority, liquidated damages and earnest money, guarantor recourse and guarantee periods, and commutation and parole. [Four topics and their scope](https://github.com/lean-cn-law/lean-cn-law/issues/34#issuecomment-7601532743) |
| Tax and filing rules | Both statutory income tax schedules are in the corpus. The comprehensive-income rates can be checked bracket by bracket. Article 3 of the beneficial ownership measures has been checked for all declaration-based exemption conditions, including capital of RMB 10 million and one fen above. [Tax schedules](https://github.com/lean-cn-law/lean-cn-law/pull/43) · [Filing exemption](https://github.com/lean-cn-law/lean-cn-law/pull/46) |
| Editions and legislative competence | Two editions of the Labor Contract Law can be checked by effective date and textual position. The Legislation Law model covers selected competence, delegation and conflict-resolution rules. [Edition history](https://github.com/lean-cn-law/lean-cn-law/pull/54) · [Legislation Law verification](https://github.com/lean-cn-law/lean-cn-law/pull/57) |

Find claimable work on the [four-stage roadmap](ROADMAP.md) and current discussions in [Issues](https://github.com/lean-cn-law/lean-cn-law/issues) and [Pull Requests](https://github.com/lean-cn-law/lean-cn-law/pulls).

## 3. Documentation Architecture (Separation of Concerns)

To keep long-term standards cleanly separated from fast-moving milestone counts, each document has one clear role:

| Document | Role & Update Cadence |
|---|---|
| [`AGENTS.md`](../../AGENTS.md) | **Supreme Constitution & Red Lines** (timeless; no volatile counts) |
| [`README.md`](../../README.md) / [`README_EN.md`](../../README_EN.md) | **Public Front Door, Flagship Example & Q&A** (for all readers) |
| [`CONTRIBUTING_EN.md`](../../CONTRIBUTING_EN.md) / [`developer-guide.md`](developer-guide.md) / [`maintainer-playbook.md`](maintainer-playbook.md) | **Long-Term Operating Manuals** (contributing, architecture, review & release) |
| [`ROADMAP.md`](ROADMAP.md) | **Four-Stage Vision & Claimable Backlog** (checked off as milestones land) |
| [`STATUS.md`](STATUS.md) (this page) | **Living Status Snapshot** (refreshed on milestones, errata, or releases) |
| [`docs/decisions.md`](../decisions.md) | **Maintainer Decision Log** (recorded human governance & compatibility choices) |
| `site/en/research/phase-1.html` / [`audit-log.md`](audit-log.md) | **Archived Research & Audit History** (immutable historical record) |

## 4. Release Tagging & Reproducibility

- **Versioning**: Group milestone deliverables in GitHub Milestones and tag verified `main` commits with semantic versions—`v0.x.0` for new statutory domains or capabilities, `v0.x.y` for doctrinal errata or model fixes, leading to `v1.0.0` once the core foundation matures (initial tag and compatibility guarantees are decided by human maintainers).
- **Academic Reproducibility**: Cite both the exact Git commit hash and pinned corpus edition when reproducing or referencing results.
