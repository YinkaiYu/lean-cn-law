# 项目决策记录 · Project Decisions

本文件沉淀由**人类维护者**正式拍板、对后续架构、审查流程、公开定性或外部兼容性具有约束力的关键决定。每条记录写明**日期、决定内容、核心理由、适用范围与讨论出处**；后续新决定取代旧决定时互相链接。尚未拍板的方案继续留在对应 Issue 或 PR 中讨论。

This log records confirmed choices made by **human maintainers** that shape architecture, review workflow, public classifications, or external compatibility. Each entry states the **date, decision, rationale, scope, and source discussion**; superseding decisions link back to prior entries. Open proposals remain in their respective Issues or PRs.

---

## 2026-12-11 · 社区组织与项目官网 / Community organization and project website

项目发起人决定将仓库迁入同名 GitHub 组织，使公众可以用社区名称找到项目并参与维护。法律语料、Lean 模型与站点源文件由[项目仓库](https://github.com/lean-cn-law/lean-cn-law)共同维护，[组织官网](https://lean-cn-law.github.io/)以根地址发布双语内容。

The project founder transferred the repository to the GitHub organization of the same name so contributors can find and maintain the project under a shared identity. The [project repository](https://github.com/lean-cn-law/lean-cn-law) holds the legal corpus, Lean models and website sources. The [organization website](https://lean-cn-law.github.io/) publishes both language editions.

## 2026-12-11 · 单审三维独立审查与人类维护者决策机制 / Single-Reviewer 3D Audit & Human Maintainer Decisions

- **决定（ZH）**：将实质性 PR 的对抗性审查由“三路独立子智能体并行”调整为**一名独立只读审查者（或单个独立子智能体）同步覆盖法定原文忠实度、形式化与工程严谨性、立法技术与双语表达三个维度**，迭代整改至 `VERDICT: CONVERGED` 后合入；同时明确凡涉及项目方向、公开发现定性、稳定接口/生态兼容及发版投稿的重大取舍，必须向人类维护者提问并在此沉淀理由。
- **Decision (EN)**: Streamline substantive PR audits from three separate parallel reviewers to **one independent read-only reviewer (or single subagent) covering all three dimensions**—statutory fidelity, formalization & engineering rigor, and legislative technique & bilingual communication—iterating to `VERDICT: CONVERGED`; escalate project-scope, public-classification, interface/ecosystem-compatibility, and release/publication choices to human maintainers and log confirmed rationale here.
- **理由 / Rationale**：显著加快高并发社区 PR 的合入节奏并降低协作开销，同时保持全量核验与三个维度的完整审查覆盖；将人类维护者的方向性判断持久化，方便跨会话与多协作者保持一致。
- **适用范围 / Scope**：自 PR #35 合入起生效，具体执行细则见 [`docs/maintainer-playbook.md`](maintainer-playbook.md)（[English](en/maintainer-playbook.md)）；既有历史审计日志保持原貌。

## 2026-12-11 · 部门规章分步收录与核验 / Departmental rules in two steps

部门规章的权威正文、条号和内部引用可以在独立 PR 中收录并核验，让其他贡献者能立即复用同一版本的语料。合入后在状态页标为“已收录，结构已核验”，列出下一项待证明的实质规则，尽快衔接后续建模。实质规则的定理通过公理审计后，再标明相应条款已完成语义核验。首个适用案例是《受益所有人信息管理办法》。[语料 PR #30](https://github.com/YinkaiYu/lean-cn-law/pull/30) · [当前任务](STATUS.md)

A standalone PR may add a departmental rule’s official text and verify its article numbers and internal references so other contributors can reuse the same edition. Once merged, record “text included, structure verified” on the status page and identify the next substantive rule for prompt formalization. Mark the corresponding provision as semantically verified once its theorems pass the axiom audit. The first application is the *Measures for the Administration of Beneficial Ownership Information*. [Corpus PR #30](https://github.com/YinkaiYu/lean-cn-law/pull/30) · [Current work](en/STATUS.md)

## 2026-12-11 · 疑似缺陷的法学复核与勘误 / Reviewing and correcting candidate findings

模型给出反例时，记录它依赖的法条版本、解释和事实前提。法学读者提出异议后，对照其引用的司法解释、案例及适用范围复核。若反例来自编码或前提偏差，修正模型并重新验证；若证明成立但不足以支持原先的法学定性，保留证明，在当前报告说明争议，将该项移出已确认缺陷的统计。勘误应说明原判断、复核依据和改动，链接已发表的历史版本。[法学复核 #27](https://github.com/YinkaiYu/lean-cn-law/issues/27) · [同时死亡推定 #19](https://github.com/YinkaiYu/lean-cn-law/issues/19)

For each counterexample, state the edition, interpretation and factual assumptions it depends on. Evaluate reviewers’ objections against the cited judicial interpretations and cases within their scope. Correct and rerun a model when its encoding or assumptions caused the result. When a proof holds but does not establish the claimed legal defect, retain the proof, explain the dispute in the current report and exclude the item from confirmed-defect totals. Link the published version and explain the original conclusion, the evidence and the correction. [Doctrinal review #27](https://github.com/YinkaiYu/lean-cn-law/issues/27) · [Simultaneous death #19](https://github.com/YinkaiYu/lean-cn-law/issues/19)
