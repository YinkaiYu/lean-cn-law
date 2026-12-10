# 项目状态与文档分工

**快照日期**：2026 年 12 月 11 日 · **当前阶段**：第二阶段（v0.2） · [已核验主干快照 `cb34d05`](https://github.com/lean-cn-law/lean-cn-law/tree/cb34d0569f1b241def565ba2e2224a2be9bcb767) · [English](en/STATUS.md)

---

## 一、主干核验快照

| 指标 | 数值 | 数据源 |
|---|---:|---|
| 现行规范文本 / 另存历史版本 | **47 份 / 1 个历史版本** | [语料清单](../corpus/manifest.json) |
| 现行编号条文 / 无条号批复 | **2623 条 + 1 份批复** | [结构核验](../reports/skeleton_audit.json) |
| 库内有效互引 / 历史条文定位 | **679 处 / 1 处** | [引用证明](../CnLaw/Generated/SkeletonProofs.lean) |
| Lean 源文件 / 公开定理 | **87 个 / 634 条** | [公理审计](../CnLaw/AxiomAudit.lean) |
| 登记发现与法学定性 | **22 项，19 项沿用定性，3 项待复核** | [现行分类统计](../results/summary.json)，沿用定性的发现中有 **5 项**立法技术瑕疵 |

## 二、近期交付

| 工作方向 | 已核验成果 |
|---|---|
| 法学复核 | 同时死亡推定模型比较双方有无其他继承人，三人情形另列两种解释。32 件配套司法文本已与全库登记逐项对照，代通知金、同日抵触遗嘱等原判断的依据与现行定性可以追溯。[模型修订](https://github.com/lean-cn-law/lean-cn-law/pull/25) · [司法解释复核清单](interpretation-crosscheck.md) · [现行勘误](https://github.com/lean-cn-law/lean-cn-law/pull/49) |
| 破产与公司 | 已核验重整分组表决、第 87 条部分强制批准条件、董监高返还特定工资性收入后的债权分层及破产撤销期间的起算点，以及公司减资时股东会和一个受影响类别股会议的双重表决。另对破产法二审稿四组条文作了对照。[第二期研究报告](../site/research/phase-2.html) · [二审稿对照](https://github.com/lean-cn-law/lean-cn-law/pull/52) |
| 民事与刑事 | 担保顺位、违约金与定金、担保人追偿与保证期间，以及减刑、假释等专题已合入。[四项成果及边界](https://github.com/lean-cn-law/lean-cn-law/issues/34#issuecomment-7601532743) |
| 税务与备案 | 个税法两张税率附表已收录，可逐档核对综合所得模型。受益所有人信息管理办法第 3 条已核验全部免报条件，包括资本恰为 1,000 万元与高出 1 分的边界。[税率表](https://github.com/lean-cn-law/lean-cn-law/pull/43) · [承诺免报](https://github.com/lean-cn-law/lean-cn-law/pull/46) |
| 版本与立法权限 | 劳动合同法两版正文可按生效日和条文位置核对。立法法模型覆盖部分立法权限、授权条件与规范冲突的裁决路径。[版本沿革](https://github.com/lean-cn-law/lean-cn-law/pull/54) · [立法法核验](https://github.com/lean-cn-law/lean-cn-law/pull/57) |

可认领工作见[四阶段路线图](ROADMAP.md)，最新讨论与贡献见 [Issues](https://github.com/lean-cn-law/lean-cn-law/issues) 和 [Pull Requests](https://github.com/lean-cn-law/lean-cn-law/pulls)。

## 三、仓库文档体系分工

为避免长期规范与阶段性数字混杂，仓库文档按职责严格分层：

| 文档 | 定位与更新频率 |
|---|---|
| [`AGENTS.md`](../AGENTS.md) | **最高宪法与红线**（长期稳定，不写临时数字） |
| [`README.md`](../README.md) / [`README_EN.md`](../README_EN.md) | **公众门户、核心示范与 Q&A**（面向所有读者） |
| [`CONTRIBUTING.md`](../CONTRIBUTING.md) / [`docs/developer-guide.md`](developer-guide.md) / [`docs/maintainer-playbook.md`](maintainer-playbook.md) | **长期操作手册**（贡献流程、架构开发、审查与发版） |
| [`docs/ROADMAP.md`](ROADMAP.md) | **四阶段愿景与可认领任务清单**（随里程碑推进勾选） |
| [`docs/STATUS.md`](STATUS.md)（本页） | **阶段状态快照**（在里程碑交付、勘误或发版时刷新） |
| [`docs/decisions.md`](decisions.md) | **人类维护者决策记录**（沉淀架构、定性与兼容性取舍） |
| `site/research/phase-1.html` / [`docs/audit-log.md`](audit-log.md) | **已归档研究报告与历史审查日志**（归档快照不可篡改） |

## 四、版本发布与复现说明

- **版本控制**：里程碑交付使用 GitHub Milestone 聚合验收项，在已核验的 `main` 提交上打语义化标签——`v0.x.0` 标记新法域或新能力增量，`v0.x.y` 标记勘误或模型修正，待底座成熟后发布 `v1.0.0`（首个正式标签与兼容性承诺由人类维护者决定）。
- **学术复现**：引用或复现研究结论时，请同时注明对应的 Git 提交哈希与语料版本。
