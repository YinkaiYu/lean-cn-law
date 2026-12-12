# 文档系统总导航（Documentation Index）

本页为 `lean-cn-law` 文档体系的唯一入口索引，按“长期宪法 → 协作手册 → 动态路线图与状态 → 核心验证报告 → 部门法专题笔记”五层组织，避免长期规范与临时数据混杂。[English Index](en/README.md)

---

## 一、最高宪法与治理决策（长期稳定）

| 文档 | 定位 |
|---|---|
| [`AGENTS.md`](../AGENTS.md) | **仓库最高宪法与红线**：法条忠实度、纯内核零 `sorry`、公理审计、归档纯度与审查原则 |
| [`GOVERNANCE.md`](../GOVERNANCE.md) | **开源治理与合规规范**：角色分工、Stacked PR 协作、版权与 DMCA 防火墙（`local_refs/` 隔离规则） |
| [`docs/decisions.md`](decisions.md) | **项目决策日志**：历次由人类维护者确认的架构、定性、版本与兼容性决策 |

## 二、贡献者与工程操作手册

| 文档 | 定位 |
|---|---|
| [`CONTRIBUTING.md`](../CONTRIBUTING.md) | 面向社区贡献者与法学复核者的入门参与指南与线索模板 |
| [`docs/architecture.md`](architecture.md) | 形式化内核与多解释/权限/时空效力架构总览 |
| [`docs/developer-guide.md`](developer-guide.md) | 环境配置、全量校验流水线、分片构建、离线引用反查与新增法规操作指南 |
| [`docs/maintainer-playbook.md`](maintainer-playbook.md) | 维护者实操手册：PR 分流、三向独立审查、Fork CI 核准与发版规范 |
| [`docs/external-identifiers.md`](external-identifiers.md) | 跨法域法条标识（`/cn/...`）与 `lexifina/awesome-formal-law` 互操作字段说明 |

## 三、演进路线图与实时状态

| 文档 | 定位 |
|---|---|
| [`docs/ROADMAP.md`](ROADMAP.md) | 四阶段战略演进蓝图、M3.1–M3.6 四轨纵深里程碑与可认领队列 |
| [`docs/STATUS.md`](STATUS.md) | **自动同步的实时仪表盘**（由 `scripts/sync_registry.py --sync-status` 生成，勿手改数字） |

## 四、核心研究报告、内部技术报告与跨法复核记录

| 文档 | 定位 |
|---|---|
| [`reports/national_310_static_audit.md`](../reports/national_310_static_audit.md) | **内部技术报告**：全国 300 部现行法律零大模型确定性静态体检（附[九大部门法定义评审包](../reports/expert_review_packets/)） |
| [`reports/national_300_semantic_audit/README.md`](../reports/national_300_semantic_audit/README.md) | **内部技术报告与认领队列**：全国 300 部现行法律双推理模型全量语义扫雷与对抗盲审分部门核查清单 |
| [`reports/legislative_predictive_power.md`](../reports/legislative_predictive_power.md) | **内部技术报告**：基于 `lexifina/china-law` 立法史的修法预测力实证回测 |
| [`reports/china_law_upstream_errata.md`](../reports/china_law_upstream_errata.md) | 上游 `lexifina/china-law` 310 部对账与勘误清单（已反哺至 `lexifina/china-law#1`） |
| [`docs/findings-for-public.md`](findings-for-public.md) | 现行登记发现与法学三类定性总表（同步渲染至在线站点） |
| [`docs/legal-mapping.md`](legal-mapping.md) | 法条条文 ↔ Lean 4 定理全量双向映射索引 |
| [`docs/amendment-proposals.md`](amendment-proposals.md) | 候选修法补丁与 2026 年《企业破产法》二审稿事前压力测试对照 |
| [`docs/interpretation-crosscheck.md`](interpretation-crosscheck.md) | 32 件司法解释与登记发现的双向复核清单 |
| [`docs/rule-pairs.md`](rule-pairs.md) | 跨法条逻辑冲突与 Z3 + Lean 自动反例见证记录 |
| [`docs/audit-log.md`](audit-log.md) | 历次独立交叉审查与收敛归档日志 |

## 五、部门法专题笔记索引

> **新文档归档规范**：历史已发布并被外部引用的单题笔记保持原路径稳定；**今后新增的部门法专题研究笔记统一放入 `docs/topics/<dept>/`**（如 `docs/topics/tax/`、`docs/topics/civil/`、`docs/topics/labor/`），不再平铺在 `docs/` 根目录。

- **宪法与立法法**：[`legislation-law.md`](legislation-law.md)（2023 年《立法法》120 条逐条索引）、[`legislation-foundations.md`](legislation-foundations.md)、[`legislation-npc.md`](legislation-npc.md)、[`legislation-local.md`](legislation-local.md)、[`legislation-review.md`](legislation-review.md)
- **民法与商法**：[`civil-judicial-interpretations.md`](civil-judicial-interpretations.md)、[`commercial-rules.md`](commercial-rules.md)（公司法与企业破产法专题）
- **劳动与社会法**：[`labor-judicial-interpretations.md`](labor-judicial-interpretations.md)
- **财税法（企业所得税与增值税）**：[`tax-recovery.md`](tax-recovery.md)、[`small-low-profit-cit.md`](small-low-profit-cit.md)、[`domestic-annual-tax-base.md`](domestic-annual-tax-base.md)、[`domestic-annual-final-tax.md`](domestic-annual-final-tax.md)、[`domestic-annual-settlement.md`](domestic-annual-settlement.md)、[`domestic-annual-tax-acceptance.md`](domestic-annual-tax-acceptance.md)、[`domestic-annual-tax-rows.md`](domestic-annual-tax-rows.md)、[`five-year-loss-carryforward.md`](five-year-loss-carryforward.md)、[`nonresident-equity-installments.md`](nonresident-equity-installments.md)、[`advertising-carryforward.md`](advertising-carryforward.md)、[`business-entertainment-adjustment.md`](business-entertainment-adjustment.md)、[`production-machine-depreciation.md`](production-machine-depreciation.md)、[`public-benefit-donation.md`](public-benefit-donation.md)、[`wage-and-welfare-adjustment.md`](wage-and-welfare-adjustment.md)、[`vat-rate-edges.md`](vat-rate-edges.md)、[`vat-domestic-output.md`](vat-domestic-output.md)、[`vat-current-settlement.md`](vat-current-settlement.md)、[`vat-additional-credit.md`](vat-additional-credit.md)、[`vat-credit-transition.md`](vat-credit-transition.md)、[`vat-credit-carryforward.md`](vat-credit-carryforward.md)
