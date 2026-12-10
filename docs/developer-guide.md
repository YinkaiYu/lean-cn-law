# 仓库架构与开发者指南

> **定位说明**：仓库最高原则与不可妥协红线见根目录 [`AGENTS.md`](../AGENTS.md)；PR 审查与发布维护实操见 [`docs/maintainer-playbook.md`](maintainer-playbook.md)；阶段快照与维护者决策见 [`docs/STATUS.md`](STATUS.md) 与 [`docs/decisions.md`](decisions.md)。本文档属于仓库普通文档系统，提供目录结构、工具链环境、全量校验流水线以及新增一部中国法律的标准开发步骤。

---

## 一、目录结构与变更边界

```text
lean-cn-law/
├── corpus/                 # 官方规范性文本逐字原文 + manifest.json（仅通过 fetch_corpus.py 更新）
├── CnLaw/
│   ├── Kernel/             # 手写核心原语（Basic, Fault, Norm, Index），对齐 lexifina/lean-us-law
│   ├── Generated/          # scripts/build_skeleton.py 自动生成，严禁手改！
│   ├── Semantics/          # 手写深度语义建模与修法补丁定理（按法域分模块维护）
│   └── AxiomAudit.lean     # 全量公开定理 #print axioms 审计文件
├── scripts/
│   ├── civil_source_specs.json # 民法典及民事司法解释官方来源、文号、版本与 SHA-256 锁定配置
│   ├── civil_sources.py    # 民事司法解释规格加载与 fail-closed 完整性校验
│   ├── court_sources.py    # 最高法/政府官网限定正文抓取与 SHA-256 锁定器
│   ├── fetch_corpus.py     # 拉取官方条文并生成 SHA-256 清单
│   ├── parsers.py          # 多格式解析器（单文件、逐条目录及无条号批复）
│   ├── build_skeleton.py   # 生成 Lean 骨架、分块引用证明（allRefsOk_append）、reports/ 与 results/（含 --check）
│   ├── build_site.py       # 合成双语研究报告（实时计算定理与语料指标）与在线项目文档（含 --check）
│   ├── sync_contributors.py # 汇总提交、PR、Issue 及讨论与逐行审查评论的作者，刷新网站与双语 README 贡献者墙
│   ├── test_labor_corpus.py # 官网抓取范围及局部废止回归测试
│   ├── tests/              # 官网正文抽取、民事语料防篡改、贡献者同步与仓库基建单元测试
│   └── verify.py           # 一键全量校验脚本
├── reports/                # 骨架审计统计 JSON（自动生成）
├── results/                # 对齐 lexifina/lean-us-law SCHEMA.md 的结构化缺陷表（自动生成）
├── docs/                   # 中英双语研究文档、开发者指南与维护者手册（含 docs/en/）
├── site/                   # 中英双语在线门户、assets/{app.js, contributors.json}、分期报告与科普页面
├── Main.lean               # 可执行审计入口（lake exe cnlaw-audit）
├── LICENSE                 # Apache License 2.0
├── NOTICE                  # 官方规范性文本公有领域版权说明（著作权法第5条第1项）
├── .gitattributes          # 统一 LF 换行（防止 Windows CRLF 破坏 --check 与 lean-toolchain）
├── lakefile.toml           # Lake 构建清单（纯 Lean 4，无外部包依赖）
├── lake-manifest.json      # 锁定零外部包依赖清单
└── .github/                # CI 验证（ci.yml）、Pages 部署（pages.yml）、贡献者同步（contributors.yml）与 Issue/PR 模板
```

**严禁手改文件**：`CnLaw/Generated/*.lean`、`reports/skeleton_audit.json`、`results/*`、`site/research/*.html`、`site/docs/*.html`（除手写 `about-lean.html` 外）以及 `README.md` / `README_EN.md` 中 `<!-- contributors:start --> ... <!-- contributors:end -->` 之间的自动生成区块。

---

### 固定引用所用的文本版本

`CnLaw.CorpusPosition.pin` 接收已有的 `Loc`，在生成骨架中查找条号及款位，返回含语料 ID、清单 SHA-256、`ArticleId` 和条内路径的 `TextPosition`。刑法第十七条之一的条号是 `⟨17, 1⟩`、路径为 `[]`；第十七条第一款的条号是 `⟨17, 0⟩`、路径为 `[1]`。

`CorpusPosition.resolveAt` 按指定日期查询仓库已登记的效力时间窗。当前支持条与款；未知文本版本、缺少时间窗的条款和更深的路径返回 `unknownTarget`。例如《劳动争议司法解释（一）》第 32 条第 1 款的时间窗在 2025 年 9 月 1 日结束，第 2 款仍在窗内。[接口与机检算例](../CnLaw/Semantics/CorpusPosition.lean)

`CorpusPosition.pinPath` 在现行或历史文本中校验完整路径。例如《个人所得税法实施条例》第六条第一款第五项第四目的路径为 `[1, 5, 4]`，同项第五目返回空。生成器读取原文所印的项、目编号；“前条”按本版正文顺序解析。普通条和增设条使用同一 `ArticleId` 身份，旧的 Python 整数键和 Lean `Loc` 入口仍可使用。

`CorpusPosition.pinAt` 先查当日有效的文本版本，再定位该版的条款。《劳动合同法》2007 年文本第 57 条自 2008 年 1 月 1 日生效；即使在 2012 年 12 月 28 日修法决定公布后，直到 2013 年 6 月 30 日仍定位旧版。7 月 1 日起定位修正文本，第 57 条新增的四项可逐项查询。特定合同的过渡安排还需适用修改决定。旧版随清单的 `historical_editions` 获取、校验，现行覆盖统计只计 `corpora`。修法事件关联实际改动的四个条号，旧、新位置分别固定正文摘要。[修法决定](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/201307/t20130701_780700.html) · [事件记录](../corpus/edition_events.json)

通用时间与位置模块只依赖 `Kernel`。`Generated.EditionHistory` 从语料清单与事件生成数据，领域语义模块按需导入。新增历史版本时登记文本、效力日期和沿革关系，运行 `build_skeleton.py` 后核验；其他法律的语义模块无需调整。

## 二、开发环境与一键校验流水线

- **锁定 Lean 工具链**：参见根目录 [`lean-toolchain`](../lean-toolchain)（纯 Lean 4 `v4.36.0`，无 Mathlib 外部包依赖；必须保持 UTF-8 无 BOM + LF `\n` 换行）。
- **Python 环境**：Python 3.10+（所有核心脚本仅依赖 Python 标准库，零第三方依赖）。
- **Windows / WSL 环境注意**：在 Windows 开发机上，Lean 工具链位于 WSL（`~/.elan/bin`），请通过 `python scripts/verify.py` 统一调用，**切勿并发启动多个 `lake build` 进程**以免触发 Lake 文件锁冲突。

每次提交或提请审查前，请在仓库根目录依次运行：

```sh
python scripts/build_skeleton.py --check
python scripts/build_site.py --check
python scripts/sync_contributors.py --check
python scripts/verify.py
```

`scripts/verify.py` 会按序执行 8 项核验：
1. 语料 SHA-256 完整性与民事司法解释版本锁定核验（对比 `corpus/manifest.json`）；
2. `scripts/tests/` 单元测试套件；
3. `build_skeleton.py --check` 与 `sync_contributors.py --check`（离线同步一致性检查）；
4. `scripts/test_*.py` 语料抓取回归测试；
5. 平衡词法注释与字符串剥离后的全量 Lean 源码扫描（断言零 `sorry` / `admit` / `native_decide` / 自定义 `axiom`）；
6. 核对所有公开 `theorem` 与 `SEMANTIC_FAULTS` 声明均已在 `CnLaw/AxiomAudit.lean` 中完成一一登记；
7. `lake build` 与 `lake exe cnlaw-audit`（全项目编译与实务算例输出）；
8. `lake env lean CnLaw/AxiomAudit.lean`（断言全部定理仅依赖 `{propext, Classical.choice, Quot.sound}`，零 `sorryAx` 与 `Lean.ofReduceBool`）。

---

## 三、新增一部中国法律的标准流程（5 步 Recipe）

1. **收录权威原文**：在 `scripts/fetch_corpus.py`（或专项配置如 `scripts/civil_source_specs.json`）中注册新法律的权威来源、效力位阶（`norm_level`）、路径与生效日期，运行 `python scripts/fetch_corpus.py` 拉取文本并锁定 SHA-256。
2. **生成规范骨架**：在 `scripts/build_skeleton.py` 的 `MODULE_NAMES` 中添加映射并运行 `python scripts/build_skeleton.py`，自动生成条号连续性、括号配对、开放纹理统计及**分块 `allRefsOk_append` 交叉引用内核证明**（无需全局 `maxRecDepth`）。
3. **语义精装与边界定理（如适用）**：在 `CnLaw/Semantics/<LawName>.lean` 中编写可执行模型、性质定理、发现的漏洞定理以及**经证明消除漏洞的修法草案补丁定理**：
   - 金额统一用整数“分”（`Nat`），继承/比例份额用正分母有理数，杜绝浮点误差；
   - 对返回 `Option` 的规则函数，须做好防御性输入校验（如类别隔离、零值拦截）并补充 `none` 分支与边界值的全称量化定理。
4. **注册审计入口与结构化报表**：将新模块引入 `CnLaw.lean`、`Main.lean` 与 `CnLaw/AxiomAudit.lean`；若存在经严格证明的漏洞或规则盲区，将其登记入 `scripts/build_skeleton.py` 的 `SEMANTIC_FAULTS` 并重跑 `python scripts/build_skeleton.py`。
5. **双语文档同步与全量核验**：
   - 在 `docs/findings-for-public.md`、`docs/amendment-proposals.md`、`docs/legal-mapping.md`（及 `docs/en/` 英文版）的 **`<!-- phase:v0.2 -->` 标记下方**追加增量内容（保持第一期归档纯度零变动）；
   - 不要在开发 PR 中混入 `site/public/` 图文公众报告；
   - 运行 `python scripts/build_site.py`（第二期语料与定理计数将通过 `compute_repo_metrics()` 自动实时聚合，无需手改硬编码数字）；
   - 依次跑通 `build_skeleton.py --check`、`build_site.py --check`、`sync_contributors.py --check` 与 `verify.py`。

`OpenTextureTag` 记录解析器在原文中命中的显性裁量用语，可供法学复核。即使条文没有命中，具体案件仍可能需要判断某项补贴是否计入工资。建模时把这类认定作为输入，再证明给定认定后适用的规则与法律后果。模型使用的解释、事实前提及其范围应写入法条映射。[开放纹理讨论 #20](https://github.com/lean-cn-law/lean-cn-law/issues/20)

---

## 四、常见工程排障与约定

- **换行符**：Windows 下编辑后务必确保文件为 LF（`\n`）换行，避免触发 `--check` 失败或破坏 WSL 下的 `lean-toolchain`。
- **PowerShell 脚本片段**：在 PowerShell 中运行多行 Python 检查脚本时，请使用单引号 Here-String 管道（`@' ... '@ | python -`），避免双引号被 Shell 剥离。
- **GFM 原始 HTML 块**：在 Markdown 文件中，原始 HTML 块（如 `<table>...</table>` 及其后的 `<!-- contributors:end -->`）之后必须保留至少一个空行，后续 Markdown 列表才能被 GitHub 正常渲染。
- **动态贡献者墙**：网站所有内容页通过 `site/assets/app.js` 自动读取 `site/assets/contributors.json` 渲染页脚头像，新增贡献者时无须手改任何 HTML 文件。
