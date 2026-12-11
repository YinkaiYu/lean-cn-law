# 文档相对链接审计

`scripts/audit_doc_links.py` 是一个确定性的静态筛查工具，检查仓库文档中的相对链接是否指向真实存在的文件与标题锚点，同时对本仓库的语料清单做 fail-closed 校验。它是一个**纯检查器**：默认不落盘任何报告，结果只取决于当前文档内容。本页说明其目标、命令行接口、报告结构与边界。[English](en/doc-link-audit.md)

---

## 一、目标

- **确定性**：同一份仓库内容总是产出逐字节相同的检查结果，便于在本地与 CI 中重复执行。
- **全量覆盖**：扫描仓库中所有现行文档页面，不设文件名排除名单，避免页面被永久漏审。
- **纯检查**：不在仓库内提交会随文档增减而必然过期的报告；报告仅在显式请求时输出到调用者指定的路径。
- **fail-closed**：语料清单缺字段、文件缺失、SHA-256 不匹配或解析失败时直接报错退出，而不是静默跳过。

## 二、扫描范围

默认扫描以下 Markdown 文件，且全部纳入审计、无任何例外：

- `docs/*.md`
- `docs/en/*.md`
- 根目录 `AGENTS.md`、`README.md`、`README_EN.md`、`CONTRIBUTING.md`、`CONTRIBUTING_EN.md`

只校验语料清单中的现行语料（`corpora`），不扫描 `historical_editions`。

## 三、解析规则

1. 先去除围栏代码块（```` ``` ````/```` ~~~ ````）与行内代码，再解析 `[text](target)` 形式的链接。
2. 形如 `https:`、`http:`、`mailto:`、`paseo:`、`tel:`、`data:` 等带协议前缀的目标记为外部链接并跳过，不检查可达性。
3. 其余目标按相对路径解析（相对源文件所在目录）。
4. 目标文件不存在 → 记入 `broken_file`。
5. 目标含 `#anchor` 且目标为 Markdown 文件时，按 GitHub 风格标题 slug 校验锚点；`#L12`/`#L12-L34` 行号锚点视为合法。
6. 存在 `broken_file` 或 `broken_anchor` 时，命令以非零退出码失败，并把摘要写入标准错误。

越出仓库根的目标在 `broken_file[].resolved` 中统一记录为**规范化的相对 POSIX 路径**（例如 `../outside/missing.md`），绝不以 `/` 开头，也不包含机器相关的绝对路径，因此不同机器、不同父目录下结果一致。

## 四、命令行

```bash
python3 scripts/audit_doc_links.py             # 扫描全量页面并检查断链（默认同 --check）
python3 scripts/audit_doc_links.py --check     # 与默认行为相同
python3 scripts/audit_doc_links.py --json PATH # 额外把完整报告写到 PATH（可选，不提交）
```

退出码：

| 退出码 | 含义 |
|---:|---|
| 0 | 通过：未发现断链或坏锚点 |
| 1 | 发现 `broken_file` 或 `broken_anchor`，摘要已写入标准错误 |
| 2 | fail-closed 错误：输入无法读取、语料校验失败或报告无法写入 |

## 五、报告结构

默认不写任何文件。仅在显式传入 `--json <path>` 时，完整报告写入该路径，使用 `ensure_ascii=False`、`indent=2`，以单个换行结尾，方便复现与排查。仓库内**不提交**任何链接审计报告。

```json
{
  "schema_version": 1,
  "tool": "scripts/audit_doc_links.py",
  "scope": { "files": ["docs/...", "README.md"] },
  "corpus": {
    "manifest": "corpus/manifest.json",
    "current_corpora": 52,
    "sha256_verified": 52,
    "parsed": 52
  },
  "summary": {
    "files_scanned": 44,
    "internal_links": 1449,
    "external_links_skipped": 387,
    "broken_file": 0,
    "broken_anchor": 0
  },
  "broken_file": [
    { "source": "docs/x.md", "line": 3, "target": "../../missing.md", "resolved": "../missing.md" }
  ],
  "broken_anchor": [
    { "source": "docs/x.md", "line": 4, "target": "y.md#bad", "anchor": "bad" }
  ],
  "skipped_external": [
    { "source": "docs/x.md", "line": 5, "scheme": "https", "target": "https://example.com" }
  ]
}
```

所有列表按 `(source, line, target)` 稳定排序。

## 六、语料校验

对 [`corpus/manifest.json`](../corpus/manifest.json) 与每个现行语料执行：

- `corpora` 非空且为列表，每项为对象且 `id`、`local_file`、`sha256` 非空；
- `id` 不重复；
- `local_file` 存在；
- 文件 SHA-256 与清单一致；
- 可用 `scripts/parsers.py` 的只读接口成功解析（`single_md` / `per_article_dir` / `unnumbered_reply`）。

任一条件不满足即以退出码 2 报错。

## 七、边界

- 本工具只做**确定性筛查与索引**，不判断链接是否“在法律上正确”，也不对任何法条、结论或定性作评价。
- 它不校验外部 URL 的可达性，也不渲染 Markdown。
- 锚点采用 GitHub 风格 slug 近似；非 GitHub 渲染器（如其它站点生成器）可能有不同规则。
- 测试位于 [`scripts/tests/test_doc_link_audit.py`](../scripts/tests/test_doc_link_audit.py)。
