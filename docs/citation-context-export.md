# 引用上下文导出（citation-context-export）

**性质**：M3.2 确定性静态审计工具的一项独立贡献。本工具只做确定性筛查与索引，**不构成法律定性**：它不判断一处引用是否有效、是否现行有效、是否过时，也不评价被引规范的效力等级。任何法律结论都必须由人工复核。

## 一、目标

- 只扫描 [`corpus/manifest.json`](../corpus/manifest.json) 的 `corpora`（现行语料），逐文件校验 SHA-256。
- 复用 [`scripts/parsers.py`](../scripts/parsers.py) 的只读解析接口，把引用定位到条、款与源文件行号。
- 用 `《([^》]{1,80})》` 抽取书名号引用，并记录引用前后各最多 40 字的原文上下文。
- 生成稳定排序、可逐字复现的 [`reports/citation_contexts.json`](../reports/citation_contexts.json)。

## 二、边界

- **只索引现行语料**：`historical_editions` 不扫描，历史版本正文不会进入报告。
- **只索引正文**：从 `<!-- INFO END -->` 元数据标记之后开始，到解析器认定的附录（附表、附件、附录）为止。
- **纯字面匹配**：不做语义解析、不做同名法规消歧、不跟踪引用链、不判断被引法规是否存在。
- **正则的已知限制**：标题超过 80 字或跨行时不会命中；标题内部若再用 `《》` 嵌套，会在第一个 `》` 处截断（常见的内层 `〈〉` 不受影响）。
- **条、款归属来自解析器**：条文之外的引用（如前言中的“根据《……》制定本规定”）照常收录，但 `article`、`paragraph` 记为 `null`。无条号批复沿用解析器的条号哨兵 `0`，报告中同样记为 `null`，此时 `paragraph` 表示批复的第几段。
- **行号与上下文**：`line_no` 是源文件从 1 开始的物理行号；上下文以该行为界，按字符截取，最多前后各 40 字。
- **fail-closed**：清单缺字段、语料文件缺失、SHA-256 不匹配或解析失败，一律报错并以非零状态退出。

## 三、命令行

```bash
# 写入报告（默认）
python3 scripts/export_citation_contexts.py

# 重新生成并与已提交报告逐字比较；不一致时非零退出
python3 scripts/export_citation_contexts.py --check

# 指定清单与报告路径（测试或临时导出）
python3 scripts/export_citation_contexts.py \
  --manifest corpus/manifest.json \
  --report reports/citation_contexts.json
```

## 四、报告 schema

顶层字段：

| 字段 | 类型 | 说明 |
|---|---|---|
| `schema_version` | string | 报告模式版本 |
| `generator` | string | 生成脚本路径 |
| `scope` | string | 扫描范围，明确为现行语料 |
| `disclaimer` | string | 声明本报告仅为字面索引，不作法律判断 |
| `totals` | object | 汇总统计 |
| `by_citing_law` | array | 按引用来源法统计，按引用数降序、`law_id` 升序 |
| `by_cited_title` | array | 被引标题前 50，按引用数降序、标题升序 |
| `citations` | array | 逐条引用记录，按下列顺序稳定排序 |

`totals`：

| 字段 | 说明 |
|---|---|
| `corpora_scanned` | 扫描的现行语料数 |
| `citations` | 引用总数 |
| `distinct_cited_titles` | 去重后的被引标题数 |
| `citing_laws_with_citations` | 至少含一处引用的来源法数 |

`citations[]` 每条记录：

| 字段 | 类型 | 说明 |
|---|---|---|
| `citing_law_id` | string | 清单中的语料 id |
| `citing_title_zh` | string | 清单中的中文标题 |
| `article` | string \| null | 条号（增设条形如 `17_1`）；无条号或条文外为 `null` |
| `paragraph` | integer \| null | 款号（批复为段号）；条文外为 `null` |
| `line_no` | integer | 源文件 1 起的行号 |
| `cited_title` | string | 书名号内的标题 |
| `context_before` | string | 引用前最多 40 字 |
| `context_after` | string | 引用后最多 40 字 |
| `source_file` | string | 相对仓库根的语料路径 |

`by_citing_law[]` 为 `{law_id, title_zh, citations}`；`by_cited_title[]` 为 `{cited_title, citations}`。

## 五、确定性与格式

- 语料按 `id` 排序后扫描；引用按 `(citing_law_id, article, paragraph, line_no, 行内偏移, cited_title)` 稳定排序。
- 输出 UTF-8（无 BOM）、LF 换行、`ensure_ascii=False`、`indent=2`，末尾恰好一个换行。
- 同一清单与语料重复运行，结果逐字一致。

## 六、测试

```bash
python3 -m unittest discover -s scripts/tests -p 'test_citation_context_export.py'
```

测试覆盖：合成语料命中/未命中、上下文截断、前言引用、历史版本排除、确定性、`--check`、坏清单、缺文件、坏 SHA-256、解析失败，以及真实语料中《中华人民共和国证券法》被收录。
