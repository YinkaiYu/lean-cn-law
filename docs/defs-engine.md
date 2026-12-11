# 法定定义抽取器（defs-engine）

`scripts/extract_definitions.py` 从 `corpus/` 的成文法语料中**确定性、离线**地抽取显式法定定义，生成 `reports/legal_definitions.json`。本页说明其目标、边界、CLI、报告结构与核验方式。

---

## 一、目标

- 把“本法所称 X，是指/包括/为/系……”这类**显式定义句式**结构化为可审计的记录。
- 为后续的形式化建模、术语一致性审查与修法建议提供稳定的机器可读清单。
- 保证同一份语料与清单在任何机器、任何运行次数下产生**逐字节相同**的报告。

## 二、边界（不做什么）

1. **只识别白名单句式**：`本法` / `本条例` / `本办法` / `本规定` / `本解释` / `本细则` + `所称` + 术语 + `是指` / `包括` / `为` / `系`。
2. **不推断定义**：裸冒号、引号短语、无定义动词的“所称”、倒装句（如“劳务派遣单位是本法所称用人单位”）均不抽取。`前款所称`、`本条所称`、`本编所称`、`民法所称` 也不在白名单内，留待后续里程碑。
3. **续段从严**：定义段落之后，仅当下一段属于法律拟制/援引续段（`以……论`、`视为`，或段首 `前款`、`本条`）时才并入定义正文；普通独立规范段落即使含有“包括”也会停止。
4. **不做同义词归并、不判断定义的实质正确性**，也不据此对任何法律条文作出有效性评价。

> 本工具的输出是**描述性审查线索**，不是法律定性。同法重复术语、跨法同名术语、循环引用等标记只表示“值得人工复核”。

## 三、CLI

```bash
# 生成或更新 reports/legal_definitions.json（内容未变化时不写盘）
python3 scripts/extract_definitions.py

# 校验已提交报告与当前语料/脚本是否一致
python3 scripts/extract_definitions.py --check
```

退出码：

| 退出码 | 含义 |
|---|---|
| `0` | 成功；`--check` 时表示报告是最新的 |
| `1` | `--check` 时报告缺失、非 UTF-8 或已过期 |
| `2` | 清单/语料校验失败（缺文件、摘要不符、格式未知等） |

## 四、数据源与 fail-closed 校验

- 数据源为 `corpus/manifest.json` 及其列出的语料文件，解析复用 `scripts/parsers.py`（单文件 Markdown、按条目录、无条号批复三种格式）。
- 运行前强制校验：
  - `corpora` 为非空数组，每项含非空 `id`、`local_file`、`sha256`；
  - `id` 与 `local_file` 不重复；
  - `local_file` 为仓库内相对路径（拒绝绝对路径与 `..`）；
  - 语料文件存在，且其 SHA-256 与清单登记值一致；
  - `format` 只能是 `single_md`、`per_article_dir`、`unnumbered_reply`。
- 任一校验失败即整体失败，不产出部分报告。

## 五、报告 schema（`reports/legal_definitions.json`）

```text
{
  "schema_version": "0.1.0",
  "generator": "scripts/extract_definitions.py",
  "manifest_sha256": "<清单文件的 SHA-256>",
  "corpora_count": 52,
  "totals": { "definitions": 21, "laws_with_definitions": 7 },
  "definitions": [ ... ],
  "analysis": { ... }
}
```

`definitions` 每项字段：

| 字段 | 含义 |
|---|---|
| `law_id` | 清单中的语料 id |
| `law_title_zh` / `norm_level` | 清单登记的法律名称与规范位阶 |
| `article_no` / `article_suffix` | 条号基本号与“之一”增设后缀 |
| `article` | 展示用条号，如 `第194条`、`第17条之1` |
| `paragraph` | 款号（项依附于所属款） |
| `term` | 被定义术语（已去除首尾“的”与标点） |
| `marker` / `verb` | 命中的白名单标记与定义动词 |
| `definition_zh` | 定义正文（含同段各项及从严并入的续段） |
| `source_file` / `line_no` | 语料相对路径与行号 |

`analysis` 子项：

| 字段 | 含义 |
|---|---|
| `by_marker` / `by_verb` / `by_law` | 按标记、动词、法律的计数 |
| `same_law_repeated_terms` | 同一法律内重复定义的术语及位置 |
| `cross_law_shared_terms` | 跨法同名术语、涉及法律、字数归一后措辞是否相同 |
| `same_law_two_cycles` | 同法内两个术语互相出现在对方定义中的二节点循环 |
| `term_repeated_in_definiens` | 术语字面出现在自身定义中（子串启发式，可能因复合词而误报，仅供复核） |

## 六、确定性与测试

- 记录按清单顺序、条号、款号、行号、同段命中顺序排序后输出；JSON 使用 UTF-8（无 BOM）、LF 换行、固定缩进。
- 测试：

```bash
python3 -m unittest discover -s scripts/tests -p 'test_definition_extraction.py'
```

覆盖正负例、真实语料已知样例（公司法第2条、刑法第91–99条）、续段边界（公司法第194条、刑法第93条）、同段多定义、确定性、`--check`、坏清单/坏摘要与误报防护。

## 七、不构成法律定性

本报告仅是文本抽取结果。术语是否构成法律上的定义、重复或循环是否需要修法，均须由具备资质的人结合官方条文与法学方法独立判断；本工具不替代该判断。
