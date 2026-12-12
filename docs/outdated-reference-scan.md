# 过时旧法引用扫描（M3.2）

> 本文档属于仓库普通文档系统。最高原则与红线见 [`AGENTS.md`](../AGENTS.md)。
> English: [`docs/en/outdated-reference-scan.md`](en/outdated-reference-scan.md)

## 一、目标

《民法典》附则第一千二百六十条自 2021 年 1 月 1 日起废止九部法律。此后仍生效的现行文本如果仍引用这些已被废止的法律，可能是立法技术上的过时引用。本工具对这一现象做**确定性筛查**：

- 唯一的废止权威来源是 `corpus/civil_code_supplementary.md` 第一千二百六十条；
- 仅扫描 `corpus/manifest.json` 中 `corpora` 列出的现行文本，**不扫描** `historical_editions`；
- 输出机器可读的候选清单 `reports/outdated_references.json`。

**本工具只产出候选，不作法律定性。** 每一条候选都标注 `review_status=needs_legal_review`，必须经法学人工复核后，才可由审查者判断其究竟属于 `legislativeDefect`（立法技术瑕疵）、`interpretiveGap`（待解释填补）还是 `constructiveLeave`（有意留白）。引用已废止法律未必是缺陷：过渡条款、时间效力规定、沿革说明或对旧法的有意援引，都可能正当。工具不得直接断言立法缺陷。

## 二、命令行

```bash
python3 scripts/scan_outdated_references.py          # 生成/刷新 reports/outdated_references.json
python3 scripts/scan_outdated_references.py --check  # 校验报告与当前语料一致，不写盘
```

退出码：`0` 成功；`1` `--check` 发现报告缺失或过期；`2` 语料、清单或第一千二百六十条校验失败（fail-closed）。

脚本复用 `scripts/parsers.py` 解析条文，并对每个现行语料文件核对清单登记的 SHA-256。任一摘要不符、清单格式错误、找不到第一千二百六十条、或该条提取出的被废止法律标题不足九部，都会直接报错退出，绝不静默降级。

## 三、被废止法律

第一千二百六十条按原文顺序列出九部法律（去掉“中华人民共和国”前缀后为简称）：

| 序 | 全称 | 简称 |
| --- | --- | --- |
| 1 | 中华人民共和国婚姻法 | 婚姻法 |
| 2 | 中华人民共和国继承法 | 继承法 |
| 3 | 中华人民共和国民法通则 | 民法通则 |
| 4 | 中华人民共和国收养法 | 收养法 |
| 5 | 中华人民共和国担保法 | 担保法 |
| 6 | 中华人民共和国合同法 | 合同法 |
| 7 | 中华人民共和国物权法 | 物权法 |
| 8 | 中华人民共和国侵权责任法 | 侵权责任法 |
| 9 | 中华人民共和国民法总则 | 民法总则 |

九部标题互不重复，去掉前缀后亦互不重复；否则脚本 fail-closed。

## 四、识别规则

1. **书名号引用**：对现行文本中每一个《…》/〈…〉引用，若其内容恰为上述全称或简称，记为候选，`citation_form=bracketed_title`。
2. **严格上下文的裸法律名**：不带书名号的简称，只有在以下两种语境之一才记为候选，`citation_form=bare_name_with_context`：
   - 引用动词（根据、依照、按照、依据、适用、参照、违反、援引、因）紧邻名称之前，且其后紧跟引用延续词（第、规定、有关、施行、生效、实施、适用）；
   - 名称紧接操作性的延续词（第、规定、施行、生效、实施），且名称之前不是汉字（避免把“劳动合同法”中的“合同法”子串误判）。
   普通叙述（例如“合同法是一部重要法律”）不命中。
3. **排除自身**：第一千二百六十条本身不参与扫描，因此该条列举的九部法律永远不会被当作候选。
4. **不误报同名现行法**：《中华人民共和国劳动合同法》是现行法，其全称与简称都不得命中。

## 五、报告结构与字段

顶层字段：

| 字段 | 说明 |
| --- | --- |
| `schema_version` | 报告结构版本（当前 `0.1.0`） |
| `generator` | 生成脚本路径 |
| `review_status` | 恒为 `needs_legal_review`：候选未经法律定性 |
| `disclaimer` | 免责声明：本报告是确定性筛查/索引，不构成法律定性、效力判断或漏洞认定；发现项仅为待人工复核线索 |
| `repeal_authority` | 废止权威：语料 ID、条号、款号 |
| `repealed_laws` | 九部被废止法律，含 `order`、`title`、`short_title` |
| `scanned_corpus_count` / `scanned_corpora` | 已扫描的现行语料数量与 ID（排序） |
| `excluded_historical_editions` | 被排除的历史版本 ID（排序） |
| `candidates` | 候选列表，稳定排序 |
| `summary` | `candidate_count`、`by_cited_law`、`by_citation_form` |

每个候选：

| 字段 | 说明 |
| --- | --- |
| `review_status` | 恒为 `needs_legal_review`：该条仅为待人工复核线索，未经法律定性、效力判断或漏洞认定 |
| `cited_law` / `cited_law_short` | 被引用的已废止法律全称与简称 |
| `citation_form` | `bracketed_title` 或 `bare_name_with_context` |
| `source_corpus_id` / `source_title_zh` / `source_local_file` | 引用所在的现行语料 |
| `article_label` / `article_base` / `article_suffix` | 条号（含增设条后缀；无条号批复为 `正文（无条号）`） |
| `paragraph` | 款号 |
| `line` | 原文行号（1 起） |
| `offset` | 命中在所在段落文本中的起始偏移 |
| `context` | 命中前后约 30 字的原文片段，首尾越界处以“…”标记 |

排序键依次为：被引法律、来源语料 ID、基本条号、增设后缀、款号、行号、偏移、引用形式，保证同一语料下输出逐字节稳定。

## 六、边界与已知局限

- **只覆盖九部主体法律**：第一千二百六十条废止的是这九部法律；它们的配套司法解释、实施条例等不在废止清单内，即使其中条文随主体法失效也不在此工具判定范围。
- **名称匹配是字面匹配**：不识别简称之外的俗称、简称嵌套、错别字或跨行的书名号拆分。
- **裸名依赖严格上下文**：为避免海量误报，裸名只在上述两种语境命中；更长或更松散的表述可能漏报，需人工补充阅读。
- **不判断效力**：工具不知道某段文本是否处于过渡期、是否属于时间效力规定，也不判断引用是否正当。
- **依赖清单与摘要**：语料更新后必须重新生成，`--check` 会在报告过期时报错。

## 七、人工复核必要性

每条候选都需由熟悉相关法域的法学审查者核对：

1. 引用是否真的指向已被废止的法律，还是指向同名的现行法或司法解释；
2. 该条文是否属于过渡条款、时间效力规定或沿革说明，从而引用旧法正当；
3. 若确属过时引用，应归类为 `legislativeDefect`、`interpretiveGap` 还是 `constructiveLeave`，并说明依据。

在完成上述复核之前，任何人不得把候选直接当作立法缺陷对外发布。
