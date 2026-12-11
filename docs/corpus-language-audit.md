# 语料编码与排版确定性审计

[English](en/corpus-language-audit.md) · [审计报告](../reports/corpus_language_audit.json) · [工具源码](../scripts/audit_corpus_language.py)

## 一、目标

本工具对 `corpus/manifest.json` 中 `corpora` 列出的**现行语料**逐字节做确定性筛查，产出可复现的机器可读索引，供维护者在修订语料前定位编码与排版问题：

- 字节序标记（BOM）；
- CRLF 换行；
- 制表符；
- 零宽字符（U+200B / U+200C / U+200D / FEFF）；
- 除换行外的控制字符；
- 行尾空白；
- 连续多个空格；
- 同一行混用全角与半角数字。

`historical_editions`（历史版本）不在扫描范围内，以保证分期隔离边界。

**边界声明**：本工具只做确定性的字符级筛查与索引，**不做任何文本改写**，也**不构成任何法律定性**。它不判断条文含义、不区分立法瑕疵与司法解释空间，发现项仅是待人工复核的线索。

**免责声明（disclaimer）**：报告顶层固定包含中英双语 `disclaimer` 字段，内容为：“本报告是确定性筛查/索引，不构成法律定性、效力判断或漏洞认定；发现项仅为待人工复核线索。 This report is a deterministic screening/index; it does not constitute legal characterisation, validity assessment, or defect determination, and findings are leads for human review only.”该字段由工具常量确定性生成，不随语料内容变化。

## 二、失效即停（fail-closed）

对 manifest 与每个语料严格校验，任一不满足即报错并以非零码退出：

- manifest 缺失、非 JSON 或根不是对象；
- `corpora` 缺失或为空；
- 条目缺少必需字段（`id`、`local_file`、`sha256`、`bytes`、`lines`、`title_zh`、`title_en`、`norm_level`），或 `id` 重复；
- 语料文件缺失；
- `sha256` 不匹配；
- 字节数 `bytes` 不匹配；
- UTF-8 解码失败；
- 行数 `lines` 不匹配。

**注意**：UTF-8 解码失败属于上述 fail-closed 中止条件，工具会直接报错并以非零码退出，**不会**把它记为报告中的 finding。报告只登记解码成功后检测到的编码与排版线索。

## 三、命令行

```bash
# 生成/覆盖报告
python3 scripts/audit_corpus_language.py

# 校验已提交报告是否最新（逐字比较，不写盘）
python3 scripts/audit_corpus_language.py --check
```

`--check` 仅在报告与最新结果**逐字节不一致**时以非零码退出；它**不会**因语料中存在发现项而失败。默认模式写入 `reports/corpus_language_audit.json`。

## 四、报告结构（schema）

`reports/corpus_language_audit.json`，`ensure_ascii=False`、两空格缩进、末尾一个换行、UTF-8 无 BOM、LF 换行：

```json
{
  "schema_version": "0.1.0",
  "disclaimer": "本报告是确定性筛查/索引，不构成法律定性、效力判断或漏洞认定；发现项仅为待人工复核线索。 …",
  "scope": "corpus/manifest.json#corpora (current editions only; historical_editions excluded)",
  "corpora_scanned": 52,
  "kinds": ["bom", "crlf", "tab", "zero_width", "control_char",
            "trailing_whitespace", "consecutive_spaces", "mixed_digit_width"],
  "totals": {"findings": 0, "laws_with_findings": 0, "kinds_with_findings": 0},
  "by_kind": {},
  "by_law": {"<law_id>": {"title_zh": "…", "source_file": "corpus/….md", "findings": 0}},
  "findings": [
    {
      "law_id": "…",
      "source_file": "corpus/….md",
      "line_no": 1,
      "column": 0,
      "kind": "tab",
      "context": "…[\\t]…"
    }
  ]
}
```

- `findings`：按 `(law_id, source_file, line_no, kind, column)` 稳定排序；每行每类至多一条，`column` 为该行内首个命中位置（0 起算，以 Unicode 码位计）。
- `kind` 取值见 `kinds`。
- `context`：命中位置前后约 20 个码位的窗口，命中的片段以 `[...]` 标出；控制字符与零宽字符转义为 `\xNN` / `\uNNNN`。
- `by_kind`：仅列出有发现项的种类及计数。
- `by_law`：覆盖全部现行语料，含零发现的条目。
- `totals`：发现项总数、有发现项的语料数、有发现项的种类数。

## 五、测试

标准库 `unittest`，位于 `scripts/tests/test_corpus_language_audit.py`：

```bash
python3 -m unittest discover -s scripts/tests -p 'test_corpus_language_audit.py'
```

覆盖：干净语料无发现项；脏语料各类发现项及行列定位；发现项稳定排序与确定性输出；历史版本排除；`--check` 的逐字比较；坏 manifest（缺字段、非 JSON）；坏 sha256；字节数/行数不符；文件缺失；非法 UTF-8。

## 六、边界与维护

- 只读：不修改任何语料，不改写文本；修正编码或排版须由维护者在上游语料上完成并重新生成报告。
- 只扫描现行语料，历史归档不可被本工具触碰。
- 发现项是筛查线索，不构成法律结论；是否属立法瑕疵、司法解释空间或有意留白，须另行人工审查。
- 报告顶层 `disclaimer` 字段固定声明工具边界，任何消费方都应将其与发现项一并阅读，不得据发现项直接作出法律定性、效力判断或漏洞认定。
