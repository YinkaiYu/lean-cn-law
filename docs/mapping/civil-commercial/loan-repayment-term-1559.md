## 《民法典》借款返还期限与不定期借款两路（`CnLaw/Semantics/CivilCommercial/Contracts/LoanRepaymentTerm.lean`）

**法源与版本。** [广东省通信管理局刊载的《中华人民共和国民法典》](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)，2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行。2026 年 12 月 12 日对照官方全文与 `corpus/civil_code_contracts.md` 第 209、783 行。第 675 条为单款，不人为拆为两款。第 510 条提供补充协议、合同相关条款或者交易习惯的前置核定顺序。

> 第六百七十五条 借款人应当按照约定的期限返还借款。对借款期限没有约定或者约定不明确，依据本法第五百一十条的规定仍不能确定的，借款人可以随时返还；贷款人可以催告借款人在合理期限内返还。

| 原文规则或建模边界 | 可执行定义 | 全称证明与验收 |
|---|---|---|
| 按约定期限返还；已查明无约定与约定不明确均进入第 510 条 | `TermEvidence`, `resolveTerm` | `art675_agreement_priority`, `art675_absent_and_unclear`, `art675_fixed_term_controls` |
| 补充协议优先；不能达成补充协议，再查合同相关条款或交易习惯 | `resolve510` | `art510_supplement_priority`, `art510_related_or_usage`, `art510_indefinite_iff` |
| 三层查明仍不能确定，才启用不定期借款两路；缺证和冲突不兜底 | `Finding`, `TermResolution` | `art675_indefinite_iff`, `art675_agreement_missing_conflict`, `art510_missing_conflict`, `art675_unresolved_propagates` |
| 借款人可以随时返还；贷款人可以催告，具体催告状态独立核验 | `borrowerRule`, `lenderRule` | `art675_borrower_anytime_iff`, `art675_two_paths`, `art675_lender_call_iff`, `art675_nonempty_universal_paths` |
| 核定的最后履行日仍计入期限；观察日在其后才是期后 | `dayPhase` | `day_phase_iff`, `day_exact_boundary`, `art675_days_19_20_21` |
| 催告未发生、资料不足、冲突、合理性待核定或拟定终点被否定均保留 | `CallEvidence`, `ReasonableEnd`, `assessCall` | `call_missing_conflict_absent`, `call_unassessed_end` |
| 有效催告已发生且核定终点不早于催告；无固定宽限日数 | `assessCall` | `call_assessed_end`, `call_dated_iff`, `call_future_conflict`, `call_reversed_end_conflict`, `art675_no_fixed_grace_days` |
| 独立本金账目按整数分精确相减；缺证不归零、超配本金不截断 | `PrincipalAccount`, `principalRemaining` | `principal_missing_conflict`, `principal_exact_iff`, `principal_conflict_iff`, `principal_zero_and_one_fen` |

**验收。** 第 10 日有效催告、外部核定第 20 日为最后履行日：第 19/20/21 日分别输出 `beforeLastDay`、`onLastDay`、`afterLastDay`，借款人随时返还路径均成立。全称定理对任意已核定的非逆序终点成立，包括同日终点；模型不判断零整日间隔在个案中是否合理。匿名算例另检原约定第 30 日、补充协议第 25 日、相关条款或交易习惯第 24 日优先于催告第 20 日；任一待用层的缺证或冲突、未来催告和逆序终点均有对照。存在一个实际输入，使两路结论对所有观察日及催告记录成立，避免空真。全部 28 条公开定理逐项登记至公理审计。

**适用边界。** 本专题预先给定适用本版本、已成立生效的借款义务。`known none` 表示该层查明不能确定期限，不是档案中没有日期；相关条款与交易习惯之间的解释取舍由外部核定。各来源描述依次适用的兜底资料，不表示后续变更已明确的原约定。日序号零有效；依第 200–204 条核定最后履行日及期间调整，日内截止另核。第 20 日不直接判逾期未还，第 21 日也只判期后；未还事实须另查。定期分支不否定依其他规则提前还款，亦不计算第 674、676、677、680 条利息或第 678 条展期。本金账目仅核对已分配至本金的归还金额，不处理利息抵充顺序、超付返还或债务消灭。10,000.01 元本金减已归还本金 10,000.00 元为 1 分；零余额、缺证、超配冲突各自保留。合理期限为个案裁量，本专题不新增缺陷登记。
