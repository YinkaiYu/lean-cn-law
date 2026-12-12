## 《反垄断法》普通罚款上限（`CnLaw/Semantics/Economic/MarketRegulation/AntimonopolyFines.lean`）

复核经济法清单第 12、13、32、47、52 项。依据[2022 年修正文本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_f0fae9eb3a684fc39e84d89eabfc2caa.html)（2022-08-01 起施行）。行为定性及上一年度销售额由外部核实。`amountFen` 只接受正数作比例基数，输入分、输出百分之一分，不取整。`noSales` 是已确认没有销售额，不以数值 0 或资料未知代替。`none` 表示本模型无法确定上限，不是免罚（`unresolved_iff`、`resolved_positive`）。

- 第 56 条第 1 款和[《禁止垄断协议规定》第 44 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2025/art_b480022de6d1440482d50319118efb66.html)：已实施的 10% 上限与尚未实施时可处罚的 300 万元上限交于 3000 万元；与已实施但无销售额的 500 万元上限交于 5000 万元（`art56_no_sales_crossing`）。
- 第 57 条及[《禁止滥用市场支配地位行为规定》第 41 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_fd238d3ec1284cb58a2e640255711ff6.html)未列同款无销售额定额档。清单第 32、52 项合并保留为基数问题，不支持直接推断零罚款。对第 56、57 条的正销售额比例档，`whole_fen_exists_iff` 仅检验精确区间是否容纳整分，不规定执法取整。
- 第 58 条与[《经营者集中审查规定》第 66、67、73 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_4c34a8aa4e62449ab38233bdbba172a7.html)：具有或可能具有排除、限制竞争效果的 10% 上限与无此效果的 500 万元上限交于 5000 万元。[裁量权基准（试行）第 5、6 条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fldzfes/art/2025/art_0e89a4558a4744adaa2dc357b8621905.html)中，第 5 条重申无排除、限制竞争效果时的 500 万元法定上限并列明最终罚款数额的确定步骤，第 6 条规定初步罚款数额。第 62 条仅取单位，1% 与无销售额或难以计算的 500 万元上限交于 5 亿元；资料未知不触发兜底。

`crossing_order` 证明正销售额全区间次序，`crossing_cent_neighbors` 核验三个交点与前后一分。第 59 条对第 56–58 条的裁量、第 63 条特别加重、减免、没收和恢复措施不在比较内。不同事实分支之间的比较不是对同案处罚的预测。

按上述裁量基准第 11、12 条，`cappedConcentration` 只执行普通封顶步骤。假定两档封顶前的金额相同，`same_input_reversal_iff` 证明：有效果或可能有效果档封顶后严格较低，当且仅当正销售额低于 5000 万元且封顶前金额超过销售额的 10%。例如销售额 1000 万元、两档封顶前均为 150 万元时，结果分别为 100 万元和 150 万元；同为 80 万元则结果相同。第 11 条允许结合具体因素确定金额，并不保证两档输入相同。
