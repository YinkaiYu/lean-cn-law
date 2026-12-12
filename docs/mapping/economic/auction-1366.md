## 拍卖佣金与分方返还（`CnLaw/Semantics/Economic/MarketRegulation/AuctionCommission.lean`）

[《中华人民共和国拍卖法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_b0cc21115c3545a58f3c27cdea7912b3.html)（2015 年 4 月 24 日第二次修正）。拍卖类别、约定的效力和各方依法应收金额须另行核实。模型限一次拍卖，不处理网络司法拍卖、再拍差价及行政罚款。

| 条文及核验范围 | 模型 | 定理 |
| --- | --- | --- |
| 第 9、56、57 条，普通成交双方确认未约定比例才启用双边默认上限。仅一方有约定时另一方待核。第 9 条物品单核买受人 | `basis`、`sold` | `ordinary_default`、`special_buyer_only`、`unknown_category`、`invalid_zero_price` |
| 第 56、57 条，未成交仅核委托人费用。无约定看实际合理支出，未知事项待核 | `unsold` | `unsold_priority` |
| 第 56、57、66 条，分方比较实收与成交价的 5%，外部核定应收后核算返还 | `minimum20`、`checkSide`、`settle` | `positive_iff`、`exact_at_cap`、`separate_accounts`、`minimum_sound`、`reject_excess_due`、`known_due_conservation` |

成交价和实收以分计。下界以 1/20 分表示，等于实收乘 20 减去成交价，最低为零。下界为零仍须按成交价与佣金比例成反比的原则另核，不能由单次成交反推唯一费率。确切返还只接受已核实的合法应收额，适用法定上限时还需通过上限检查。
