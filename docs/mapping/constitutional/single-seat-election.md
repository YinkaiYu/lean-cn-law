## 县乡另行选举一席，什么时候两人都达线却分不出高低？

[《中华人民共和国全国人民代表大会和地方各级人民代表大会选举法》](https://www.jsrd.gov.cn/zt/d_xxrdhjxj/flwj/202610/t20261008_1363205.shtml)于 2020 年 10 月 17 日第七次修正，[10 月 18 日起施行](https://wb.flk.npc.gov.cn/flfg/PDF/806564dfba8d4e23bf132d25a01035fe.pdf)。[计票模块](../../../CnLaw/Semantics/Constitutional/Election/SingleSeat.lean)使用命名空间 `CnLaw.Semantics.SingleSeatElection`。`source_locations` 核对全国层 `Constitutional.S002` 的款位。

限应选一人、两名候选人、无人另选其他选民。另行选举的适用条件及候选人名单已由外部确认。第 41 条允许另选他人，出现这种选票须另核，不能计入弃权。第 43 条第 1 款的记录已核实。将每张选票归入只选甲、只选乙、未选任何人或两人都选四类，最后一类在本场景作废。

| 条款 | 计票规则与证明 |
|---|---|
| 第 44 条第 1、2 款 | `assess` 先排除总人数为零、投票人数超过总人数的记录。所投票数包括双选票，超过投票人数时整次选举的票数检查不通过。个人得票不计双选票。见 `bad_record_iff`、`excess_iff`。 |
| 第 45 条第 1、4、5 款 | 直接选举先检验参加投票者是否超过全体选民的一半。初次投票以参加投票的选民人数为过半基数。县级以上地方人大另行选举上一级代表时则用全体代表数。见 `low_participation_iff`、`direct_first_iff`、`indirect_further_iff`。会议出席条件另核。 |
| 第 45 条第 4、5 款 | 县乡另行选举时，仅在投票人数、所投票数和有效票数相等时核验三分之一。少收票或有作废票且通过前序检查时，`review_iff` 留待核定分母。`direct_further_iff` 要求严格领先且达到三分之一。`first_implies_further` 比较同一份记录在两个直接选举门槛下的结果。 |
| 第 45 条第 3–5 款、第 46 条第 1 款 | `tie_iff`、`below_iff` 分开达线平票与无人达线。单席下两人不可能同时过半（`no_two_majorities`）。第 3 款关于过半人数超额的前提不能据此成立。结果效力由法定机关确定并宣布。 |

[全国筛查线索](../../../reports/national_300_semantic_audit/survived_candidates.jsonl) `3c0aba714772` 可在 90 张有效票下回放。甲乙各 30 票、另 30 张未选任何人时，两人都达线。甲乙各 20 票、另 50 张未选任何人时，无人达线。`tie_bounds_neither`、`below_requires_neither` 证明前一类情形未选任何人的票至多占三分之一，后一类必然超过三分之一。`third_boundary` 对任意正整数 k 给出 3k 张票的三种临界分布。

这里只证成两类计票情形。如何继续选举仍须审查地方规则，例如[《江苏省各级人民代表大会选举实施细则》](https://www.jsrd.gov.cn/zt/d_xxrdhjxj/flwj/202610/t20261008_1363166.shtml)（2026 年 5 月 27 日第六次修正）第 54、55 条对另行选举、全体候选人均未过半作了规定。模型不裁断二者的适用顺序，也不认定程序必然陷入死锁。
