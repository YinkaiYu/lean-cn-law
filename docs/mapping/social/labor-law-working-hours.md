## 劳动法的工时上限与休息日下限

[《劳动法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d9aa750028b14b99a776cb93726a360d.html)（1994 年 7 月 5 日通过，2018 年 12 月 29 日第二次修正，自 1995 年 1 月 1 日起施行）第 36 条规定每日工作时间不超过八小时、平均每周工作时间不超过四十四小时；第 38 条要求用人单位保证劳动者每周至少休息一日；第 39 条对因生产特点不能实行第 36、38 条的企业开放经劳动行政部门批准的例外；第 41 条规定延长工作时间的每日与每月上限；第 42 条列举不受第 41 条限制的三类情形。

建模必须保留两条各自的限定词：第 36 条的"不超过"是上限而非排班定额，"平均每周"允许跨周平均；第 38 条只设休息日下限，不规定工时。把 `工作日数 × 8` 直接当作实际周工时，等于额外假设每个工作日都排满八小时，该假设不属于法条内容。

| 排班（周） | 每日工时 | 休息日 | 周合计 | 第 36 条 | 第 38 条 |
|---|---|---|---|---|---|
| 八、八、八、八、四、四、休 | 均不超过 8 | 1 日 | 40 | 满足（40 ≤ 44） | 满足 |
| 八、八、八、八、八、八、休 | 均不超过 8 | 1 日 | 48 | 不满足（48 > 44） | 满足 |

第二行说明"六日满八小时"这一特定排班必然超限（`six_full_days_exceed_weekly_cap`，超出恰四小时 `six_full_days_excess_is_four`）；第一行说明单休排班可以同时满足两条（`one_rest_day_schedule_feasible`，含长度、日上限、休息日数与周合计四项）。因此第 36 条与第 38 条之间不存在数值不相容，"每周必须休息二日"不成立：`max_workdays_per_week` 只在显式前提 `days × 8 ≤ 44`（即每个工作日都排满八小时）下成立，是条件命题，不是法条推论。

第 41 条方面，月上限三十六小时恰为十二个"每日三小时"满额日（`overtime_cap_equals_twelve_days`）；按二十二个工作日、每日延长三小时排即六十六小时，突破月上限（`full_month_special_breaks_cap`）；一般情形每日一小时则在不超三十一日的月份内不会触碰月上限（`general_overtime_never_breaks_cap`）。第 42 条的三类情形作为不受第 41 条限制的开关建模（`art42_exempt`、`art42_not_exempt`、`art42_grounds_are_three`），免于限制不等于该延长自动合法。

[`LaborLawFull.lean`](../../../CnLaw/Semantics/Social/LaborContract/LaborLawFull.lean) 另把全法十三章、一百零七条的章归属写成可计算结构，证明条号 1 至 107 与章区间一一对应、无缺口无重叠（`articles_covered`、`chapters_contiguous`、`every_article_has_chapter`），并落库年龄、期限、加班费率、程序时效等可比较常量。第 41 条的单次延长时长合法性判定由 [`OvertimeHoursCap.lean`](../../../CnLaw/Semantics/Social/LaborContract/OvertimeHoursCap.lean) 承担，本模块只做月度排班维度的算术，两者不重叠。是否属"生产经营需要"、是否"经协商"、何为"严重违反纪律"，均属个案裁量，不在此建模。
