## 公路法第74条的罚款上限

[经济法清单第 4 项](https://github.com/lean-cn-law/lean-cn-law/issues/445#issuecomment-7640619502)仅核验[《中华人民共和国公路法》](https://www.bjhr.gov.cn/zt/xzzfxxgs/ztqzfbm/bjhrcsglw/cgwzfyj/202606/t20260630_4739428.html)第九条、第七十四条所涉场景。采用 2017 年 11 月 4 日第五次修正文本，[修改决定](https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm)自次日施行。前提是违反法律或者国务院有关规定，擅自在公路上设卡、收费，且已确定适用第七十四条。该条罚款部分原文为“可以处违法所得三倍以下的罚款，没有违法所得的，可以处二万元以下的罚款”。交通主管部门责令停止违法行为、没收违法所得和对相关责任人员的处分另计。

[Lean 模型](../../../CnLaw/Semantics/Administrative/Highway/HighwayFine.lean)以已查明的违法所得为输入，零表示没有违法所得，金额未明时不能填零。按“以下”含本数，`ceilingFen` 在零点取 2,000,000 分，正值取所得的三倍。`inversion_iff` 和 `above_zero_ceiling_iff` 分别证明低于零点上限当且仅当所得为 1 至 666,666 分，高于它当且仅当所得至少为 666,667 分。`strict_mono_of_pos` 证明正值段严格递增。运行 `lake env lean CnLaw/Semantics/Administrative/Highway/HighwayFine.lean` 复核上述证明及 `boundary_witnesses`，输入 0、1、100、666666、666667 分依次得到上限 2000000、3、300、1999998、2000001 分。

**仍需法学复核。** [《收费公路管理条例》](https://xxgk.mot.gov.cn/2020/jigou/fgs/202006/t20200623_3307999.html)（国务院令第 417 号，2004 年 11 月 1 日施行）第四十九条针对擅设站卡收取车辆通行费或应停收而不停收另定幅度，有所得时没收并处二至五倍罚款，无所得时罚一万至五万元。[《行政处罚法》](https://sdca.miit.gov.cn/zwgk/fgbz/art/2025/art_db14a5b4181a47ba864b3da3ab409336.html)（2021 年 7 月 15 日起施行的修订本）第二十八条第二款涉及所得计算、特别规定及退赔例外。须结合第十一条第二款对行政法规具体规定的限制、第二十九条对同一行为不得重复罚款及符合条件时按较高规定处罚的要求，审查行为是否重合、何种幅度适用。模型不直接选取较高上限，不推断实际罚款、总负担或立法瑕疵。
