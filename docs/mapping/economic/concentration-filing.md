## 经营者集中达到营业额标准后，何时可以不申报

[《反垄断法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_f0fae9eb3a684fc39e84d89eabfc2caa.html)（2022 年修正，2022 年 8 月 1 日起施行）第 25–27 条和《国务院关于经营者集中申报标准的规定》[2018 年修订本](https://xzfg.moj.gov.cn/front/law/detail?LawID=282)与[2024 年修订本](https://www.samr.gov.cn/fldes/jyzjzsbxbz/art/2024/art_eb4235b9a196486c8df15c7a61d51744.html)（国务院令第 773 号，2024 年 1 月 22 日公布施行）。[ConcentrationFiling](../../../CnLaw/Semantics/Economic/MarketRegulation/ConcentrationFiling.lean) 的 `source_locations` 核验全国层经济法 S041 条款位置。

- 第 25 条和规定第 2、3 条。仅核验已确认构成集中、尚未实施且未收到个案申报要求的交易。按上一会计年度营业额逐家输入境内及境外金额，单位为分。控制或决定性影响、参与者范围、集团归集与去重、特殊行业计算和持有关系的主体对应由外部核定。金额相同的两行可以代表不同经营者。未核定或少于两家，`screen` 返回待核。
- 第 26 条第 1 款和规定第 3 条。全球合计超过 120 亿元或境内合计超过 40 亿元，且至少两家各自境内超过 8 亿元。三处均为严格超过（`current_iff`、`strict_member`）。两家各 20 亿元且无境外营业额，恰好 40 亿元，旧版达标、新版未达。再增加一分境内营业额，新版也达标。旧版只回测 2018 年 9 月 18 日修订至此次修订前的 100、20、4 亿元三道门槛，未推断历史程序。任意长度名单调序不改变结果，新版达标必然旧版达标（`roster_order`、`current_implies_previous`）。
- 第 27 条两项。对同一持有人的有表决权股份或资产逐家检查，参与者须覆盖其余每一家，未参与者须覆盖每一家。每项至少 50%，等于一半也符合。分母为零、持有量超过总量、比例不足或缺行均不采信该候选（`witness_iff`、`half_inclusive`、`defective_row`）。单一候选失败或情况未知时保留复核，不能据此排除其他持有人。符合条件时可以不申报，未达标调入条件并存时另核（`may_omit_iff`、`candidate_review_iff`）。
- 第 26 条第 1、2 款和规定第 3、4 条。已排除第 27 条且达标，须事先申报，未申报不得实施。未达标但有证据证明具有或可能具有排除、限制竞争效果，执法机构可以要求申报（`prior_iff`、`call_in_iff`）。缺此证据仅表示尚未显示本模型所列触发事由（`no_trigger_iff`）。不处理已发出的申报要求、调查、审查通过与实施许可。
