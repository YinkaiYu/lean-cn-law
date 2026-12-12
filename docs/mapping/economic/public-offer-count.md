## 证券公开发行的累计人数与员工持股排除

[证券法](https://jiangsu.chinatax.gov.cn/art/2019/12/28/art_23636_1529.html)（2019 年修订，2020 年 3 月 1 日起施行）第 9 条，对应全国骨架 `cn_03_013#art9`。[PublicOffer](../../../CnLaw/Semantics/Economic/FinancialRegulation/PublicOffer.lean) 限已核定适用本条和注册制实施范围、阶段的证券发行。以下为规则核验。

- 第 2 款第 2 项。特定对象累计人数取去重后的正整数。确定依法适用员工持股计划排除的人数与待核人数互不重叠，合计超过总人数时退回核对（`inconsistent_iff`）。设总人数为 t、已排除 e 人，另有 u 人待核。若其中最终排除 k 人，计入人数为 t − e − k。对 0 至 u 的所有 k 都超过 200 人时，人数依据成立。都不超过时，该项不成立。两端跨过门槛时待核（`all_above_iff`、`all_at_most_iff`、`review_witnesses`）。累计范围、去重及计划合法性等须另行核实。
- 第 2 款第 1、3 项。向不特定对象发行，或有法律、行政法规规定的其他公开发行依据，均可独立命中。只有对象均特定、人数依据不成立且排除其他依据时，才输出非公开（`unspecified_public`、`other_public`、`nonpublic_iff`）。矛盾数据先核对，待核与矛盾均不输出最终检查结果。
- 第 1、3 款。公开发行须符合法定条件并依法向有权机关报经注册，两项分别提示（`registration_required`、`public_conditions`）。已定为非公开时，广告、公开劝诱、变相公开任一方式均触发禁令（`nonpublic_ban`）。方式本身可能影响对象事实的认定，需在分类前复核。无提示不构成发行许可。
