## 合作作品的整体行权与可分割部分

[JointWork.lean](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/JointWork.lean) 对应[《著作权法》](https://www.ncac.gov.cn/xxfb/flfg/flfg_532/202103/t20210309_50530.html)第14条三款（2020年修正，2021年6月1日起施行，全国骨架 `S004.s_14`），并对读[《著作权法实施条例》](https://ipr.mofcom.gov.cn/law/detail.shtml?id=1999)第9条（2013年修订，同年3月1日起施行）。适用现行法律，合作创作事实已查明，且无其他权属变动。

- `coauthor_iff` 要求本人参与创作且另有至少一名合作者。对整体行权，`agreement` 处理协商一致，`cannot_block_iff` 刻画协商不成时的不得阻止规则。正当理由待核与确认无正当理由分开处理。`share_iff` 核对该路径下正数所得（分）应合理分配给全体合作作者，不推算各人份额。
- `text_difference` 对照不可分割作品的僵局条文。条例只列转让，现行法律另列专有许可和出质。该比较不参与行权计算，三种除外均不直接判定行为效力。
- `separate_iff` 独立核验第3款。作品可分割使用、属于本人所创作的部分且不侵犯整体著作权时，本款允许单独行权。是否侵犯整体著作权由外部认定。
