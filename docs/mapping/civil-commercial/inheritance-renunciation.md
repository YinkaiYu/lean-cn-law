## 放弃继承的形式、效力与反悔

[《民法典》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)第1121条第1款、第1124条第1款和[继承编解释（一）](https://www.court.gov.cn/zixun/xiangqing/282091.html)第32至37条均自2021年1月1日起施行。[HeirRenunciation](../../../CnLaw/Semantics/CivilCommercial/Succession/HeirRenunciation.lean) 核验继承人一次明确的放弃表示。继承人身份、行为能力、意思真实、适用版本和其他效力前提均须先确认。沉默与受遗赠人的表示另论。

- 第33、34条。书面表示须向遗产管理人或其他继承人作出。诉讼中向法院口头表示的路径要求制作笔录并由本人签名。形式未证实不能推出本人未作表示（`written_iff`、`oral_iff`、`incomplete_form_iff`）。
- 第32、35、37条。在继承开始后，且遗产处理前、分割前两点均已确认时，形式合格且放弃不致不能履行法定义务，效力才追溯至继承开始。若恰因放弃而不能履行法定义务，则放弃无效。分割后表示放弃的对象是所有权，处分效果另核（`effective_iff`、`duty_invalid_iff`、`ownership_iff`）。事件序号相同、处理与分割阶段不明或相关因果事实未核清时，模型不确认有效放弃。
- 第36条。`reconsider` 只分析有效表示后再反悔的情形。遗产处理前，或正在处理且诉讼进行中，是否承认由法院依具体理由决定。处理后且无诉讼进行时不予承认。处理后诉讼仍在进行时，模型保留两句话的适用问题供复核（`reconsideration_iff`、`refusal_iff`、`overlap_pending`），不自动恢复继承权。
