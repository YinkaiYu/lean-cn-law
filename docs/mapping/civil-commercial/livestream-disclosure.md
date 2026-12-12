## 直播间运营者的标明义务与直播平台的赔偿、追偿

[LivestreamDisclosure.lean](../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/LivestreamDisclosure.lean) 核验[网络消费纠纷规定（一）](https://www.court.gov.cn/zixun/xiangqing/348031.html)第12至14条（法释〔2022〕8号，2022年3月15日起施行），衔接[消费者权益保护法](https://www.samr.gov.cn/zt/ndzt/2019n/bjspjsqjxcjwljxyjsckpxc/zcfg/art/2023/art_5004b2b0f4154c76acfca499fe9c737a.html)第44条第1款（2013年修正，2014年3月15日起施行）。限直播销售商品，损害及因果、举证结论和信息提供能力由外部认定。

- 第12条的 `operator_iff`、`weigh_iff` 均要求消费者在直播间点击购买并因此受损。运营者须证明已以足供辨别的方式标明自己并非销售者及实际销售者身份。一项确定举证不能即支持销售者责任请求。两项均已证明则综合交易外观、约定、合作模式、交易过程及消费者认知等认定。待核情形由 `proof_pending` 单列。
- 第13条的 `self_operated` 处理平台直播自营销售者责任。第14条的 `compensation_iff` 另核受损及平台不能提供运营者信息。主体识别项按自然人真实姓名或组织真实名称选取，连同地址和有效联系方式逐项核验。任一项已认定不能提供即无法提供完整信息。尚未查明且无确定缺项时保留复核。
- `hosted_recourse_iff` 要求第14条赔偿条件成立且平台已承担该责任，追偿对象为直播间运营者。赔付记录矛盾时核对依据。模型未处理平台更有利承诺、资质审核及其他连带责任。
