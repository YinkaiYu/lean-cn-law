## 《民法典》第627条买卖价款支付地点（`CnLaw/Semantics/CivilCommercial/Contracts/SalePaymentPlace.lean`）

法源为2021年1月1日起施行的《民法典》第627条及其援引的第510条；[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html)与 `corpus/civil_code_contracts.md` 第635、209行于2026年12月12日逐字核对一致。对应 [#1556](https://github.com/lean-cn-law/lean-cn-law/issues/1556)，仅作现行规则核验，不新增缺陷或修法建议。

| 条文及核验目的 | 输入与结果 | 公开定理 |
|---|---|---|
| 第627条第一句：明确有效的现行付款地点约定优先 | `Agreement.specified` → `Result.determined .agreement` | `agreed_place_overrides` |
| 约定事实缺证、冲突或待认定时不能视为没有约定 | `Evidence.unresolved` 保留实际阶段与原因 | `agreement_unresolved_blocks` |
| 第510条补充协议，或不能达成补充协议后依相关条款／交易习惯确定 | `Article510.fixed` 保留 `Article510Basis` | `article510_place_overrides`, `article510_unresolved_blocks` |
| 第627条法定补充仅在前两级已核实仍不能确定时进入 | `statutoryReady`；付款条件未决不能当作普通付款 | `statutory_result_iff`, `condition_unresolved_blocks` |
| 普通付款取出卖人营业地；交货／交单付款取对应交付地 | `PaymentCondition`, `selectedPlace`, `conditionBasis` | `selected_place_determines`, `statutory_bases_distinct` |
| 对应地点未决不得回退营业地或挪用另一交付地 | 保留 `conditionStage` 与 `ReviewReason` | `selected_place_unresolved`, `goods_missing_never_falls_back`, `documents_missing_never_fall_back` |
| 缺证、事实冲突、待人工认定各自保留，均不是确定地点 | `missingEvidence`, `factConflict`, `assessmentRequired` | `unresolved_is_not_determined`, `unresolved_reason_injective` |
| 任意地点的优先路径、两类510条依据、三条后备路线、六阶段乘三原因都有可构造见证 | `Place := Nat`，编号0也是有效地点；未知由证据类型表达 | `agreed_route_nonempty`, `article510_routes_nonempty`, `statutory_routes_nonempty`, `unresolved_routes_nonempty` |
| 甲地／乙地／营业地／交货地／交单地与异常分支的18项可执行验收 | `acceptanceCases`, `demo`；主审计程序实际运行并在不符时失败 | `acceptance_cases_correct` |

**事实与法律判断边界：**输入是经外部核实、适用本版本的有效买卖合同事实，地点编号由调用者归一。明确约定已包含效力、变更及先后关系判断；下级候选地点不同不当然构成冲突。`Article510.exhausted`须包含对补充协议、相关条款和交易习惯的完整核实，不能由未调查或仅未达成补充协议推出。`relatedTermsOrUsage`以不能达成补充协议为前提；模型保留综合认定，不自动解释合同或认定习惯。交单仅指交付提取标的物单证。交货与交单同时作为条件且对应地点尚待判断时，条件输入为 `assessmentRequired`；模型不强行择一。

**范围：**只选择支付地点，不判断交付已完成、付款时间、数额、付款行为、债务消灭、违约责任或诉讼管辖。本条没有金额计算，地点编号不是金额。18条公开定理由 `scripts/verify.py` 的原生声明清单动态发现并逐项进行内核公理审计；依最新专题流程，`CnLaw/AxiomAudit.lean` 在合入后统一生成。本模型与第561条抵充、其他买卖合同模型分工。
