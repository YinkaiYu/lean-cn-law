## 免除债务后还需偿还多少

《民法典》（2021 年 1 月 1 日起施行）第 557 条第 1 款第（四）项和第 575 条。限一名债权人与一名债务人之间的一笔既存金钱债务。调用前确认免除意思和金额范围明确、表示已依法到达。调用者给出对合理期限内是否拒绝的认定。第 575 条使用个案合理期限，模型计算最终余额时无需设定天数。第 520 条第 2 款的连带债务、从权利及第 137 条的到达认定属于另行核查的事项。[官方全文](https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html) · [仓内语料](../../../corpus/civil_code_contracts.md)

- 已认定期限内拒绝，余额等于原债务（`timely_refusal`）。已认定未在期限内拒绝，余额扣除免除额（`no_timely_refusal`）。认定尚待完成、免除额为零或超出已知债额时，`settle_none_iff` 证明模型须返回待核。
- `balance_conserved` 证明余额与实际免除额之和等于原债额。正额债务全额获免且未被及时拒绝时，余额为零（`full_release_iff`）。免除额为正、比原债额少一分，且已确认债务人未在合理期限内拒绝时，尚余一分（`one_fen_remains`）。[Lean 证明](../../../CnLaw/Semantics/CivilCommercial/Contracts/DebtWaiver.lean)
