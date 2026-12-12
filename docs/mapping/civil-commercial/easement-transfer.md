## 地役权设立、随同转让与受让人保护

[《民法典》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_60fb3863b7364b759123a42d1df568ca.html)第374、380至383、385条（2021年1月1日起施行）由 [EasementTransfer.lean](../../../CnLaw/Semantics/CivilCommercial/Property/EasementTransfer.lean) 核验。限合同设立并持续至本次变动的地役权。合同效力、基础权利处分、抵押权实现、转让范围和受让人善意由外部认定。

- `established_iff` 以合同生效为设立条件，未生效却有登记记录时提示复核。`forbidden_iff`、`follows_iff` 区分单独处分禁止与随同转让。第380条有无另约尚待核实或已有另约的，转查合同。第381条所列基础权利抵押时，须到抵押权实现才随同转让。
- 部分转让限无相反约定。`enjoys_iff` 依第382条核对需役地转让部分是否涉及地役权。`bound_iff`、`cannot_oppose_iff` 结合第383、374条判断供役地受让人受约束的范围。涉及范围不明，或已知涉及但未登记且善意待查，保留复核。未涉及时仅表明这两条未提供依据。
- 第385条的 `amend_iff`、`cancel_iff` 以前次已登记为前提，变更或转让后及时办理变更登记，消灭后及时注销。`mortgage_filing` 单独核验抵押权实现引起的转让，不设固定天数。
