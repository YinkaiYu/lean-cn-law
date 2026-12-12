import CnLaw.Kernel.Interpretation

/-!
# CnLaw.Semantics.UltraViresCorporateSurety — 公司越权担保的对外效力与赔偿责任上限核验

公司的法定代表人违反公司法关于公司对外担保决议程序的规定，超越权限代表公司与相对人订立担保合同时，
担保合同对公司是否发生效力，公司不承担担保责任时的赔偿上限是多少，由《最高人民法院关于适用〈中华人民共和国
民法典〉有关担保制度的解释》第七条、第八条、第九条、第十七条确定。本模块只做规则核验，不登记缺陷。

## 语料与引文

《最高人民法院关于适用〈中华人民共和国民法典〉有关担保制度的解释》（法释〔2020〕28 号，2021 年 1 月 1 日起施行，
`corpus/civil_code_security_interp.md`）：

- 第七条第（一）项、第（二）项，第 45、47 行：“相对人善意的，担保合同对公司发生效力”“相对人非善意的，
  担保合同对公司不发生效力；相对人请求公司承担赔偿责任的，参照适用本解释第十七条的有关规定。”
- 第八条第（三）项，第 59 行：“担保合同系由单独或者共同持有公司三分之二以上对担保事项有表决权的股东签字同意。”
  第 61 行：“上市公司对外提供担保，不适用前款第二项、第三项的规定。”
- 第九条第二款，第 65 行：“相对人未根据上市公司公开披露的关于担保事项已经董事会或者股东大会决议通过的信息，
  与上市公司订立担保合同，上市公司主张担保合同对其不发生效力，且不承担担保责任或者赔偿责任的，人民法院应予支持。”
  第三款规定，与上市公司已公开披露的控股子公司订立的担保合同适用前两款规定。
- 第十七条第 1 款，第 103 至 107 行：债权人与担保人均有过错的，担保人承担的赔偿责任不应超过债务人不能清偿部分的
  二分之一；担保人有过错而债权人无过错的，担保人对债务人不能清偿的部分承担赔偿责任；债权人有过错而担保人无过错的，
  担保人不承担赔偿责任。第 2 款，第 109 行：主合同无效导致担保合同无效，担保人有过错的，其承担的赔偿责任不应超过
  债务人不能清偿部分的三分之一。

## 建模读法（认领 Issue #1234 已列明，请审查者把关）

1. 第十七条的二分之一和三分之一是赔偿责任的数额上限。金额用“分”计量，上限不是整数分时向下取整。
2. 第八条第（三）项的签字比例有两种读法。一种以对公司担保事项有表决权的股东所持表决权为分母，公司为股东担保时，
   被担保的股东依《公司法》第十五条第三款不参加表决，不计入分母。另一种以公司全部表决权为分母。两种读法的结果
   不同，本模块用 `CnLaw.Kernel.Interpretation` 把两种读法分别建模，由有权解释或者维护者选定。

## 不在本模块范围

相对人是否善意的事实认定，公司内部决议程序的效力，法定代表人越权造成公司损失时对公司的赔偿责任，
金融机构开立保函和担保公司提供担保的具体认定，以及担保合同无效时其余责任的分担。
-/

namespace CnLaw.Semantics.UltraViresCorporateSurety

open CnLaw.Interpretation

/-- 提供担保的公司类别。第九条的规则适用于上市公司和上市公司已公开披露的控股子公司。 -/

inductive CompanyKind where
  /-- 非上市公司。 -/

  | ordinary
  /-- 上市公司。 -/

  | listed
  /-- 上市公司已公开披露的控股子公司，依第九条第三款适用前两款规定。 -/

  | listedSubsidiary
  deriving Repr, DecidableEq

/-- 第九条是否适用于该公司。 -/

def CompanyKind.subjectToArt9 : CompanyKind → Bool
  | .ordinary => false
  | .listed => true
  | .listedSubsidiary => true

/-- 主合同有效时，债权人与担保人的过错组合，对应第十七条第 1 款的三项。 -/

inductive FaultCombination where
  /-- 债权人与担保人均有过错。 -/

  | bothAtFault
  /-- 担保人有过错而债权人无过错。 -/

  | guarantorOnly
  /-- 债权人有过错而担保人无过错。 -/

  | creditorOnly
  deriving Repr, DecidableEq

/-- 越权担保的事实记录。金额单位为分。 -/

structure Case where
  /-- 提供担保的公司类别。 -/

  kind : CompanyKind
  /-- 法定代表人是否超越权限订立担保合同。不越权时本模块的规则不适用。 -/

  ultraVires : Bool
  /-- 相对人是否善意，即订立担保合同时不知道且不应当知道法定代表人超越权限。 -/

  creditorGoodFaith : Bool
  /-- 是否属于第八条第（一）项：金融机构开立保函或者担保公司提供担保。 -/

  art8Item1 : Bool
  /-- 是否属于第八条第（二）项、第（三）项。上市公司不适用这两项。 -/

  art8Item2Or3 : Bool
  /-- 相对人是否根据上市公司公开披露的决议信息订立担保合同。 -/

  basedOnPublicDisclosure : Bool
  /-- 主合同是否有效。 -/

  mainContractValid : Bool
  /-- 主合同有效时的过错组合。 -/

  fault : FaultCombination
  /-- 主合同无效时担保人是否有过错。 -/

  guarantorAtFaultIfMainInvalid : Bool
  /-- 债务人不能清偿部分的金额。 -/

  unpaidByDebtor : Nat
  deriving Repr, DecidableEq

/-- 公司以未经决议为由主张不承担担保责任时，法院不予支持的情形是否成立。第（二）项、第（三）项对上市公司不适用。 -/

def art8ExceptionApplies (c : Case) : Bool :=
  c.art8Item1 || (c.art8Item2Or3 && !c.kind.subjectToArt9)

/-- 担保合同对公司是否发生效力。法定代表人没有越权的，本模块的规则不适用，返回 `none`。
越权的，先看第八条的例外，再按公司类别适用第七条第（一）项、第（二）项或者第九条。 -/

def contractEffectiveForCompany (c : Case) : Option Bool :=
  if c.ultraVires then
    if art8ExceptionApplies c then some true
    else if c.kind.subjectToArt9 then some c.basedOnPublicDisclosure
    else some c.creditorGoodFaith
  else none

/-- 第十七条给出的赔偿上限。主合同有效时，二分之一、全额、零三者随过错组合确定；主合同无效导致担保合同无效时，
担保人有过错的为三分之一，没有过错的为零。 -/

def art17Cap (mainValid : Bool) (fault : FaultCombination) (guarantorAtFaultIfMainInvalid : Bool)
    (unpaid : Nat) : Nat :=
  if mainValid then
    match fault with
    | .bothAtFault => unpaid / 2
    | .guarantorOnly => unpaid
    | .creditorOnly => 0
  else
    if guarantorAtFaultIfMainInvalid then unpaid / 3 else 0

/-- 公司依第十七条承担赔偿责任的数额上限。担保合同对公司发生效力的，公司承担的是担保责任，不适用第十七条，
返回 `none`。担保合同对公司不发生效力时，上市公司及其已公开披露的控股子公司依第九条第二款不承担赔偿责任，
也返回 `none`。 -/

def compensationCap (c : Case) : Option Nat :=
  match contractEffectiveForCompany c with
  | none => none
  | some true => none
  | some false =>
    if c.kind.subjectToArt9 then none
    else some (art17Cap c.mainContractValid c.fault c.guarantorAtFaultIfMainInvalid c.unpaidByDebtor)

/-- 反空洞锚定理：赔偿上限算例，金额单位为分。主合同有效时，双方均有过错的上限为不能清偿部分的一半，担保人单方
有过错的为全额，债权人单方有过错的为零；不能清偿部分只有 1 分时，一半向下取整为零。主合同无效时，担保人有过错的
上限为三分之一，3 分得 1 分，2 分得 0 分；担保人无过错的为零。 -/

theorem art17_caps_concrete :
    art17Cap true .bothAtFault false 100 = 50 ∧
    art17Cap true .bothAtFault false 1 = 0 ∧
    art17Cap true .guarantorOnly false 100 = 100 ∧
    art17Cap true .creditorOnly false 100 = 0 ∧
    art17Cap false .bothAtFault true 3 = 1 ∧
    art17Cap false .bothAtFault true 2 = 0 ∧
    art17Cap false .bothAtFault false 3 = 0 := by
  decide

/-- 算例：债务人不能清偿 1,000,000 元，即 100,000,000 分。双方均有过错时上限为 500,000 元，
担保人单方有过错时为 1,000,000 元，债权人单方有过错时为零。主合同无效且担保人有过错时，
不能清偿 300 分的上限为 100 分，200 分的上限为 66 分。 -/

theorem art17_caps_one_million_yuan :
    art17Cap true .bothAtFault false 100000000 = 50000000 ∧
    art17Cap true .guarantorOnly false 100000000 = 100000000 ∧
    art17Cap true .creditorOnly false 100000000 = 0 ∧
    art17Cap false .bothAtFault true 300 = 100 ∧
    art17Cap false .bothAtFault true 200 = 66 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [art17Cap, ite_true, Bool.false_eq_true, ite_false] <;> omega

/-- 主合同有效、双方均有过错：上限为债务人不能清偿部分的二分之一，不是整数分时向下取整。 -/

theorem art17_valid_both_at_fault_cap (unpaid : Nat) :
    art17Cap true .bothAtFault false unpaid = unpaid / 2 := rfl

/-- 主合同有效、担保人单方有过错：上限等于债务人不能清偿部分。 -/

theorem art17_valid_guarantor_only_cap (unpaid : Nat) :
    art17Cap true .guarantorOnly false unpaid = unpaid := rfl

/-- 主合同有效、债权人单方有过错：上限为零。 -/

theorem art17_valid_creditor_only_cap (unpaid : Nat) :
    art17Cap true .creditorOnly false unpaid = 0 := rfl

/-- 主合同无效、担保人有过错：上限为债务人不能清偿部分的三分之一，不是整数分时向下取整。 -/

theorem art17_invalid_guarantor_at_fault_cap (unpaid : Nat) :
    art17Cap false .bothAtFault true unpaid = unpaid / 3 := rfl

/-- 主合同无效、担保人无过错：上限为零，与过错组合无关。 -/

theorem art17_invalid_guarantor_no_fault_cap (fault : FaultCombination) (unpaid : Nat) :
    art17Cap false fault false unpaid = 0 := rfl

/-- 二分之一向下取整：奇数分 2k+1 的上限为 k 分。 -/

theorem art17_half_rounds_down (k : Nat) : art17Cap true .bothAtFault false (2 * k + 1) = k := by
  rw [art17_valid_both_at_fault_cap]
  omega

/-- 三分之一向下取整：3k+1 分和 3k+2 分的上限都是 k 分。 -/

theorem art17_third_rounds_down (k : Nat) :
    art17Cap false .bothAtFault true (3 * k + 1) = k ∧
    art17Cap false .bothAtFault true (3 * k + 2) = k := by
  constructor <;> rw [art17_invalid_guarantor_at_fault_cap] <;> omega

/-- 赔偿上限不超过债务人不能清偿部分。 -/

theorem art17_cap_le_unpaid (mainValid : Bool) (fault : FaultCombination)
    (guarantorAtFaultIfMainInvalid : Bool) (unpaid : Nat) :
    art17Cap mainValid fault guarantorAtFaultIfMainInvalid unpaid ≤ unpaid := by
  cases mainValid <;> cases fault <;> cases guarantorAtFaultIfMainInvalid <;> simp [art17Cap] <;> omega

/-- 赔偿上限随债务人不能清偿部分单调不减。 -/

theorem art17_cap_monotone (mainValid : Bool) (fault : FaultCombination)
    (guarantorAtFaultIfMainInvalid : Bool) {unpaid paid : Nat} (h : unpaid ≤ paid) :
    art17Cap mainValid fault guarantorAtFaultIfMainInvalid unpaid ≤
      art17Cap mainValid fault guarantorAtFaultIfMainInvalid paid := by
  cases mainValid <;> cases fault <;> cases guarantorAtFaultIfMainInvalid <;> simp [art17Cap] <;> omega

/-- 债务人不能清偿部分为零时，赔偿上限为零。 -/

theorem art17_zero_unpaid_zero_cap (mainValid : Bool) (fault : FaultCombination)
    (guarantorAtFaultIfMainInvalid : Bool) :
    art17Cap mainValid fault guarantorAtFaultIfMainInvalid 0 = 0 := by
  cases mainValid <;> cases fault <;> cases guarantorAtFaultIfMainInvalid <;> simp [art17Cap]

/-- 主合同无效时的赔偿上限，不高于主合同有效且双方均有过错时的上限。 -/

theorem art17_invalid_not_above_valid_both_at_fault (unpaid : Nat) (guarantorAtFault : Bool) :
    art17Cap false .bothAtFault guarantorAtFault unpaid ≤ art17Cap true .bothAtFault false unpaid := by
  cases guarantorAtFault <;> simp [art17Cap] <;> omega

/-- 边界：不能清偿部分只有 1 分时，双方均有过错的上限向下取整为 0，与债权人单方有过错的上限相同。 -/

theorem art17_one_fen_boundary :
    art17Cap true .bothAtFault false 1 = 0 ∧ art17Cap true .creditorOnly false 1 = 0 := by
  decide

theorem art17_valid_caps_pairwise_distinct (unpaid : Nat) (hpos : 2 ≤ unpaid) :
    art17Cap true .bothAtFault false unpaid ≠ art17Cap true .guarantorOnly false unpaid ∧
    art17Cap true .bothAtFault false unpaid ≠ art17Cap true .creditorOnly false unpaid ∧
    art17Cap true .guarantorOnly false unpaid ≠ art17Cap true .creditorOnly false unpaid := by
  refine ⟨?_, ?_, ?_⟩
  all_goals intro h; simp only [art17Cap, ite_true, Bool.false_eq_true, ite_false] at h; omega

/-- 普通公司的法定代表人越权、不属第八条例外：相对人善意的，担保合同对公司发生效力。 -/

theorem art7_ordinary_good_faith_effective (c : Case) (hkind : c.kind = .ordinary)
    (hultra : c.ultraVires = true) (hgood : c.creditorGoodFaith = true)
    (hno : art8ExceptionApplies c = false) :
    contractEffectiveForCompany c = some true := by
  simp [contractEffectiveForCompany, hultra, hno, hkind, CompanyKind.subjectToArt9, hgood]

/-- 普通公司的法定代表人越权、不属第八条例外：相对人非善意的，担保合同对公司不发生效力。 -/

theorem art7_ordinary_bad_faith_ineffective (c : Case) (hkind : c.kind = .ordinary)
    (hultra : c.ultraVires = true) (hbad : c.creditorGoodFaith = false)
    (hno : art8ExceptionApplies c = false) :
    contractEffectiveForCompany c = some false := by
  simp [contractEffectiveForCompany, hultra, hno, hkind, CompanyKind.subjectToArt9, hbad]

/-- 担保合同对公司发生效力时，公司承担的是担保责任，不适用第十七条的赔偿上限。 -/

theorem effective_contract_has_no_compensation_cap (c : Case)
    (h : contractEffectiveForCompany c = some true) : compensationCap c = none := by
  simp [compensationCap, h]

/-- 法定代表人没有越权的，本模块的规则不适用：效力和赔偿上限都返回 `none`，不默认为零。 -/

theorem not_ultra_vires_out_of_scope (c : Case) (h : c.ultraVires = false) :
    contractEffectiveForCompany c = none ∧ compensationCap c = none := by
  simp [contractEffectiveForCompany, compensationCap, h]

/-- 第八条第（一）项、第（二）项、第（三）项任一成立，公司不能以未经决议为由免责，担保合同对公司发生效力。 -/

theorem art8_exception_makes_contract_effective (c : Case) (hultra : c.ultraVires = true)
    (h : art8ExceptionApplies c = true) : contractEffectiveForCompany c = some true := by
  simp [contractEffectiveForCompany, hultra, h]

/-- 第八条第（二）项、第（三）项对上市公司不适用：上市公司不能据此排除决议程序的要求。 -/

theorem art8_item23_unavailable_to_listed_company (c : Case)
    (hkind : c.kind = .listed) (h1 : c.art8Item1 = false) (h23 : c.art8Item2Or3 = true) :
    art8ExceptionApplies c = false := by
  simp [art8ExceptionApplies, h1, h23, hkind, CompanyKind.subjectToArt9]

/-- 上市公司相对人根据公开披露的决议信息订立担保合同的，担保合同对上市公司发生效力。 -/

theorem art9_disclosure_effective (c : Case) (hultra : c.ultraVires = true)
    (hkind : c.kind.subjectToArt9 = true) (hno : art8ExceptionApplies c = false)
    (hdisc : c.basedOnPublicDisclosure = true) :
    contractEffectiveForCompany c = some true := by
  simp [contractEffectiveForCompany, hultra, hno, hkind, hdisc]

/-- 上市公司相对人没有根据公开披露的决议信息订立担保合同的，担保合同对上市公司不发生效力，
上市公司既不承担担保责任，也不承担赔偿责任。 -/

theorem art9_no_disclosure_no_liability (c : Case) (hultra : c.ultraVires = true)
    (hkind : c.kind.subjectToArt9 = true) (hno : art8ExceptionApplies c = false)
    (hnodisc : c.basedOnPublicDisclosure = false) :
    contractEffectiveForCompany c = some false ∧ compensationCap c = none := by
  simp [contractEffectiveForCompany, compensationCap, hultra, hno, hkind, hnodisc]

/-- 普通公司相对人非善意、不属第八条例外：担保合同对公司不发生效力，公司仍依第十七条承担赔偿责任，
上限由不能清偿部分和过错组合确定。 -/

theorem art7_ordinary_bad_faith_cap (unpaid : Nat) (fault : FaultCombination) :
    compensationCap ⟨.ordinary, true, false, false, false, false, true, fault, true, unpaid⟩ =
      some (art17Cap true fault true unpaid) := by
  cases fault <;> simp [compensationCap, contractEffectiveForCompany, art8ExceptionApplies,
    CompanyKind.subjectToArt9]

/-! ### 第八条第（三）项签字比例的两种读法 -/

/-- 签字比例的事实。`excludedVotingRights` 是对公司担保事项没有表决权的股东所持表决权，例如依《公司法》
第十五条第三款不得参加表决的被担保股东。签字同意的股东限于对担保事项有表决权的股东。 -/

structure SignatureFacts where
  /-- 公司全部表决权。 -/

  totalVotingRights : Nat
  /-- 对担保事项没有表决权的股东所持表决权。 -/

  excludedVotingRights : Nat
  /-- 签字同意的股东所持表决权。 -/

  signedVotingRights : Nat
  deriving Repr, DecidableEq

/-- 签字比例事实的防御性前置条件：没有表决权的表决权不超过全部表决权，签字同意的表决权不超过
对担保事项有表决权的股东所持表决权。 -/

def SignatureFacts.wellFormed (s : SignatureFacts) : Prop :=
  s.excludedVotingRights ≤ s.totalVotingRights ∧
    s.signedVotingRights ≤ s.totalVotingRights - s.excludedVotingRights

/-- 读法一：分母是对担保事项有表决权的股东所持表决权，不含没有表决权的股东。与《公司法》第十五条第三款
“出席会议的其他股东所持表决权”的说法一致。三分之二以上用交叉相乘表示，不做整数除法。 -/

def signatureReadingExcluding (s : SignatureFacts) : Bool :=
  3 * s.signedVotingRights ≥ 2 * (s.totalVotingRights - s.excludedVotingRights)

/-- 读法二：分母是公司的全部表决权。 -/

def signatureReadingTotal (s : SignatureFacts) : Bool :=
  3 * s.signedVotingRights ≥ 2 * s.totalVotingRights

/-- 反空洞锚定理：第八条第（三）项的签字比例。公司为持股 50% 的股东甲担保，乙持股 30%，丙持股 20%。
  乙、丙都签字时，读法一的签字比例为 100%，达到三分之二，读法二只有 50%，没有达到，两种读法结论不同。
  只有乙签字时，两种读法都没有达到三分之二。公司没有需要回避的股东时，70% 表决权签字的两种读法都成立，
  60% 签字的两种读法都不成立。 -/
theorem art8_signature_cliff_concrete :
    signatureReadingExcluding ⟨100, 50, 50⟩ = true ∧ signatureReadingTotal ⟨100, 50, 50⟩ = false ∧
    signatureReadingExcluding ⟨100, 50, 30⟩ = false ∧ signatureReadingTotal ⟨100, 50, 30⟩ = false ∧
    signatureReadingExcluding ⟨100, 0, 70⟩ = true ∧ signatureReadingTotal ⟨100, 0, 70⟩ = true ∧
    signatureReadingExcluding ⟨100, 0, 60⟩ = false ∧ signatureReadingTotal ⟨100, 0, 60⟩ = false := by
  decide

/-- 读法一达到三分之二，当且仅当签字表决权的三倍不小于有表决权股东所持表决权的两倍。 -/

theorem art8_reading_excluding_iff (s : SignatureFacts) :
    signatureReadingExcluding s = true ↔
      3 * s.signedVotingRights ≥ 2 * (s.totalVotingRights - s.excludedVotingRights) := by
  simp [signatureReadingExcluding]

/-- 读法二达到三分之二，当且仅当签字表决权的三倍不小于全部表决权的两倍。 -/

theorem art8_reading_total_iff (s : SignatureFacts) :
    signatureReadingTotal s = true ↔ 3 * s.signedVotingRights ≥ 2 * s.totalVotingRights := by
  simp [signatureReadingTotal]

/-- 读法二的分母不小于读法一的分母，所以读法二达到三分之二的，读法一也一定达到。 -/

theorem art8_total_reading_implies_excluding_reading (s : SignatureFacts)
    (h : signatureReadingTotal s = true) : signatureReadingExcluding s = true := by
  have hle : s.totalVotingRights - s.excludedVotingRights ≤ s.totalVotingRights := Nat.sub_le _ _
  have h2 : 2 * (s.totalVotingRights - s.excludedVotingRights) ≤ 2 * s.totalVotingRights :=
    Nat.mul_le_mul (Nat.le_refl 2) hle
  have h3 : 3 * s.signedVotingRights ≥ 2 * s.totalVotingRights := (art8_reading_total_iff s).mp h
  exact (art8_reading_excluding_iff s).mpr (by omega)

/-- 对担保事项有表决权的股东全部签字的，读法一达到三分之二。 -/

theorem art8_excluding_reading_all_entitled_sign (s : SignatureFacts) (entitled : Nat)
    (hs : s.signedVotingRights = entitled) (ht : s.totalVotingRights - s.excludedVotingRights = entitled) :
    signatureReadingExcluding s = true := by
  simp only [signatureReadingExcluding, hs, ht, decide_eq_true_eq, ge_iff_le]
  omega

/-- 没有股东签字、公司又有表决权时，两种读法都达不到三分之二。 -/

theorem art8_no_signature_never_meets_threshold (s : SignatureFacts)
    (hs : s.signedVotingRights = 0) (hent : s.excludedVotingRights < s.totalVotingRights) :
    signatureReadingExcluding s = false ∧ signatureReadingTotal s = false := by
  have h1 : ¬ (3 * s.signedVotingRights ≥ 2 * (s.totalVotingRights - s.excludedVotingRights)) := by
    simp [hs]
    omega
  have h2 : ¬ (3 * s.signedVotingRights ≥ 2 * s.totalVotingRights) := by
    simp [hs]
    omega
  rw [signatureReadingExcluding, signatureReadingTotal]
  exact ⟨decide_eq_false h1, decide_eq_false h2⟩
 
/-- 《公司法》第十五条第三款的决议门槛：由出席会议的其他股东所持表决权的过半数通过。 -/

def art15ResolutionPasses (attendingVotingRights yesVotingRights : Nat) : Bool :=
  2 * yesVotingRights > attendingVotingRights

/-- 反空洞锚定理：两个门槛不同。有表决权的股东所持表决权共 50，全部出席会议，同意的为 30 时，决议以过半数通过，
但没有达到三分之二。 -/

theorem art15_majority_and_two_thirds_differ :
    art15ResolutionPasses 50 30 = true ∧ signatureReadingExcluding ⟨100, 50, 30⟩ = false := by
  decide

/-- 过半数通过不代表达到三分之二：同意的表决权超过出席的一半而不足出席的三分之二时，决议通过，
第八条第（三）项的门槛没有达到。 -/

theorem art15_majority_does_not_imply_two_thirds (attending yes : Nat)
    (h1 : 2 * yes > attending) (h2 : 3 * yes < 2 * attending) :
    art15ResolutionPasses attending yes = true ∧ ¬ (3 * yes ≥ 2 * attending) := by
  exact ⟨by simp [art15ResolutionPasses, h1], by omega⟩

/-- 达到三分之二的一定超过半数：出席的表决权大于零时，同意的表决权达到出席的三分之二，决议同时以过半数通过。 -/

theorem two_thirds_implies_art15_majority (attending yes : Nat) (hpos : 0 < attending)
    (h : 3 * yes ≥ 2 * attending) : art15ResolutionPasses attending yes = true := by
  simp only [art15ResolutionPasses, decide_eq_true_iff]
  omega

/-- 有表决权的股东全部出席会议时，读法一的门槛是出席表决权的三分之二，因此达到该门槛的，第十五条第三款的
过半数同时成立。 -/

theorem art8_excluding_threshold_implies_art15_majority (s : SignatureFacts) (hform : s.wellFormed)
    (h : signatureReadingExcluding s = true)
    (hpos : 0 < s.totalVotingRights - s.excludedVotingRights) :
    art15ResolutionPasses (s.totalVotingRights - s.excludedVotingRights) s.signedVotingRights = true := by
  have h1 := art8_reading_excluding_iff s |>.mp h
  have h2 := hform.2
  exact two_thirds_implies_art15_majority _ _ hpos (by omega)

/-- 读法一的候选解释：体系解释，与《公司法》第十五条第三款回避表决后的表决权口径一致。 -/

def readingExcludingCandidate : Candidate SignatureFacts :=
  { id := "security-interp-article-8-item-3-excluding-denominator"
    provisionId := "法释〔2020〕28号第八条第（三）项"
    methods := [.systematic]
    basis := ⟨.judicialInterpretation,
      "最高人民法院关于适用《中华人民共和国民法典》有关担保制度的解释第八条第（三）项",
      "法释〔2020〕28号", some 20210101, none,
      "分母为对公司担保事项有表决权的股东所持表决权，被担保股东依公司法第十五条第三款不计入"⟩
    status := .admissibleOpen
    applies := fun _ => True
    holds := fun s => signatureReadingExcluding s = true }

/-- 读法二的候选解释：文义解释，分母为公司全部表决权。 -/

def readingTotalCandidate : Candidate SignatureFacts :=
  { id := "security-interp-article-8-item-3-total-denominator"
    provisionId := "法释〔2020〕28号第八条第（三）项"
    methods := [.literal]
    basis := ⟨.judicialInterpretation,
      "最高人民法院关于适用《中华人民共和国民法典》有关担保制度的解释第八条第（三）项",
      "法释〔2020〕28号", some 20210101, none,
      "分母为公司全部表决权"⟩
    status := .admissibleOpen
    applies := fun _ => True
    holds := fun s => signatureReadingTotal s = true }

/-- 第八条第（三）项的候选解释集合。 -/

def signatureCandidates : List (Candidate SignatureFacts) := [readingExcludingCandidate, readingTotalCandidate]

theorem readingExcluding_mem : readingExcludingCandidate ∈ signatureCandidates := by
  simp [signatureCandidates]

theorem readingTotal_mem : readingTotalCandidate ∈ signatureCandidates := by
  simp [signatureCandidates]

theorem readingExcluding_eligible (day : Nat) (s : SignatureFacts) (hday : 20210101 ≤ day) :
    readingExcludingCandidate.eligibleAt day s := by
  refine ⟨rfl, ?_, trivial⟩
  simp only [readingExcludingCandidate, AuthorityBasis.activeOn]
  simpa using hday

theorem readingTotal_eligible (day : Nat) (s : SignatureFacts) (hday : 20210101 ≤ day) :
    readingTotalCandidate.eligibleAt day s := by
  refine ⟨rfl, ?_, trivial⟩
  simp only [readingTotalCandidate, AuthorityBasis.activeOn]
  simpa using hday

/-- 公司没有需要回避的股东、持有 70% 表决权的股东都签字时，两种读法都认定达到三分之二，案件有唯一结论。 -/

theorem art8_full_signature_conclusion (day : Nat) (hday : 20210101 ≤ day) :
    ConclusionAt signatureCandidates day ⟨100, 0, 70⟩
      (signatureReadingExcluding ⟨100, 0, 70⟩ = true) := by
  refine ⟨⟨readingExcludingCandidate, readingExcluding_mem, readingExcluding_eligible day _ hday⟩, ?_⟩
  intro cand hmem helig
  rcases List.mem_cons.mp hmem with hcand | hmem'
  · subst hcand
    exact Iff.rfl
  · rcases List.mem_cons.mp hmem' with hcand | hnil
    · subst hcand
      exact ⟨fun _ => art8_signature_cliff_concrete.2.2.2.2.2.1, fun _ => art8_signature_cliff_concrete.2.2.2.2.1⟩
    · cases hnil

/-- 只有持股 30% 的股东签字时，两种读法都认定没有达到三分之二：全部合资格的解释的读法都不成立，案件有唯一结论。 -/

theorem art8_minority_signature_conclusion (day : Nat) (hday : 20210101 ≤ day) :
    ConclusionAt signatureCandidates day ⟨100, 50, 30⟩ False ∧
      signatureReadingExcluding ⟨100, 50, 30⟩ = false ∧ signatureReadingTotal ⟨100, 50, 30⟩ = false := by
  refine ⟨⟨⟨readingExcludingCandidate, readingExcluding_mem, readingExcluding_eligible day _ hday⟩, ?_⟩,
    art8_signature_cliff_concrete.2.2.1, art8_signature_cliff_concrete.2.2.2.1⟩
  intro cand hmem helig
  rcases List.mem_cons.mp hmem with hcand | hmem'
  · subst hcand
    simp only [readingExcludingCandidate]
    decide
  · rcases List.mem_cons.mp hmem' with hcand | hnil
    · subst hcand
      simp only [readingTotalCandidate]
      decide
    · cases hnil

/-- 两种读法在形式完好的签字事实上存在分歧。全部表决权 100，被担保股东持股 50，其余两名股东合计持股 50 并全部签字时，
读法一的签字比例是 100%，达到三分之二；读法二只有 50%，没有达到。 -/

theorem art8_readings_disagree :
    DisagreeOn SignatureFacts.wellFormed (fun s => signatureReadingTotal s = true)
      (fun s => signatureReadingExcluding s = true) := by
  refine ⟨⟨100, 50, 50⟩, ⟨by decide, by decide⟩, ?_⟩
  right
  decide

/-- 被担保股东以外有表决权的股东全部签字、但其表决权不足公司全部表决权的三分之二时，两种读法都是现行可接受的解释，
不能得出是否达到三分之二的唯一结论。 -/

theorem art8_no_conclusion_where_readings_differ (day : Nat) (hday : 20210101 ≤ day) :
    ¬ ConclusionAt signatureCandidates day ⟨100, 50, 50⟩ True ∧
      ¬ ConclusionAt signatureCandidates day ⟨100, 50, 50⟩ False := by
  constructor
  · refine eligible_branch_refutes_conclusionAt signatureCandidates readingTotalCandidate day _ True
      readingTotal_mem (readingTotal_eligible day _ hday) ?_
    intro h
    exact absurd h (by simp only [readingTotalCandidate]; decide)
  · refine eligible_branch_refutes_conclusionAt signatureCandidates readingExcludingCandidate day _ False
      readingExcluding_mem (readingExcluding_eligible day _ hday) ?_
    intro h
    exact (h.mp (by simp only [readingExcludingCandidate]; exact art8_signature_cliff_concrete.1)).elim

/-- Main.lean 演示输出入口（由 Main 以单条语句调用）。 -/

def demoOutput : IO Unit := do
  IO.println ""
  IO.println "担保制度解释第7、8、9、17条：公司越权担保的效力与赔偿上限"
  IO.println s!"    - 普通公司相对人非善意、主合同有效：不能清偿100000000分，双方有过错上限 {repr (art17Cap true .bothAtFault false 100000000)}，担保人单方有过错上限 {repr (art17Cap true .guarantorOnly false 100000000)}，债权人单方有过错上限 {repr (art17Cap true .creditorOnly false 100000000)}"
  IO.println s!"    - 主合同无效、担保人有过错：300分的上限 {repr (art17Cap false .bothAtFault true 300)}，200分的上限 {repr (art17Cap false .bothAtFault true 200)}；担保人无过错上限 {repr (art17Cap false .bothAtFault false 300)}"
  IO.println s!"    - 第八条第（三）项签字比例（全部100、被担保股东50）：签字50时剔除读法 {repr (signatureReadingExcluding ⟨100, 50, 50⟩)}、全额读法 {repr (signatureReadingTotal ⟨100, 50, 50⟩)}；签字40时 {repr (signatureReadingExcluding ⟨100, 50, 40⟩)}、{repr (signatureReadingTotal ⟨100, 50, 40⟩)}；签字30时 {repr (signatureReadingExcluding ⟨100, 50, 30⟩)}、{repr (signatureReadingTotal ⟨100, 50, 30⟩)}"
  IO.println s!"    - 未根据公开披露信息订立担保合同：上市公司效力 {repr (contractEffectiveForCompany ⟨.listed, true, true, false, false, false, true, .bothAtFault, true, 100000000⟩)}、赔偿上限 {repr (compensationCap ⟨.listed, true, true, false, false, false, true, .bothAtFault, true, 100000000⟩)}；普通公司相对人非善意时赔偿上限 {repr (compensationCap ⟨.ordinary, true, false, false, false, false, true, .bothAtFault, true, 100000000⟩)}"

end CnLaw.Semantics.UltraViresCorporateSurety
