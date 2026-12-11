/-!
# 担保制度解释第十七条：第三人担保合同无效时的赔偿责任上限

本模块仅对《最高人民法院关于适用〈中华人民共和国民法典〉有关担保制度的解释》
（法释〔2020〕28号，2021年1月1日起施行）第十七条已经依法定性的五种情形，
计算担保人对“债务人不能清偿部分”所承担赔偿责任的上限，单位为**分**。

法定分支与本模块的入口一一对应：

- 主合同有效、第三人提供的担保合同无效：
  1. 债权人与担保人均有过错：赔偿责任不超过不能清偿部分的二分之一；
  2. 担保人有过错而债权人无过错：对不能清偿部分承担赔偿责任（全额）；
  3. 债权人有过错而担保人无过错：不承担赔偿责任（零）。
- 主合同无效导致第三人提供的担保合同无效：
  4. 担保人无过错：不承担赔偿责任（零）；
  5. 担保人有过错：赔偿责任不超过不能清偿部分的**三分之一**。

`LiabilityBasis` 只接受上述五种已依法定性的分支，不接受“是否有过错”“主合同是否有效”
等待认定组合。二分之一与三分之一在自然数“分”上分别以 `unable / 2`、`unable / 3`
向下取整表达，不使用浮点数；不足一分的尾差如何处理不在本模型内规定。

“债务人不能清偿部分”（`unable`）由外部执行程序或事实认定提供。本模块不建模过错认定、
因果关系、部分不能清偿、反担保、追偿，也不处理担保合同无效的其他法律后果。

**适用前提**：本模块只计算第十七条五项分支已经依法定性后的责任上限。债务人订立主合同的
行为构成犯罪时，2026 年 9 月 22 日起施行的《最高人民法院关于审理涉及刑事犯罪的民事纠纷
案件若干问题的规定》（法释〔2026〕19号）第二十一条对担保合同的撤销、担保人过错认定与
责任减轻另有规定，第二十四条处理新旧司法解释的冲突适用；此类案件应先依该规定确定担保
合同效力、过错与责任范围，再进入本模块。本模块不覆盖该特别规定，也不得据此直接替代其
适用。

本模块做正面核验，不主张本条存在立法漏洞。
-/

namespace CnLaw.Semantics.SecurityGuarantee

/-- 第十七条已经依法定性的五种赔偿责任分支。 -/
inductive LiabilityBasis where
  /-- 主合同有效、担保合同无效，债权人与担保人均有过错（第十七条第一款第一项）。 -/
  | mainValidBothFault
  /-- 主合同有效、担保合同无效，担保人有过错而债权人无过错（第十七条第一款第二项）。 -/
  | mainValidGuarantorFault
  /-- 主合同有效、担保合同无效，债权人有过错而担保人无过错（第十七条第一款第三项）。 -/
  | mainValidCreditorFault
  /-- 主合同无效导致担保合同无效，担保人无过错。 -/
  | mainInvalidNoFault
  /-- 主合同无效导致担保合同无效，担保人有过错。 -/
  | mainInvalidGuarantorFault
  deriving DecidableEq, Repr

/--
第十七条下担保人的赔偿责任上限（单位：分）。

`unable` 是已由外部执行或事实认定确定的“债务人不能清偿部分”。二分之一与三分之一
在自然数上向下取整；担保人有过错而债权人无过错的分支为全额，其余无过错分支为零。
-/
def capFen : LiabilityBasis → Nat → Nat
  | .mainValidBothFault, unable => unable / 2
  | .mainValidGuarantorFault, unable => unable
  | .mainValidCreditorFault, _ => 0
  | .mainInvalidNoFault, _ => 0
  | .mainInvalidGuarantorFault, unable => unable / 3

/-- 任一分支的赔偿责任上限均不超过债务人不能清偿部分。 -/
theorem cap_le_unable (basis : LiabilityBasis) (unable : Nat) :
    capFen basis unable ≤ unable := by
  cases basis <;> simp only [capFen] <;> omega

/-- 双方均有过错时，赔偿责任不超过不能清偿部分的二分之一。 -/
theorem both_fault_le_half (unable : Nat) :
    2 * capFen .mainValidBothFault unable ≤ unable := by
  simp only [capFen]
  omega

/-- 不能清偿部分为偶数 `2k` 时，二分之一上限正好等于其一半，不产生尾差。 -/
theorem both_fault_exact_even (k : Nat) :
    2 * capFen .mainValidBothFault (2 * k) = 2 * k := by
  simp only [capFen]
  omega

/-- 不能清偿部分为奇数 `2k+1` 时，向下取整得到 `k`，且严格小于不能清偿部分。 -/
theorem both_fault_odd_boundary (k : Nat) :
    capFen .mainValidBothFault (2 * k + 1) = k ∧
    2 * capFen .mainValidBothFault (2 * k + 1) < 2 * k + 1 := by
  constructor <;> simp only [capFen] <;> omega

/-- 担保人有过错而债权人无过错时，对不能清偿部分承担全额赔偿责任。 -/
theorem guarantor_fault_only_full (unable : Nat) :
    capFen .mainValidGuarantorFault unable = unable := rfl

/-- 债权人有过错而担保人无过错时，担保人不承担赔偿责任。 -/
theorem creditor_fault_only_zero (unable : Nat) :
    capFen .mainValidCreditorFault unable = 0 := rfl

/-- 主合同无效导致担保合同无效且担保人无过错时，担保人不承担赔偿责任。 -/
theorem main_invalid_no_fault_zero (unable : Nat) :
    capFen .mainInvalidNoFault unable = 0 := rfl

/-- 主合同无效且担保人有过错时，赔偿责任不超过不能清偿部分的三分之一。 -/
theorem main_invalid_fault_le_third (unable : Nat) :
    3 * capFen .mainInvalidGuarantorFault unable ≤ unable := by
  simp only [capFen]
  omega

/-- 不能清偿部分为 `3k` 时，三分之一上限正好等于其三分之一，不产生尾差。 -/
theorem main_invalid_exact_multiple (k : Nat) :
    3 * capFen .mainInvalidGuarantorFault (3 * k) = 3 * k := by
  simp only [capFen]
  omega

/-- 不能清偿部分为 `3k+1` 或 `3k+2` 时，三分之一向下取整后严格小于不能清偿部分。 -/
theorem main_invalid_remainder (k : Nat) :
    3 * capFen .mainInvalidGuarantorFault (3 * k + 1) < 3 * k + 1 ∧
    3 * capFen .mainInvalidGuarantorFault (3 * k + 2) < 3 * k + 2 := by
  constructor <;> simp only [capFen] <;> omega

/-- 主合同无效分支的三分之一上限不超过主合同有效双方过错分支的二分之一上限。 -/
theorem third_le_half (unable : Nat) :
    unable / 3 ≤ unable / 2 := by
  omega

/-- 任一分支的赔偿责任上限关于“不能清偿部分”单调不减。 -/
theorem cap_monotone (basis : LiabilityBasis) (unable₁ unable₂ : Nat)
    (h : unable₁ ≤ unable₂) :
    capFen basis unable₁ ≤ capFen basis unable₂ := by
  cases basis <;> simp only [capFen] <;> omega

/-- 不能清偿部分 100 元（10000 分）且双方均有过错时，上限为 50 元（5000 分）。 -/
theorem both_fault_example :
    capFen .mainValidBothFault 10_000 = 5_000 := by
  decide

/-- 不能清偿部分 100 元（10000 分）且主合同无效、担保人有过错时，上限向下取整为 33.33 元。 -/
theorem main_invalid_example :
    capFen .mainInvalidGuarantorFault 10_000 = 3_333 ∧
    3 * capFen .mainInvalidGuarantorFault 10_000 < 10_000 := by
  decide

end CnLaw.Semantics.SecurityGuarantee
