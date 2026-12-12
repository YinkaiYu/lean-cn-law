import CnLawNational.S.Social.S024

/-!
# 具有公开募捐资格的慈善基金会年度开支

《中华人民共和国慈善法》（2023 年修正，2024-09-05 施行）第 61 条，
民发〔2026〕12 号第 4–8、11–16 条。限新规定已适用的年度，金额均为人民币分。
只核验数值与比例例外，保留法条本身的 10% 比较结果。特殊情形报告、公开说明、
其他规范的并行适用和处罚均须另核。
-/

namespace CnLaw.Semantics.FoundationSpending

open CnLawNational.S.Social.S024

theorem source_locations :
    [Loc.mk s_61 "1" (some 0), ⟨s_61, "2", some 1⟩, ⟨s_61, "3", some 2⟩].all
      Loc.inForce = true := by decide

/-- 限收入非负且捐赠收入属于实际收入的账目。restricted 是因时间限定
    在该年不得使用的该年收入，released 是该年解除时间限定的净资产。 -/
structure Year where
  actual : Nat
  restricted : Nat
  released : Nat
  donations : Nat
  deriving Repr

/-- 第 11 条。当年解除限定额只回加一次。历史三年须已确认采用可比口径。 -/
structure History where
  last : Year
  second : Year
  third : Year
  deriving Repr

/-- 第 4–7、12 条。经其他组织资助的同一批款物单列为 entrusted，
    其中已到达最终受益人且有凭证的部分为 delivered。其余合格支出不重复计入。
    total 为外部核定的当年总支出，不从拨付额推算。 -/
structure Expenses where
  otherEligible : Nat
  entrusted : Nat
  delivered : Nat
  management : Nat
  fundraising : Nat
  total : Nat
  deriving Repr

def validYear (y : Year) : Bool :=
  decide (y.restricted ≤ y.actual ∧ y.donations ≤ y.actual)

def coherent (h : History) (e : Expenses) : Bool :=
  validYear h.last && validYear h.second && validYear h.third &&
    decide (e.delivered ≤ e.entrusted ∧
      e.otherEligible + e.delivered + e.management + e.fundraising ≤ e.total)

/-- 第 61 条第 1 款、规定第 8、11 条。输入为已调整的上年收入及再往前两年
    的收入之和。达到任一标准即可，两种门槛分别向上取整到分。 -/
def minimumSpend (last earlier : Nat) : Nat :=
  min ((7 * last + 9) / 10) ((7 * (last + earlier) + 29) / 30)

theorem minimum_iff (last earlier paid : Nat) :
    minimumSpend last earlier ≤ paid ↔
      7 * last ≤ 10 * paid ∨ 7 * (last + earlier) ≤ 30 * paid := by
  unfold minimumSpend
  omega

theorem zero_minimum_iff (last earlier : Nat) :
    minimumSpend last earlier = 0 ↔ last = 0 := by
  unfold minimumSpend
  omega

theorem average_only_iff (last earlier paid : Nat) :
    (minimumSpend last earlier ≤ paid ∧ 10 * paid < 7 * last) ↔
    (7 * (last + earlier) ≤ 30 * paid ∧ 10 * paid < 7 * last) := by
  rw [minimum_iff]
  omega

/-- 三年平均数在整数分的门槛上严格改善，必然要求此前两年合计小于上年的两倍。 -/
theorem average_only_requires_drop (last earlier paid : Nat)
    (ok : minimumSpend last earlier ≤ paid) (short : 10 * paid < 7 * last) :
    earlier < 2 * last := by
  rw [minimum_iff] at ok
  omega

/-- 第 15 条。前三年捐赠收入平均数的 3% 等于三年合计的 1%。 -/
def fundraisingCap (donationSum : Nat) := donationSum / 100

theorem cost_cap_iff (donationSum cost : Nat) :
    cost ≤ fundraisingCap donationSum ↔ 300 * cost ≤ 3 * donationSum := by
  unfold fundraisingCap
  omega

theorem zero_cap_iff (donationSum : Nat) :
    fundraisingCap donationSum = 0 ↔ donationSum < 100 := by
  unfold fundraisingCap
  omega

/-- 第 13 条排除的是规定第 8 条的管理费用比例限制。 -/
inductive ManagementRule where
  | exemptFromArticle8
  | withinLimit
  | overLimit
  deriving DecidableEq, Repr

def article8 (management total : Nat) : ManagementRule :=
  if management < 20000000 then .exemptFromArticle8
  else if 10 * management ≤ total then .withinLimit else .overLimit

theorem exemption_iff (management total : Nat) :
    article8 management total = .exemptFromArticle8 ↔ management < 20000000 := by
  unfold article8
  grind

theorem within_limit_iff (management total : Nat) :
    article8 management total = .withinLimit ↔
      20000000 ≤ management ∧ 10 * management ≤ total := by
  unfold article8
  grind

theorem over_limit_iff (management total : Nat) :
    article8 management total = .overLimit ↔
      20000000 ≤ management ∧ total < 10 * management := by
  unfold article8
  grind

theorem one_fen_transition (total : Nat) :
    article8 19999999 total = .exemptFromArticle8 ∧
    (article8 20000000 total = .overLimit ↔ total < 200000000) := by
  rw [exemption_iff, over_limit_iff]
  omega

structure Report where
  required : Nat
  shortfall : Nat
  exceedsStatutoryTenPercent : Bool
  managementRule : ManagementRule
  maxFundraising : Nat
  fundraisingExcess : Nat
  deriving Repr, DecidableEq

/-- 缺完整三年数据或账目不自洽，停止本项联合核验。 -/
def assess (history : Option History) (e : Expenses) : Option Report :=
  match history with
  | none => none
  | some h =>
    if coherent h e then
      let income := fun y : Year => y.actual - y.restricted + y.released
      let need := minimumSpend (income h.last) (income h.second + income h.third)
      let cap := fundraisingCap (h.last.donations + h.second.donations + h.third.donations)
      some ⟨need, need - (e.otherEligible + e.delivered), decide (10 * e.management > e.total),
        article8 e.management e.total, cap, e.fundraising - cap⟩
    else none

theorem unavailable_iff (history e) :
    assess history e = none ↔ history = none ∨ ∃ h, history = some h ∧
      ((∃ y ∈ [h.last, h.second, h.third], y.actual < y.restricted ∨ y.actual < y.donations) ∨
       e.entrusted < e.delivered ∨ e.total < e.otherEligible + e.delivered +
         e.management + e.fundraising) := by
  cases history <;> simp [assess, coherent, validYear] <;> grind

/-- 正常返回时精确刻画两种可选基数。 -/
theorem no_shortfall_iff (h e r) (hr : assess (some h) e = some r) :
    let prev := h.last.actual - h.last.restricted + h.last.released
    let earlier := (h.second.actual - h.second.restricted + h.second.released) +
      (h.third.actual - h.third.restricted + h.third.released)
    r.shortfall = 0 ↔ 7 * prev ≤ 10 * (e.otherEligible + e.delivered) ∨
      7 * (prev + earlier) ≤ 30 * (e.otherEligible + e.delivered) := by
  simp only [assess] at hr
  split at hr <;> cases hr
  simp [Nat.sub_eq_zero_iff_le, minimum_iff]

/-- 固定收入与其他合格支出时，达到年度最低线还需要的金额精确到分。 -/
theorem shortfall_exact (h e r) (hr : assess (some h) e = some r) (extra : Nat) :
    r.shortfall ≤ extra ↔ r.required ≤ e.otherEligible + e.delivered + extra := by
  simp only [assess] at hr
  split at hr <;> cases hr
  dsimp
  omega

theorem no_excess_iff (h e r) (hr : assess (some h) e = some r) :
    r.fundraisingExcess = 0 ↔
      100 * e.fundraising ≤ h.last.donations + h.second.donations + h.third.donations := by
  simp only [assess] at hr
  split at hr <;> cases hr
  simp [fundraisingCap] <;> omega

theorem management_divergence_iff (h e r) (hr : assess (some h) e = some r) :
    (r.managementRule = .exemptFromArticle8 ∧ r.exceedsStatutoryTenPercent = true) ↔
      e.management < 20000000 ∧ e.total < 10 * e.management := by
  simp only [assess] at hr
  split at hr <;> cases hr
  simp [exemption_iff]

/-- 只有中间组织收款额增加、最终受益人实收额和已审定其余账目不变时，
    不能据此减少慈善支出缺口，也不能改变另外两项比例核验。 -/
theorem more_in_transit (h e r) (hr : assess (some h) e = some r) (extra : Nat) :
    assess (some h) { e with entrusted := e.entrusted + extra } = some r := by
  have hv : coherent h e = true := by
    cases ht : coherent h e with
    | true => rfl
    | false => simp [assess, ht] at hr
  have hv' : coherent h { e with entrusted := e.entrusted + extra } = true := by
    simp [coherent] at hv ⊢
    grind
  simpa [assess, hv, hv'] using hr

-- 以相同口径核定的三年收入分别为 105、99、97 分，最低支出为 71 分。
-- 捐赠收入合计 295 分，募捐成本最多 2 分。
private def historyExample : History :=
  ⟨⟨110, 10, 5, 100⟩, ⟨99, 0, 0, 98⟩, ⟨97, 0, 0, 97⟩⟩

example : assess (some historyExample) ⟨40,50,30,20,3,100⟩ =
    some ⟨71,1,true,.exemptFromArticle8,2,1⟩ := by decide
example : assess (some historyExample) ⟨40,50,31,10,2,100⟩ =
    some ⟨71,0,false,.exemptFromArticle8,2,0⟩ := by decide
example : assess (some historyExample) ⟨40,29,30,20,3,100⟩ = none := by decide
example : assess (some historyExample) ⟨40,50,30,20,3,92⟩ = none := by decide
example : assess (some { historyExample with last := ⟨99,100,6,99⟩ })
    ⟨40,50,30,20,3,100⟩ = none := by decide
example : assess none ⟨40,50,30,20,3,100⟩ = none := by decide
example : assess (some { historyExample with second := ⟨99,0,0,100⟩ })
    ⟨40,50,30,20,3,100⟩ = none := by decide
example : assess (some ⟨⟨0,0,0,0⟩,⟨0,0,0,0⟩,⟨0,0,0,0⟩⟩) ⟨0,0,0,0,1,1⟩ =
    some ⟨0,0,false,.exemptFromArticle8,0,1⟩ := by decide
example : minimumSpend 100 230 = 70 := by decide
example : minimumSpend 0 230 = 0 := by decide
example : article8 20000000 200000000 = .withinLimit := by decide
example : article8 20000000 199999999 = .overLimit := by decide
example : fundraisingCap 0 = 0 := by decide
example : fundraisingCap 300 = 3 := by decide

end CnLaw.Semantics.FoundationSpending
