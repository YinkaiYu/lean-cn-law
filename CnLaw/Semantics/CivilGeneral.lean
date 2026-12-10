import Init.Omega

/-!
# 《民法典》总则编：诉讼时效与期间边界

本模块只核验《民法典》第一编第九章、第十章（第188—204条）中可精确表达的
序关系、窗口与上限，不认定权利是否发生、当事人是否知道或应当知道、障碍是否
实际存在以及时效抗辩在个案中能否成立。

时间轴以“整月”为绝对单位（`Month := Nat`）。具体公历对应日、闰年、法定节假日
顺延等日历事实，由外部事实层依第200—204条确定；本模块不替代日历计算，也不
处理按小时或按日计算的期间。法院依第188条第2款对特殊情况的延长、第189—191条
的起算特别规则、第198条的仲裁时效以及第199条以外的其他存续期间，均由外部法律
适用判断，不在本模块的编码范围内。

第196条只对四类法定不适用诉讼时效的请求权作标签式核验；某一请求权是否属于
该四类，仍须由外部法律判断确认。第197条以不可执行的约定与预先放弃模型表达
“约定无效”，不评价约定本身的合同效力或已履行后果。第192条、第193条只核验
抗辩权是否可行使，不判断义务人同意履行或自愿履行的证据及返还后果。

这些证明核验现行规则的实现，不主张存在立法缺陷，也不提出修法方案。
-/

namespace CnLaw.Semantics.CivilGeneral

/-- 绝对时间轴，单位为整月；公历日期与闰年由外部事实层换算。 -/
abbrev Month := Nat

/-- 第188条第1款：一般诉讼时效期间自起算点起三十六个月。 -/
def nominalEnd (start : Nat) : Nat := start + 36

/-- 第188条第2款：自权利受到损害之日起最长二百四十个月。 -/
def absoluteEnd (damage : Nat) : Nat := damage + 240

/-- 第194条：诉讼时效期间最后六个月的起点。 -/
def lastSixStart (deadline : Nat) : Nat := deadline - 6

/-- 第194条：时点 `t` 是否落在届满时点 `deadline` 之前的最后六个月窗口内。 -/
abbrev inSuspensionWindow (t deadline : Nat) : Prop := deadline - 6 ≤ t ∧ t < deadline

/-- 第194条：障碍发生于最后六个月内时，自障碍消除之日起再满六个月届满；
否则不产生中止效果。 -/
def suspendedEnd (obstacleStart obstacleEnd deadline : Nat) : Nat :=
  if inSuspensionWindow obstacleStart deadline then obstacleEnd + 6 else deadline

/-- 受保护的最后时点：中止后的届满时点与最长期间届满时点取较早者。 -/
def protectedEnd (suspended absolute : Nat) : Nat := min suspended absolute

/-- 第195条：中断后自中断或有关程序终结时起重新起算三十六个月。 -/
def interruptionEnd (t : Nat) : Nat := t + 36

/-- 第196条对四类不适用诉讼时效请求权的标签；其余民事请求权归入 `ordinaryClaim`。 -/
inductive ClaimKind where
  | stopInfringement
  | returnProperty
  | supportPayment
  | otherStatutoryExempt
  | ordinaryClaim
  deriving DecidableEq, Repr

/-- 第196条：四类请求权不适用诉讼时效，其余请求权适用。 -/
def subjectToLimitation : ClaimKind → Bool
  | .ordinaryClaim => true
  | _ => false

/-- 第197条第1款：当事人约定时效期间、计算方法及中止、中断事由的，不发生效力。 -/
def limitationAgreementEnforceable
    (_agreedPeriod _agreedMethod _agreedSuspension : Bool) : Bool := false

/-- 第197条第2款：当事人预先放弃诉讼时效利益的，不发生效力。 -/
def preWaiverEffective (_waived : Bool) : Bool := false

/-- 第199条：除斥期间自知道或应当知道权利产生之日起算。 -/
def exclusiveEnd (start duration : Nat) : Nat := start + duration

/-- 第199条：中止规定不适用于除斥期间（identity 建模，不改变届满时点）。 -/
def exclusiveWithSuspension (start duration _obstacle : Nat) : Nat :=
  exclusiveEnd start duration

/-- 第199条：中断规定不适用于除斥期间（identity 建模，不改变届满时点）。 -/
def exclusiveWithInterruption (start duration _interruption : Nat) : Nat :=
  exclusiveEnd start duration

/-- 第199条：延长规定不适用于除斥期间（identity 建模，不改变届满时点）。 -/
def exclusiveWithExtension (start duration _extension : Nat) : Nat :=
  exclusiveEnd start duration

/-- 第192条：时效届满后，仅在没有同意履行且没有自愿履行时，义务人仍可提出抗辩。 -/
def mayInvokeExpiryDefense
    (expired agreedToPerform voluntarilyPerformed : Bool) : Bool :=
  expired && !agreedToPerform && !voluntarilyPerformed

/-- 第193条：人民法院不得主动适用诉讼时效的规定。 -/
def courtMayRaiseSuaSponte : Bool := false

theorem nominal_end_eq (start : Nat) : nominalEnd start = start + 36 := rfl

theorem last_six_start_nominal (start : Nat) :
    lastSixStart (nominalEnd start) = start + 30 := by
  unfold lastSixStart nominalEnd
  rw [Nat.add_sub_assoc (by decide : 6 ≤ 36)]

theorem window_lower_boundary (deadline : Nat) (h : 6 ≤ deadline) :
    inSuspensionWindow (lastSixStart deadline) deadline := by
  refine ⟨Nat.le_refl _, ?_⟩
  exact Nat.sub_lt (Nat.lt_of_lt_of_le (by decide : 0 < 6) h) (by decide : 0 < 6)

theorem window_before (t deadline : Nat) (h : t < lastSixStart deadline) :
    ¬ inSuspensionWindow t deadline := by
  unfold lastSixStart at h
  rintro ⟨hlo, _hhi⟩
  exact Nat.not_le_of_gt h hlo

theorem window_upper_excluded (deadline : Nat) :
    ¬ inSuspensionWindow deadline deadline := by
  rintro ⟨_hlo, hlt⟩
  exact Nat.lt_irrefl deadline hlt

theorem suspension_end_ge (obstacleStart obstacleEnd deadline : Nat)
    (hwin : inSuspensionWindow obstacleStart deadline)
    (horder : obstacleStart ≤ obstacleEnd) :
    deadline ≤ suspendedEnd obstacleStart obstacleEnd deadline := by
  unfold suspendedEnd
  rw [ite_eq_left hwin]
  have hlo : deadline - 6 ≤ obstacleStart := hwin.1
  have hdeadline : deadline ≤ obstacleStart + 6 := (Nat.sub_le_iff_le_add).mp hlo
  exact Nat.le_trans hdeadline (Nat.add_le_add_right horder 6)

theorem suspension_extends (obstacleStart obstacleEnd deadline : Nat)
    (hwin : inSuspensionWindow obstacleStart deadline)
    (hext : lastSixStart deadline < obstacleEnd) :
    deadline < suspendedEnd obstacleStart obstacleEnd deadline := by
  unfold suspendedEnd
  rw [ite_eq_left hwin]
  unfold lastSixStart at hext
  by_cases hd : 6 ≤ deadline
  · exact (Nat.sub_lt_iff_lt_add hd).mp hext
  · have hdlt : deadline < 6 := Nat.lt_of_not_le hd
    omega

theorem suspension_no_effect_outside_window (obstacleStart obstacleEnd deadline : Nat)
    (h : ¬ inSuspensionWindow obstacleStart deadline) :
    suspendedEnd obstacleStart obstacleEnd deadline = deadline := by
  unfold suspendedEnd
  rw [ite_eq_right h]

theorem absolute_end_eq (damage : Nat) : absoluteEnd damage = damage + 240 := rfl

theorem protected_end_le_absolute (suspended absolute : Nat) :
    protectedEnd suspended absolute ≤ absolute := by
  unfold protectedEnd
  exact Nat.min_le_right suspended absolute

theorem interruption_restart_not_earlier (t : Nat) : t ≤ interruptionEnd t := by
  unfold interruptionEnd
  omega

theorem interruption_restart_strict (t : Nat) : t < interruptionEnd t := by
  unfold interruptionEnd
  omega

theorem non_limitation_claims (kind : ClaimKind) :
    (kind = .stopInfringement ∨ kind = .returnProperty ∨
      kind = .supportPayment ∨ kind = .otherStatutoryExempt) →
      subjectToLimitation kind = false := by
  intro h
  cases kind <;> simp [subjectToLimitation] at h ⊢

theorem other_claims_subject (kind : ClaimKind) (h : kind = .ordinaryClaim) :
    subjectToLimitation kind = true := by
  rw [h]
  rfl

theorem party_agreement_void (agreedPeriod agreedMethod agreedSuspension : Bool) :
    limitationAgreementEnforceable agreedPeriod agreedMethod agreedSuspension = false := rfl

theorem pre_waiver_void (waived : Bool) : preWaiverEffective waived = false := rfl

theorem exclusive_period_no_suspension (start duration obstacle : Month) :
    exclusiveWithSuspension start duration obstacle = exclusiveEnd start duration := rfl

theorem exclusive_period_no_interruption (start duration interruption : Month) :
    exclusiveWithInterruption start duration interruption = exclusiveEnd start duration := rfl

theorem exclusive_period_no_extension (start duration extension : Month) :
    exclusiveWithExtension start duration extension = exclusiveEnd start duration := rfl

theorem expired_defense_only_without_performance
    (expired agreedToPerform voluntarilyPerformed : Bool) :
    mayInvokeExpiryDefense expired agreedToPerform voluntarilyPerformed = true ↔
      expired = true ∧ agreedToPerform = false ∧ voluntarilyPerformed = false := by
  cases expired <;> cases agreedToPerform <;> cases voluntarilyPerformed <;>
    simp [mayInvokeExpiryDefense]

theorem court_cannot_raise_sua_sponte : courtMayRaiseSuaSponte = false := rfl

end CnLaw.Semantics.CivilGeneral
