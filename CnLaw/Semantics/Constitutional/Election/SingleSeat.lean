import CnLawNational.S.Constitutional.S002

/-!
# 单名额选举中两名候选人的计票边界

《中华人民共和国全国人民代表大会和地方各级人民代表大会选举法》
（2020-10-17 第七次修正，2020-10-18 施行）第 41、43–46 条。
核验全国层线索 3c0aba714772 的算术前提。仅处理一席、两名候选人、
无人另选他人、投票和计票记录已核实的场景。另行选举须已依法进入该程序。
结果只描述本轮计票，不代替选举委员会或大会主席团确定效力、宣布结果。
-/

namespace CnLaw.Semantics.SingleSeatElection

open CnLawNational.S.Constitutional.S002

theorem source_locations :
    [Loc.mk s_41 "1" (some 0), ⟨s_43, "1", some 0⟩,
     ⟨s_44, "1", some 0⟩, ⟨s_44, "2", some 1⟩,
     ⟨s_45, "1", some 0⟩, ⟨s_45, "3", some 2⟩, ⟨s_45, "4", some 3⟩,
     ⟨s_45, "5", some 4⟩, ⟨s_46, "1", some 0⟩].all Loc.inForce = true := by
  decide

/-- 四类互斥选票。neither 为未选任何人的有效票，both 为单席双选的废票。 -/
structure Papers where
  a : Nat
  b : Nat
  neither : Nat
  both : Nat
  deriving Repr

/-- 第 44 条第 1 款的总票数检查包括随后按第 2 款作废的单张选票。 -/
def cast (t : Papers) := t.a + t.b + t.neither + t.both

inductive Round where
  | directFirst
  | directFurther
  | indirectFurther
  deriving DecidableEq, Repr

inductive Outcome where
  | badRecord
  | excessPapers
  | lowParticipation
  | reviewDenominator
  | below
  | tiedAtOrAboveThird
  | aLeads
  | bLeads
  deriving DecidableEq, Repr

/-- n 为全体选民数或全体代表数，p 为参加投票的人数。
    县乡另行选举仅在人数、所投票数、有效票数三者一致时计算三分之一。
    全体代表的会议出席条件另核，不以参加投票人数替代出席人数。 -/
def assess (r : Round) (n p : Nat) (t : Papers) : Outcome :=
  if n = 0 ∨ n < p then .badRecord
  else if p < cast t then .excessPapers
  else if r ≠ .indirectFurther ∧ 2 * p ≤ n then .lowParticipation
  else match r with
    | .directFirst =>
      if p < 2 * t.a then .aLeads else if p < 2 * t.b then .bLeads else .below
    | .indirectFurther =>
      if n < 2 * t.a then .aLeads else if n < 2 * t.b then .bLeads else .below
    | .directFurther =>
      if cast t ≠ p ∨ t.both ≠ 0 then .reviewDenominator
      else if 3 * t.a < p ∧ 3 * t.b < p then .below
      else if t.b < t.a then .aLeads
      else if t.a < t.b then .bLeads
      else .tiedAtOrAboveThird

theorem bad_record_iff (r n p t) :
    assess r n p t = .badRecord ↔ n = 0 ∨ n < p := by
  cases r <;> simp [assess] <;> grind

theorem excess_iff (r n p t) :
    assess r n p t = .excessPapers ↔ 0 < n ∧ p ≤ n ∧ p < cast t := by
  cases r <;> simp [assess] <;> grind

theorem low_participation_iff (r n p t) :
    assess r n p t = .lowParticipation ↔
      0 < n ∧ p ≤ n ∧ cast t ≤ p ∧ r ≠ .indirectFurther ∧ 2 * p ≤ n := by
  cases r <;> simp [assess] <;> grind

/-- 票数较投票人数少或有废票时，只暂停县乡另行选举的三分之一计算。 -/
theorem review_iff (r n p t) :
    assess r n p t = .reviewDenominator ↔
      r = .directFurther ∧ p ≤ n ∧ n < 2 * p ∧ cast t ≤ p ∧
        (cast t < p ∨ 0 < t.both) := by
  cases r <;> simp [assess] <;> grind

theorem direct_first_iff (n p t) :
    (assess .directFirst n p t = .aLeads ↔
      p ≤ n ∧ cast t ≤ p ∧ n < 2 * p ∧ p < 2 * t.a) ∧
    (assess .directFirst n p t = .bLeads ↔
      p ≤ n ∧ cast t ≤ p ∧ n < 2 * p ∧ p < 2 * t.b) := by
  simp [assess, cast]
  grind

theorem indirect_further_iff (n p t) :
    (assess .indirectFurther n p t = .aLeads ↔ p ≤ n ∧ cast t ≤ p ∧ n < 2 * t.a) ∧
    (assess .indirectFurther n p t = .bLeads ↔ p ≤ n ∧ cast t ≤ p ∧ n < 2 * t.b) := by
  simp [assess, cast]
  grind

/-- 一席下无法出现超过一名候选人都过半数，不能据此直接套用第 45 条第 3 款。 -/
theorem no_two_majorities (p : Nat) (t : Papers) (h : cast t ≤ p) :
    ¬ (p < 2 * t.a ∧ p < 2 * t.b) := by
  unfold cast at h
  omega

def aligned (n p : Nat) (t : Papers) : Prop :=
  p ≤ n ∧ n < 2 * p ∧ cast t = p ∧ t.both = 0

theorem direct_further_iff (n p t) :
    (assess .directFurther n p t = .aLeads ↔ aligned n p t ∧ t.b < t.a ∧ p ≤ 3 * t.a) ∧
    (assess .directFurther n p t = .bLeads ↔ aligned n p t ∧ t.a < t.b ∧ p ≤ 3 * t.b) := by
  simp [assess, aligned]
  grind

/-- 固定人数和同一份计票记录作纯数值对照，不推断实际两轮之间的投票变化。 -/
theorem first_implies_further (n p t) (h : aligned n p t) :
    (assess .directFirst n p t = .aLeads → assess .directFurther n p t = .aLeads) ∧
    (assess .directFirst n p t = .bLeads → assess .directFurther n p t = .bLeads) := by
  rw [(direct_first_iff ..).1, (direct_further_iff ..).1,
      (direct_first_iff ..).2, (direct_further_iff ..).2]
  unfold aligned cast at *
  omega

theorem tie_iff (n p t) :
    assess .directFurther n p t = .tiedAtOrAboveThird ↔
      aligned n p t ∧ t.a = t.b ∧ p ≤ 3 * t.a := by
  simp [assess, aligned]
  grind

theorem below_iff (n p t) :
    assess .directFurther n p t = .below ↔
      aligned n p t ∧ 3 * t.a < p ∧ 3 * t.b < p := by
  simp [assess, aligned]
  grind

/-- 无人达线时，未选任何人的有效票必然严格超过三分之一。 -/
theorem below_requires_neither (n p t) (h : assess .directFurther n p t = .below) :
    p < 3 * t.neither := by
  rw [below_iff] at h
  unfold aligned cast at h
  omega

/-- 等票达线时，未选任何人的有效票至多占三分之一。 -/
theorem tie_bounds_neither (n p t)
    (h : assess .directFurther n p t = .tiedAtOrAboveThird) :
    3 * t.neither ≤ p := by
  rw [tie_iff] at h
  unfold aligned cast at h
  omega

/-- 任意正整数 k 均可在三等分处形成平票。分别把甲、乙的一张支持票改为弃权，
    即无人达线。只撤乙一票，甲虽恰好三分之一，已有严格领先。 -/
theorem third_boundary (k : Nat) (hk : 0 < k) :
    assess .directFurther (3*k) (3*k) ⟨k, k, k, 0⟩ = .tiedAtOrAboveThird ∧
    assess .directFurther (3*k) (3*k) ⟨k-1, k-1, k+2, 0⟩ = .below ∧
    assess .directFurther (3*k) (3*k) ⟨k, k-1, k+1, 0⟩ = .aLeads := by
  rw [tie_iff, below_iff, (direct_further_iff ..).1]
  simp [aligned, cast]
  omega

-- 同为 90 张选票，再现线索的两种结果及三分之一临界值。
example : assess .directFurther 100 90 ⟨30,30,30,0⟩ = .tiedAtOrAboveThird := by decide
example : assess .directFurther 100 90 ⟨20,20,50,0⟩ = .below := by decide
example : assess .directFurther 100 90 ⟨30,29,31,0⟩ = .aLeads := by decide
example : assess .directFurther 100 90 ⟨29,28,33,0⟩ = .below := by decide
-- 直接选举的投票人数、间接另行选举的全体代表数。
example : assess .directFirst 100 60 ⟨31,15,12,2⟩ = .aLeads := by decide
example : assess .indirectFurther 100 60 ⟨31,15,12,2⟩ = .below := by decide
example : assess .directFirst 100 50 ⟨50,0,0,0⟩ = .lowParticipation := by decide
example : assess .directFirst 100 60 ⟨30,0,0,0⟩ = .below := by decide
-- 作废票不计入个人得票，但不能通过先丢废票来掩盖总票数超出投票人数。
example : assess .directFurther 100 60 ⟨31,15,14,1⟩ = .excessPapers := by decide
example : assess .directFurther 100 60 ⟨31,15,13,1⟩ = .reviewDenominator := by decide
example : assess .directFurther 100 60 ⟨31,15,13,0⟩ = .reviewDenominator := by decide
example : assess .indirectFurther 0 0 ⟨0,0,0,0⟩ = .badRecord := by decide

end CnLaw.Semantics.SingleSeatElection
