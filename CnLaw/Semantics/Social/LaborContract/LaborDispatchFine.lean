import CnLaw.Generated.Social.LaborContractLaw

/-!
# 未经许可擅自经营劳务派遣业务的罚款幅度

《劳动合同法》2012 年修正本（2013 年 7 月 1 日起施行）第 57 条第 2 款、
第 92 条第 1 款。仅比较罚款上限，没收另列。责令停止违法行为不作金额折算。
-/

namespace CnLaw.Semantics.LaborDispatchFine

open CnLaw.Generated.LaborContractLaw

theorem source_paragraphs :
    (Loc.mk sec_57 "2" (some 1)).inForce = true ∧
    (Loc.mk sec_92 "1" (some 0)).inForce = true := by decide

/-- 由外部核定未经许可擅自经营、适用通常罚则且无依法应退赔款项。
仅涉及第 92 条第 2 款的按人处罚时选 outsideModel。 -/
inductive Scope where
  | confirmed
  | unresolved
  | outsideModel
  deriving DecidableEq, Repr

/-- 金额均为分。无所得时可不罚，不虚设最低罚款。 -/
inductive Terms where
  | discretionary (capFen : Nat)
  | fineAndConfiscation (minFen maxFen confiscationFen : Nat)
  deriving DecidableEq, Repr

def Terms.ceiling : Terms → Nat
  | .discretionary cap => cap
  | .fineAndConfiscation _ upper _ => upper

/-- 仅供已核定的违法所得使用。所得的认定和计算在模型外完成。 -/
def schedule (gainFen : Nat) : Terms :=
  if gainFen = 0 then .discretionary 5_000_000
  else .fineAndConfiscation gainFen (5 * gainFen) gainFen

inductive Result where
  | assessed (terms : Terms)
  | requiresReview
  | outsideModel
  deriving DecidableEq, Repr

def assess : Scope → Option Nat → Result
  | .outsideModel, _ => .outsideModel
  | .confirmed, some g => .assessed (schedule g)
  | _, _ => .requiresReview

theorem outside_model (gain : Option Nat) :
    assess .outsideModel gain = .outsideModel := by cases gain <;> rfl

theorem review_iff (s : Scope) (gain : Option Nat) :
    assess s gain = .requiresReview ↔
      s = .unresolved ∨ (s = .confirmed ∧ gain = none) := by
  cases s <;> cases gain <;> simp [assess]

theorem discretionary_iff (s : Scope) (gain : Option Nat) (cap : Nat) :
    assess s gain = .assessed (.discretionary cap) ↔
      s = .confirmed ∧ gain = some 0 ∧ cap = 5_000_000 := by
  cases s <;> cases gain <;> simp [assess, schedule]
  split <;> simp_all [eq_comm]

theorem positive_gain (g : Nat) (h : 0 < g) :
    assess .confirmed (some g) = .assessed (.fineAndConfiscation g (5 * g) g) := by
  simp [assess, schedule, Nat.ne_of_gt h]

/-- 与无所得时的可罚上限相比，精确刻画上限降低的全部区间。 -/
theorem ceiling_lower_iff (g : Nat) :
    (schedule g).ceiling < (schedule 0).ceiling ↔ 0 < g ∧ g < 1_000_000 := by
  by_cases h : g = 0 <;> simp [schedule, h, Terms.ceiling] <;> omega

theorem ceiling_equal_iff (g : Nat) :
    (schedule g).ceiling = (schedule 0).ceiling ↔ g = 0 ∨ g = 1_000_000 := by
  by_cases h : g = 0 <;> simp [schedule, h, Terms.ceiling] <;> omega

theorem ceiling_higher_iff (g : Nat) :
    (schedule 0).ceiling < (schedule g).ceiling ↔ 1_000_000 < g := by
  by_cases h : g = 0 <;> simp [schedule, h, Terms.ceiling] <;> omega

theorem acceptance :
    assess .confirmed none = .requiresReview ∧
    assess .confirmed (some 0) = .assessed (.discretionary 5_000_000) ∧
    assess .confirmed (some 1) = .assessed (.fineAndConfiscation 1 5 1) ∧
    assess .confirmed (some 100) = .assessed (.fineAndConfiscation 100 500 100) ∧
    [999_999, 1_000_000, 1_000_001].map (fun g => (schedule g).ceiling) =
      [4_999_995, 5_000_000, 5_000_005] := by decide

end CnLaw.Semantics.LaborDispatchFine
