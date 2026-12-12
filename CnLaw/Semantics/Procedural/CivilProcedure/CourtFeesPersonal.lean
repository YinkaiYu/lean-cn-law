import CnLaw.Semantics.Procedural.CivilProcedure.CourtFees

/-!
# 诉讼费用交纳办法第十三条第（二）项第 1、2 目及末款

法源：国务院令第 481 号，2007 年 4 月 1 日起施行。
https://ipc.court.gov.cn/zh-cn/news/view-399.html

适用于已核定适用该版本的一般情形。地方基准及其适用性由调用方核定，模型校验
其是否落在法定幅度内。输入为整数分，所有计算结果为十万分之一元（每分 1000 个
单位），以精确表达千分之五与百分之一的加收额。范围限于一般案件受理费计费，
实收舍入、司法救助及额外减免须另行处理。
-/

namespace CnLaw.Semantics.CourtFees

inductive PersonalCaseKind where
  | divorce
  | personalityRights
  deriving Repr, DecidableEq

/-- 分别表示不涉及财产分割或损害赔偿、涉及但金额待核、金额已核定。 -/
inductive PersonalClaimAmount where
  | notInvolved
  | unknown
  | known (amountFen : Nat)
  deriving Repr, DecidableEq

/-- 总费单值、法定闭区间、金额待核或地方基准越界。 -/
inductive PersonalFee where
  | exact (amount : Nat)
  | range (lower upper : Nat)
  | unknownAmount
  | invalidLocalBase
  deriving Repr, DecidableEq

/-- 第十三条第（二）项第 1、2 目每件费用的法定幅度，单位为分。 -/
def personalBaseBoundsFen : PersonalCaseKind → Nat × Nat
  | .divorce => (5_000, 30_000)
  | .personalityRights => (10_000, 50_000)

/-- 离婚案件涉及财产分割时，超过 20 万元的部分按 0.5% 加收。 -/
def divorceSurcharge (amountFen : Nat) : Nat :=
  (amountFen - 20_000_000) * 5

/-- 人格权案件涉及损害赔偿时，超过 5 万元至 10 万元的部分按 1% 加收，
超过 10 万元的部分按 0.5% 加收。 -/
def personalityRightsSurcharge (amountFen : Nat) : Nat :=
  band amountFen 5_000_000 10_000_000 10 + (amountFen - 10_000_000) * 5

/-- 给定财产分割总额或损害赔偿额的精确加收额。 -/
def personalSurcharge (kind : PersonalCaseKind) : Nat → Nat :=
  match kind with
  | .divorce => divorceSurcharge
  | .personalityRights => personalityRightsSurcharge

/-- 第十三条末款允许省级人民政府在法定幅度内制定具体标准。
基准待核时按法定幅度返回闭区间。已提供的基准越界时先行报错。 -/
def personalFee (kind : PersonalCaseKind) (localBaseFen : Option Nat)
    (claim : PersonalClaimAmount) : PersonalFee :=
  let bounds := personalBaseBoundsFen kind
  let addSurcharge (total : Nat → PersonalFee) :=
    match claim with
    | .notInvolved => total 0
    | .unknown => .unknownAmount
    | .known amountFen => total (personalSurcharge kind amountFen)
  match localBaseFen with
  | none =>
    addSurcharge fun surcharge =>
      .range (bounds.1 * 1_000 + surcharge) (bounds.2 * 1_000 + surcharge)
  | some baseFen =>
    if bounds.1 ≤ baseFen ∧ baseFen ≤ bounds.2 then
      addSurcharge fun surcharge => .exact (baseFen * 1_000 + surcharge)
    else .invalidLocalBase

/-- 20 万元及以下的离婚分割金额恰为不加收的范围。 -/
theorem divorceSurcharge_eq_zero_iff (amountFen : Nat) :
    divorceSurcharge amountFen = 0 ↔ amountFen ≤ 20_000_000 := by
  unfold divorceSurcharge
  omega

/-- 任意超过 20 万元的离婚分割金额，只对超额部分按 0.5% 加收。 -/
theorem divorceSurcharge_above (excessFen : Nat) :
    divorceSurcharge (20_000_000 + excessFen) = excessFen * 5 := by
  unfold divorceSurcharge
  omega

/-- 5 万元及以下的损害赔偿额恰为不加收的范围。 -/
theorem personalityRightsSurcharge_eq_zero_iff (amountFen : Nat) :
    personalityRightsSurcharge amountFen = 0 ↔ amountFen ≤ 5_000_000 := by
  unfold personalityRightsSurcharge band
  omega

/-- 赔偿额在 5 万元至 10 万元之间时，超过 5 万元的部分按 1% 加收。 -/
theorem personalityRightsSurcharge_middle (amountFen : Nat)
    (hUpper : amountFen ≤ 10_000_000) :
    personalityRightsSurcharge amountFen = (amountFen - 5_000_000) * 10 := by
  unfold personalityRightsSurcharge band
  rw [Nat.min_eq_left hUpper]
  omega

/-- 赔偿额达到 10 万元时已累计加收 500 元，此后只对超额部分按 0.5% 加收。 -/
theorem personalityRightsSurcharge_above (excessFen : Nat) :
    personalityRightsSurcharge (10_000_000 + excessFen) = 50_000_000 + excessFen * 5 := by
  unfold personalityRightsSurcharge band
  rw [Nat.min_eq_right (Nat.le_add_right 10_000_000 excessFen)]
  omega

/-- 对所有三种金额状态，已提供的地方基准越界当且仅当返回越界。 -/
theorem personalFee_invalidLocalBase_iff (kind : PersonalCaseKind) (baseFen : Nat)
    (claim : PersonalClaimAmount) :
    personalFee kind (some baseFen) claim = .invalidLocalBase ↔
      baseFen < (personalBaseBoundsFen kind).1 ∨ (personalBaseBoundsFen kind).2 < baseFen := by
  by_cases h : (personalBaseBoundsFen kind).1 ≤ baseFen ∧ baseFen ≤ (personalBaseBoundsFen kind).2
  · have hNot : ¬ (baseFen < (personalBaseBoundsFen kind).1 ∨
        (personalBaseBoundsFen kind).2 < baseFen) := by omega
    cases claim <;> simp only [personalFee, ite_eq_left h, hNot, reduceCtorEq]
  · have hOutside : baseFen < (personalBaseBoundsFen kind).1 ∨
        (personalBaseBoundsFen kind).2 < baseFen := by omega
    simp only [personalFee, ite_eq_right h, hOutside]

/-- 金额待核时，缺失地方基准或基准合法都只能返回金额待核。 -/
theorem personalFee_unknownAmount (kind : PersonalCaseKind) (localBaseFen : Option Nat)
    (hBase : ∀ baseFen, localBaseFen = some baseFen →
      (personalBaseBoundsFen kind).1 ≤ baseFen ∧ baseFen ≤ (personalBaseBoundsFen kind).2) :
    personalFee kind localBaseFen .unknown = .unknownAmount := by
  cases localBaseFen with
  | none => rfl
  | some baseFen => simp only [personalFee, ite_eq_left (hBase baseFen rfl)]

/-- 不涉及财产分割或损害赔偿时，费用等同于加收额为零的情形。 -/
theorem personalFee_notInvolved (kind : PersonalCaseKind) (localBaseFen : Option Nat) :
    personalFee kind localBaseFen .notInvolved = personalFee kind localBaseFen (.known 0) := by
  cases kind <;> cases localBaseFen <;> rfl

/-- 地方基准已核且在范围内时，精确总费为基准加该金额的加收额。 -/
theorem personalFee_exact (kind : PersonalCaseKind) (baseFen amountFen : Nat)
    (hLower : (personalBaseBoundsFen kind).1 ≤ baseFen)
    (hUpper : baseFen ≤ (personalBaseBoundsFen kind).2) :
    personalFee kind (some baseFen) (.known amountFen) =
      .exact (baseFen * 1_000 + personalSurcharge kind amountFen) := by
  simp only [personalFee, ite_eq_left (And.intro hLower hUpper)]

/-- 金额已知、地方基准待核时，闭区间的两个端点分别由法定基准下限和上限平移得到。 -/
theorem personalFee_range (kind : PersonalCaseKind) (amountFen : Nat) :
    personalFee kind none (.known amountFen) =
      .range ((personalBaseBoundsFen kind).1 * 1_000 + personalSurcharge kind amountFen)
        ((personalBaseBoundsFen kind).2 * 1_000 + personalSurcharge kind amountFen) := by
  cases kind <;> rfl

/-- 任意合法基准得出的精确总费均落在待核基准的区间内。 -/
theorem personalFee_exact_within_range (kind : PersonalCaseKind) (baseFen amountFen total : Nat)
    (hExact : personalFee kind (some baseFen) (.known amountFen) = .exact total) :
    (personalBaseBoundsFen kind).1 * 1_000 + personalSurcharge kind amountFen ≤ total ∧
      total ≤ (personalBaseBoundsFen kind).2 * 1_000 + personalSurcharge kind amountFen := by
  have hValid : ¬ (baseFen < (personalBaseBoundsFen kind).1 ∨
      (personalBaseBoundsFen kind).2 < baseFen) := by
    intro hInvalid
    rw [(personalFee_invalidLocalBase_iff kind baseFen (.known amountFen)).2 hInvalid] at hExact
    contradiction
  have hLower : (personalBaseBoundsFen kind).1 ≤ baseFen := by omega
  have hUpper : baseFen ≤ (personalBaseBoundsFen kind).2 := by omega
  rw [personalFee_exact kind baseFen amountFen hLower hUpper] at hExact
  cases hExact
  omega

/-- 区间两端都可达到，分别取法定基准下限和上限。 -/
theorem personalFee_range_endpoints (kind : PersonalCaseKind) (amountFen : Nat) :
    let (lower, upper) := personalBaseBoundsFen kind
    personalFee kind (some lower) (.known amountFen) =
        .exact (lower * 1_000 + personalSurcharge kind amountFen) ∧
      personalFee kind (some upper) (.known amountFen) =
        .exact (upper * 1_000 + personalSurcharge kind amountFen) := by
  have hOrder : (personalBaseBoundsFen kind).1 ≤ (personalBaseBoundsFen kind).2 := by
    cases kind <;> decide
  exact ⟨personalFee_exact kind _ _ (Nat.le_refl _) hOrder,
    personalFee_exact kind _ _ hOrder (Nat.le_refl _)⟩

example : divorceSurcharge 20_000_000 = 0 ∧ divorceSurcharge 30_000_000 = 50_000_000 := by
  decide

example : personalityRightsSurcharge 5_000_000 = 0 ∧
    personalityRightsSurcharge 10_000_000 = 50_000_000 ∧
    personalityRightsSurcharge 12_000_000 = 60_000_000 := by
  decide

example : divorceSurcharge 19_999_999 = 0 ∧ divorceSurcharge 20_000_001 = 5 ∧
    personalityRightsSurcharge 4_999_999 = 0 ∧ personalityRightsSurcharge 5_000_001 = 10 ∧
    personalityRightsSurcharge 9_999_999 = 49_999_990 ∧
    personalityRightsSurcharge 10_000_001 = 50_000_005 := by
  decide

example : personalFee .divorce none (.known 30_000_000) = .range 55_000_000 80_000_000 ∧
    personalFee .personalityRights none (.known 12_000_000) = .range 70_000_000 110_000_000 ∧
    personalFee .divorce (some 4_999) .notInvolved = .invalidLocalBase ∧
    personalFee .personalityRights (some 50_001) .unknown = .invalidLocalBase := by
  decide

end CnLaw.Semantics.CourtFees
