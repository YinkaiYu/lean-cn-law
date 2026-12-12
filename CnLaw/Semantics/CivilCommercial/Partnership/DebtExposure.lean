import CnLawNational.S.CivilCommercial.S012

/-!
# 合伙企业欠债时的身份变动、执行追加与内部追偿

《合伙企业法》（2006 年修订）和最高法关于民事执行中变更、追加当事人的规定
（2020 年修正）第 14 条。限普通合伙、有限合伙企业，不处理特殊的普通合伙、
表见普通合伙人责任、注销、复合身份变动或多名债权人竞合。金额均以分计。
-/

namespace CnLaw.Semantics.PartnerDebt
open CnLawNational.S.CivilCommercial.S012

theorem source_locations :
    [Loc.mk s_2 "2" (some 1), ⟨s_2, "3", some 2⟩, ⟨s_33, "1", some 0⟩,
     ⟨s_38, "1", some 0⟩, ⟨s_39, "1", some 0⟩, ⟨s_40, "1", some 0⟩,
     ⟨s_44, "2", some 1⟩, ⟨s_53, "1", some 0⟩, ⟨s_60, "1", some 0⟩,
     ⟨s_77, "1", some 0⟩, ⟨s_81, "1", some 0⟩, ⟨s_83, "1", some 0⟩,
     ⟨s_84, "1", some 0⟩].all Loc.inForce = true := by
  decide

inductive Role where
  | general
  | limited
  deriving DecidableEq, Repr

/-- 仅核一项身份关系。变动已依法生效。退伙看债务原因，转换看债务发生。 -/
inductive Relation where
  | unchanged (role : Role)
  | preAdmission (newRole : Role)
  | retired (formerRole : Role) (causeBeforeExit : Option Bool)
  | converted (formerRole : Role) (debtDuringFormerRole : Option Bool)
  deriving DecidableEq, Repr

inductive Basis where
  | unlimitedJoint
  | subscription
  | returnedProperty
  | outsideRule
  | review
  deriving DecidableEq, Repr

/-- 责任依据不等于本次应付额。未命中退伙或转换条文时不推导全面免责。 -/
def basis : Relation → Basis
  | .unchanged .general | .preAdmission .general => .unlimitedJoint
  | .unchanged .limited | .preAdmission .limited => .subscription
  | .retired .general (some true) | .converted _ (some true) => .unlimitedJoint
  | .retired .limited (some true) => .returnedProperty
  | .retired _ (some false) | .converted _ (some false) => .outsideRule
  | .retired _ none | .converted _ none => .review

theorem pre_admission (role : Role) :
    basis (.preAdmission role) = basis (.unchanged role) ∧
    (basis (.preAdmission role) = .subscription ↔ role = .limited) := by
  cases role <;> decide

theorem retirement_limit_iff (r : Relation) :
    basis r = .returnedProperty ↔ r = .retired .limited (some true) := by
  cases r <;> simp [basis] <;> grind [cases Role, cases Option]

theorem unlimited_iff (r : Relation) :
    basis r = .unlimitedJoint ↔
      r = .unchanged .general ∨ r = .preAdmission .general ∨
      r = .retired .general (some true) ∨
      ∃ role, r = .converted role (some true) := by
  cases r <;> simp [basis] <;> grind [cases Role, cases Option]

theorem review_iff (r : Relation) :
    basis r = .review ↔ ∃ role, r = .retired role none ∨ r = .converted role none := by
  cases r <;> simp [basis] <;> grind [cases Role, cases Option]

/-- 同为原有限合伙人，对任内发生且基于任内原因的债务，退伙和转为普通合伙人不同。 -/
theorem exit_and_conversion (role : Role) :
    basis (.converted role (some true)) = .unlimitedJoint ∧
    (basis (.retired role (some true)) = basis (.converted role (some true)) ↔
      role = .general) := by
  cases role <;> decide

/-- 第 38、39 条。企业先以全部财产清偿。若有余额，须另已核实企业不能清偿。
    传入同一笔债务和实际清偿额。超额数据不以自然数截减掩盖。 -/
def balance (debt firmPaid : Nat) : Option Nat :=
  if debt = 0 ∨ debt < firmPaid then none else some (debt - firmPaid)

theorem balance_invalid_iff (d f : Nat) :
    balance d f = none ↔ d = 0 ∨ d < f := by
  simp [balance] <;> omega

theorem balance_iff (d f b : Nat) :
    balance d f = some b ↔ 0 < d ∧ f + b = d := by
  unfold balance
  split <;> simp <;> omega

theorem balance_zero_iff (d f : Nat) :
    balance d f = some 0 ↔ 0 < d ∧ f = d := by
  rw [balance_iff, Nat.add_zero]

/-- 执行规定第 14 条。假定合伙企业为被执行人，申请执行人已提出申请。
    普通合伙人适用不能清偿的要件，有限合伙人适用企业财产不足和未按期足额缴资的要件。
    仅限身份未变的在伙者。到期应缴额和对应实缴额不含未届期部分。 -/
inductive Application where
  | general (cannotPay : Bool)
  | limited (assetsInsufficient : Bool) (due paid : Nat)
  deriving DecidableEq, Repr

inductive Addition where
  | general
  | limited (contributionShortfall : Nat)
  | notTriggered
  | inconsistent
  deriving DecidableEq, Repr

def addition : Application → Addition
  | .general true => .general
  | .general false => .notTriggered
  | .limited insufficient due paid =>
    if due < paid then .inconsistent
    else if insufficient ∧ paid < due then .limited (due - paid)
    else .notTriggered

theorem general_addition_iff (a : Application) :
    addition a = .general ↔ a = .general true := by
  cases a <;> simp [addition] <;> grind

theorem limited_addition_iff (insufficient : Bool) (due paid cap : Nat) :
    addition (.limited insufficient due paid) = .limited cap ↔
      insufficient = true ∧ 0 < cap ∧ paid + cap = due := by
  unfold addition
  grind

theorem inconsistent_iff (insufficient : Bool) (due paid : Nat) :
    addition (.limited insufficient due paid) = .inconsistent ↔ due < paid := by
  unfold addition
  split <;> simp <;> grind

theorem contribution_boundary (paid : Nat) :
    addition (.limited true paid paid) = .notTriggered ∧
    addition (.limited true (paid + 1) paid) = .limited 1 ∧
    addition (.limited false (paid + 1) paid) = .notTriggered := by
  simp [addition]

/-- 第 33 条第 1 款的分担依据、有效性和各人比例已核实。loss 为本笔企业先偿后
    尚需分担的全部损失。paid 限该合伙人因无限连带责任实际清偿的数额。 -/
structure Share where
  numerator : Nat
  denominator : Nat
  deriving Repr

def eligible (r : Relation) (loss paid : Nat) (s : Share) : Prop :=
  basis r = .unlimitedJoint ∧ 0 < loss ∧ paid ≤ loss ∧
    0 < s.denominator ∧ s.numerator ≤ s.denominator

instance (r loss paid s) : Decidable (eligible r loss paid s) := by
  unfold eligible
  infer_instance

/-- 第 40 条的追偿触发条件，交叉相乘避免逐分舍入。none 表示非本路径或输入待核。 -/
def recourse (r : Relation) (loss paid : Nat) (s : Share) : Option Bool :=
  if eligible r loss paid s then some (decide (loss * s.numerator < paid * s.denominator))
  else none

theorem recourse_pending_iff (r : Relation) (loss paid : Nat) (s : Share) :
    recourse r loss paid s = none ↔
      basis r ≠ .unlimitedJoint ∨ loss = 0 ∨ loss < paid ∨
      s.denominator = 0 ∨ s.denominator < s.numerator := by
  unfold recourse eligible
  grind

theorem recourse_iff (r : Relation) (loss paid : Nat) (s : Share) :
    recourse r loss paid s = some true ↔
      eligible r loss paid s ∧ loss * s.numerator < paid * s.denominator := by
  unfold recourse
  split <;> simp_all

theorem recourse_cutoff (r : Relation) (loss paid : Nat) (s : Share)
    (h : eligible r loss paid s) :
    recourse r loss paid s = some true ↔ loss * s.numerator / s.denominator < paid := by
  rw [recourse_iff, and_iff_right h, Nat.div_lt_iff_lt_mul h.2.2.2.1]

theorem recourse_zero (r : Relation) (loss : Nat) (s : Share)
    (h : eligible r loss 0 s) : recourse r loss 0 s = some false := by
  simp [recourse, h]

theorem recourse_exact (r : Relation) (loss paid : Nat) (s : Share)
    (h : eligible r loss paid s) (heq : loss * s.numerator = paid * s.denominator) :
    recourse r loss paid s = some false := by
  simp [recourse, h, heq]

theorem recourse_monotone (r : Relation) (loss p q : Nat) (s : Share)
    (h : recourse r loss p s = some true) (hpq : p ≤ q) (hq : q ≤ loss) :
    recourse r loss q s = some true := by
  obtain ⟨⟨hr, hl, _, hd, hn⟩, hx⟩ := (recourse_iff ..).mp h
  exact (recourse_iff ..).mpr ⟨⟨hr, hl, hq, hd, hn⟩,
    Nat.lt_of_lt_of_le hx (Nat.mul_le_mul_right s.denominator hpq)⟩

/-- 企业先行清偿和一名合伙人对其他合伙人的追偿以同一分担基数衔接。 -/
def afterFirm (r : Relation) (debt firmPaid partnerPaid : Nat) (s : Share) : Option Bool :=
  (balance debt firmPaid).bind fun loss => recourse r loss partnerPaid s

theorem after_firm_iff (r : Relation) (d f p : Nat) (s : Share) :
    afterFirm r d f p s = some true ↔
      ∃ loss, 0 < d ∧ f + loss = d ∧ eligible r loss p s ∧
        loss * s.numerator < p * s.denominator := by
  simp only [afterFirm, Option.bind_eq_some_iff, balance_iff, recourse_iff, and_assoc]

theorem after_firm_pending_iff (r : Relation) (d f p : Nat) (s : Share) :
    afterFirm r d f p s = none ↔
      d ≤ f ∨ p > d - f ∨ basis r ≠ .unlimitedJoint ∨
        s.denominator = 0 ∨ s.denominator < s.numerator := by
  unfold afterFirm balance
  split
  · simp only [Option.bind_none, true_iff]
    omega
  · simp only [Option.bind_some, recourse_pending_iff]
    grind

example : afterFirm (.converted .limited (some true)) 13 3 3 ⟨1, 3⟩ = some false := by decide
example : afterFirm (.converted .limited (some true)) 13 3 4 ⟨1, 3⟩ = some true := by decide
example : afterFirm (.retired .limited (some true)) 13 3 4 ⟨1, 3⟩ = none := by decide

end CnLaw.Semantics.PartnerDebt
