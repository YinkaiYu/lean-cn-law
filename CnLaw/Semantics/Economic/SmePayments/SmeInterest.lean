import Init

/-!
《保障中小企业款项支付条例》（国务院令第802号）第17条。
限已核定适用的普通采购。一段期间内欠付本金不变，分段和日历由外部核定。
法释〔2024〕11号第二项的裁判情形在计算前排除。
-/

namespace CnLaw.SmeInterest

/-- 年利率，以基点的非负有理数输入，允许不足一个基点。 -/
structure Rate where
  num : Nat
  den : Nat
  positive : 0 < den

def bp (n : Nat) : Rate := ⟨n, 1, by decide⟩

inductive Agreement where
  | absent
  | stipulated (annual : Rate)
  | unknown

inductive Branch where
  | ordinary
  | thirdPartyRuling
  | unknown

inductive Result where
  | excluded
  | pending
  | noAccrual
  | belowFloor
  | meetsFloor
  /-- 分的万分之一，固定分母 10000。不逐日截断，不确定最终舍入。 -/
  | statutory (tenThousandthsOfFen : Nat)
  deriving Repr, DecidableEq

/-- 仅比较订约时一年期 LPR。利率过低时不确定替代标准。 -/
def assess (branch : Branch) (principalFen lateDays : Option Nat)
    (agreement : Agreement) (atSigning : Option Rate) : Result :=
  match branch, principalFen, lateDays with
  | .thirdPartyRuling, _, _ => .excluded
  | .ordinary, some p, some d =>
    if p = 0 ∨ d = 0 then .noAccrual else
    match agreement, atSigning with
    | .absent, _ => .statutory (p * d * 5)
    | .stipulated r, some lpr =>
      if r.num * lpr.den < lpr.num * r.den then .belowFloor else .meetsFloor
    | _, _ => .pending
  | _, _, _ => .pending

/-- 从已核定的订约日读取当日适用的一年期 LPR。未约定利率的计算不依赖报价。 -/
def assessWithFixings (branch : Branch) (p d : Option Nat) (a : Agreement)
    (signedOn : Option Nat) (fixings : Nat → Option Rate) : Result :=
  assess branch p d a (signedOn.bind fixings)

theorem later_fixings_irrelevant (branch p d a) (day : Nat) (f g : Nat → Option Rate)
    (same : f day = g day) :
    assessWithFixings branch p d a (some day) f = assessWithFixings branch p d a (some day) g := by
  simp [assessWithFixings, same]

example : assessWithFixings .ordinary (some 1) (some 1) (.stipulated (bp 299))
    (some 100) (fun day => some (bp (if day ≤ 100 then 300 else 290))) = .belowFloor := by decide

theorem excluded_ruling (p d a l) :
    assess .thirdPartyRuling p d a l = .excluded := by rfl

theorem missing_facts (p d a l) :
    assess .unknown p d a l = .pending ∧
    assess .ordinary none d a l = .pending ∧
    assess .ordinary p none a l = .pending := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

theorem zero_base (p d a l) :
    assess .ordinary (some p) (some d) a l = .noAccrual ↔ p = 0 ∨ d = 0 := by
  cases a <;> cases l <;> simp [assess] <;> first | omega | split <;> simp_all <;> omega

theorem evidence_gap (p d : Nat) (r : Rate) (l : Option Rate) :
    assess .ordinary (some (p+1)) (some (d+1)) .unknown l = .pending ∧
    assess .ordinary (some (p+1)) (some (d+1)) (.stipulated r) none = .pending := by
  simp [assess]

theorem statutory_iff (p d n : Nat) (a : Agreement) (l : Option Rate) :
    assess .ordinary (some p) (some d) a l = .statutory n ↔
      0 < p ∧ 0 < d ∧ a = .absent ∧ p * d * 5 = n := by
  cases a <;> cases l <;> simp [assess, Nat.pos_iff_ne_zero] <;>
    split <;> simp_all <;> first | omega | split <;> simp

theorem contract_floor (p d : Nat) (r l : Rate) :
    (assess .ordinary (some (p+1)) (some (d+1)) (.stipulated r) (some l) = .meetsFloor ↔
      l.num * r.den ≤ r.num * l.den) ∧
    (assess .ordinary (some (p+1)) (some (d+1)) (.stipulated r) (some l) = .belowFloor ↔
      r.num * l.den < l.num * r.den) := by
  simp [assess]

theorem bp_boundary (p d n : Nat) :
    assess .ordinary (some (p+1)) (some (d+1)) (.stipulated (bp n)) (some (bp (n+1))) =
      .belowFloor ∧
    assess .ordinary (some (p+1)) (some (d+1)) (.stipulated (bp n)) (some (bp n)) =
      .meetsFloor := by
  simp [assess, bp]

theorem one_fen (d : Nat) (l : Option Rate) :
    assess .ordinary (some 1) (some (d+1)) .absent l = .statutory ((d+1)*5) := by
  simp [assess]

example : assess .ordinary (some 10000000) (some 10) .absent none =
    .statutory (500 * 100 * 10000) := by decide
example : assess .ordinary (some 1) (some 1) (.stipulated (bp 299)) (some (bp 300)) =
    .belowFloor := by decide
example : assess .ordinary (some 1) (some 1) (.stipulated (bp 300)) (some (bp 300)) =
    .meetsFloor := by decide
example : assess .ordinary (some 1) (some 1) (.stipulated ⟨599, 2, by decide⟩)
    (some (bp 300)) = .belowFloor := by decide

end CnLaw.SmeInterest
