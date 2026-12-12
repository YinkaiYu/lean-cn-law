import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part003

/-! 《民法典》第814—816条：客运合同成立、乘车补票、
实名客票遗失及旅客自身原因退改。排除承运人迟延运输。 -/
namespace CnLaw.Semantics.PassengerTicket

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_814.live "" = true ∧ sec_815.live "" = true ∧
    sec_816.live "" = true := by
  decide

inductive Formation where
  | formedAtIssue | notEstablishedByIssue | exceptionRule
  deriving DecidableEq, Repr

/-- 另有约定或交易习惯时转由相应规则判断成立，
不直接认定成立或不成立。 -/
def formation (issued agreement custom : Bool) : Formation :=
  if agreement || custom then .exceptionRule
  else if issued then .formedAtIssue
  else .notEstablishedByIssue

theorem formation_default (issued agreement custom : Bool) :
    formation issued agreement custom = .formedAtIssue ↔
      issued = true ∧ agreement = false ∧ custom = false := by
  cases issued <;> cases agreement <;> cases custom <;> decide

theorem formation_exception (issued agreement custom : Bool) :
    formation issued agreement custom = .exceptionRule ↔
      agreement = true ∨ custom = true := by
  cases issued <;> cases agreement <;> cases custom <;> decide

theorem formation_no_issue :
    formation false false false = .notEstablishedByIssue := rfl

inductive RideCheck where
  | compliant | deviation | outsideValidTicket
  deriving DecidableEq, Repr

/-- 第815条第1款第1句：有效客票记载的三项乘坐要求。 -/
def rideCheck (valid timeMatched tripMatched seatMatched : Bool) : RideCheck :=
  if valid then
    if timeMatched && tripMatched && seatMatched then .compliant
    else .deviation
  else .outsideValidTicket

theorem ride_compliant (v t b s : Bool) :
    rideCheck v t b s = .compliant ↔
      v = true ∧ t = true ∧ b = true ∧ s = true := by
  cases v <;> cases t <;> cases b <;> cases s <;> decide

theorem ride_deviation (v t b s : Bool) :
    rideCheck v t b s = .deviation ↔
      v = true ∧ (t = false ∨ b = false ∨ s = false) := by
  cases v <;> cases t <;> cases b <;> cases s <;> decide

theorem ride_outside (t b s : Bool) :
    rideCheck false t b s = .outsideValidTicket := rfl

/-- 已核定的四类乘坐事实，可以并存。
withoutTicket 指依法认定的无票乘坐，不由客票遗失推导。 -/
structure FareGrounds where
  withoutTicket : Bool
  overDistance : Bool
  higherClass : Bool
  ineligibleDiscount : Bool
  deriving DecidableEq, Repr

/-- 第815条第1款第2句：应当补交票款。 -/
def mustSupplement (g : FareGrounds) : Bool :=
  g.withoutTicket || g.overDistance ||
    g.higherClass || g.ineligibleDiscount

/-- permittedByRules 指拟加收票款已经核定符合相关规定。
加收是许可而非义务，不计算具体金额。 -/
def maySurcharge (g : FareGrounds) (permittedByRules : Bool) : Bool :=
  mustSupplement g && permittedByRules

theorem supplement_iff (g : FareGrounds) :
    mustSupplement g = true ↔
      g.withoutTicket = true ∨ g.overDistance = true ∨
      g.higherClass = true ∨ g.ineligibleDiscount = true := by
  cases g with
  | mk a b c d =>
    cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem surcharge_iff (g : FareGrounds) (rules : Bool) :
    maySurcharge g rules = true ↔
      mustSupplement g = true ∧ rules = true := by
  cases hg : mustSupplement g <;> cases rules <;>
    simp [maySurcharge, hg]

theorem supplement_without_surcharge (g : FareGrounds)
    (h : mustSupplement g = true) :
    mustSupplement g = true ∧ maySurcharge g false = false := by
  exact ⟨h, by simp [maySurcharge]⟩

/-- unpaid 指依法应付的票款未支付。
补票义务成立不等于已发生不支付；排除违法收费。 -/
inductive FarePayment where
  | notDue | paid | unpaid | pending
  deriving DecidableEq, Repr

/-- 第815条第1款后段：不支付票款时可以拒绝运输。 -/
def mayRefuse : FarePayment → Bool
  | .unpaid => true
  | _ => false

theorem refusal_iff (p : FarePayment) :
    mayRefuse p = true ↔ p = .unpaid := by
  cases p <;> decide

/-- 第815条第2款：实名制客运合同旅客丢失客票。 -/
def mayRequestReplacement (realName lost : Bool) : Bool :=
  realName && lost

inductive ChargeKind where
  | fareAgain | otherUnreasonable | other
  deriving DecidableEq, Repr

inductive ChargeDecision where
  | barred | notDetermined
  deriving DecidableEq, Repr

/-- other 不意味着收费合法，仅表示本款未直接判断。
挂失补办请求权与禁止收费不以已经提出请求为前提。 -/
def lossCharge (realName lost : Bool) (kind : ChargeKind) : ChargeDecision :=
  if realName && lost then
    match kind with
    | .fareAgain | .otherUnreasonable => .barred
    | .other => .notDetermined
  else .notDetermined

theorem replacement_iff (r l : Bool) :
    mayRequestReplacement r l = true ↔
      r = true ∧ l = true := by
  cases r <;> cases l <;> decide

theorem loss_charge_iff (r l : Bool) (kind : ChargeKind) :
    lossCharge r l kind = .barred ↔
      r = true ∧ l = true ∧
        (kind = .fareAgain ∨ kind = .otherUnreasonable) := by
  cases r <;> cases l <;> cases kind <;> decide

theorem other_charge_undetermined (r l : Bool) :
    lossCharge r l .other = .notDetermined := by
  cases r <;> cases l <;> decide

theorem lost_ticket_alone (rules : Bool) :
    mayRequestReplacement true true = true ∧
    mustSupplement ⟨false, false, false, false⟩ = false ∧
    maySurcharge ⟨false, false, false, false⟩ rules = false ∧
    mayRefuse .paid = false := by
  cases rules <;> decide

theorem lost_overdistance (rules : Bool) :
    mayRequestReplacement true true = true ∧
    mustSupplement ⟨false, true, false, false⟩ = true ∧
    maySurcharge ⟨false, true, false, false⟩ rules = rules ∧
    lossCharge true true .fareAgain = .barred := by
  cases rules <;> decide

/-- 第816条：不能按照客票记载时间乘坐的原因。
own 表示已认定为旅客自身原因。 -/
inductive MissCause where
  | own | carrier | other | pending | noMiss
  deriving DecidableEq, Repr

inductive ChangeTiming where
  | within | late | unhandled | deadlinePending
  deriving DecidableEq, Repr

/-- 已核定的约定截止时点及实际办理时点，
使用同一时间基准的自然数；截止时点包含在期限内。
none 不虚构时点，也不推定已逾期办理。 -/
def classifyTiming (deadline handled : Option Nat) : ChangeTiming :=
  match deadline, handled with
  | none, _ => .deadlinePending
  | some _, none => .unhandled
  | some d, some t => if t ≤ d then .within else .late

def mustHandleWithin : MissCause → Bool
  | .own => true
  | _ => false

inductive ChangeEffect where
  | outside816 | causePending | timely
  | mayKeepFareNoTransport | notHandled | timingPending
  deriving DecidableEq, Repr

/-- mayKeepFareNoTransport 同时表示：
承运人可以不退票款，并不再承担运输义务。
不表示必须拒绝退款。 -/
def changeEffect (cause : MissCause) (timing : ChangeTiming) : ChangeEffect :=
  match cause with
  | .own =>
    match timing with
    | .within => .timely
    | .late => .mayKeepFareNoTransport
    | .unhandled => .notHandled
    | .deadlinePending => .timingPending
  | .pending => .causePending
  | _ => .outside816

theorem timing_within (d t : Nat) (h : t ≤ d) :
    classifyTiming (some d) (some t) = .within := by
  simp [classifyTiming, h]

theorem timing_late (d t : Nat) (h : d < t) :
    classifyTiming (some d) (some t) = .late := by
  have hn : ¬ t ≤ d := by omega
  simp [classifyTiming, hn]

theorem deadline_boundary (d : Nat) :
    classifyTiming (some d) (some d) = .within ∧
    classifyTiming (some d) (some (d + 1)) = .late := by
  constructor
  · exact timing_within d d (Nat.le_refl d)
  · exact timing_late d (d + 1) (by omega)

theorem timing_unknown (t : Option Nat) (d : Nat) :
    classifyTiming none t = .deadlinePending ∧
    classifyTiming (some d) none = .unhandled :=
  ⟨rfl, rfl⟩

theorem change_duty_iff (c : MissCause) :
    mustHandleWithin c = true ↔ c = .own := by
  cases c <;> decide

theorem change_late_iff (c : MissCause) (t : ChangeTiming) :
    changeEffect c t = .mayKeepFareNoTransport ↔
      c = .own ∧ t = .late := by
  cases c <;> cases t <;> decide

theorem change_carrier_outside (t : ChangeTiming) :
    mustHandleWithin .carrier = false ∧
    changeEffect .carrier t = .outside816 :=
  ⟨rfl, rfl⟩

theorem change_timely :
    changeEffect .own .within = .timely := rfl

theorem change_pending (t : ChangeTiming) :
    changeEffect .pending t = .causePending ∧
    changeEffect .own .deadlinePending = .timingPending ∧
    changeEffect .own .unhandled = .notHandled :=
  ⟨rfl, rfl, rfl⟩

-- 第814条：默认成立与两个例外独立触发。
example : formation true false false = .formedAtIssue := by decide
example : formation true true false = .exceptionRule := by decide
example : formation false false true = .exceptionRule := by decide
example : formation true true true = .exceptionRule := by decide

-- 时间、班次、座位分别不符。
example : rideCheck true false true true = .deviation := by decide
example : rideCheck true true false true = .deviation := by decide
example : rideCheck true true true false = .deviation := by decide
example : rideCheck true true true true = .compliant := by decide

-- 四类独立补票及并存，不据类型数量重复计算票款。
example : mustSupplement ⟨true, false, false, false⟩ = true := by decide
example : mustSupplement ⟨false, true, false, false⟩ = true := by decide
example : mustSupplement ⟨false, false, true, false⟩ = true := by decide
example : mustSupplement ⟨false, false, false, true⟩ = true := by decide
example : mustSupplement ⟨true, true, true, true⟩ = true := by decide
example : mustSupplement ⟨false, false, false, false⟩ = false := by decide

example : maySurcharge ⟨true, false, false, false⟩ true = true := by decide
example : maySurcharge ⟨true, false, false, false⟩ false = false := by decide
example : maySurcharge ⟨false, false, false, false⟩ true = false := by decide

example : mayRefuse .unpaid = true := by decide
example : mayRefuse .paid = false := by decide
example : mayRefuse .pending = false := by decide
example : mayRefuse .notDue = false := by decide

-- 实名遗失、非实名遗失及其他费用的边界。
example : mayRequestReplacement true true = true := by decide
example : mayRequestReplacement false true = false := by decide
example : mayRequestReplacement true false = false := by decide
example : lossCharge true true .fareAgain = .barred := by decide
example : lossCharge true true .otherUnreasonable = .barred := by decide
example : lossCharge true true .other = .notDetermined := by decide
example : lossCharge false true .fareAgain = .notDetermined := by decide
example : lossCharge true false .fareAgain = .notDetermined := by decide

-- 同一截止时点前、恰好到期、超期一单位。
example :
    changeEffect .own (classifyTiming (some 100) (some 99)) =
      .timely := by decide
example :
    changeEffect .own (classifyTiming (some 100) (some 100)) =
      .timely := by decide
example :
    changeEffect .own (classifyTiming (some 100) (some 101)) =
      .mayKeepFareNoTransport := by decide
example :
    changeEffect .carrier (classifyTiming (some 100) (some 101)) =
      .outside816 := by decide
example : changeEffect .own (classifyTiming none (some 101)) =
    .timingPending := by decide
example : changeEffect .own (classifyTiming (some 100) none) =
    .notHandled := by decide
example : changeEffect .pending .late = .causePending := by decide
example : changeEffect .other .late = .outside816 := by decide
example : changeEffect .noMiss .late = .outside816 := by decide

end CnLaw.Semantics.PassengerTicket
