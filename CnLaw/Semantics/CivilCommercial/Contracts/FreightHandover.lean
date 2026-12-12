import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004

/-! 《民法典》第829、830、836、837条。
限货运交付、提货、欠费留置依据及特别提存条件。
各规则分别核验，不推定货损责任或程序已经完成。 -/

namespace CnLaw.Semantics.FreightHandover

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_829.live "" = true ∧
    sec_830.live "" = true ∧
    sec_836.live "" = true ∧
    sec_837.live "" = true := by
  decide

/-- pending 包含缺证及尚未解决的证据矛盾。 -/
inductive Fact where
  | yes | no | pending
  deriving DecidableEq, Repr

def Fact.both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .pending

theorem Fact.both_yes (x y : Fact) :
    x.both y = .yes ↔ x = .yes ∧ y = .yes := by
  cases x <;> cases y <;> simp [Fact.both]

theorem Fact.both_no_left (x : Fact) :
    Fact.both .no x = .no := by
  cases x <;> rfl

theorem Fact.both_no_right (x : Fact) :
    x.both .no = .no := by
  cases x <;> rfl

inductive Amount where
  | notTriggered
  | pending
  | assessed (fen : Nat)
  deriving DecidableEq, Repr

/-- 金额单位为分。none 表示金额尚未核定，
some 0 表示已核定为零，不等于缺证。 -/
def assessedAmount : Fact → Option Nat → Amount
  | .no, _ => .notTriggered
  | .yes, some n => .assessed n
  | _, _ => .pending

-- 第829条：交付前托运人的四种请求。

inductive Action where
  | stopTransport
  | returnGoods
  | changeDestination
  | changeConsignee
  deriving DecidableEq, Repr

inductive Request where
  | made (action : Action)
  | noRequest
  | pending
  deriving DecidableEq, Repr

/-- before 指提出请求时尚未向收货人交付。
made 指托运人已经向承运人提出相应请求。 -/
def request829 (before : Fact) : Request → Fact
  | .made _ => before
  | .noRequest => .no
  | .pending => before.both .pending

/-- caused 为核定的因本次请求造成的承运人损失。
unrelated 为已核定的其他损失，不计入本项赔偿。 -/
def compensation829 (before : Fact) (r : Request)
    (caused : Option Nat) (_unrelated : Nat) : Amount :=
  assessedAmount (request829 before r) caused

theorem four_requests (before : Fact) (a : Action) :
    request829 before (.made a) = before := rfl

theorem after_delivery (r : Request) :
    request829 .no r = .no := by
  cases r <;> rfl

theorem no_request (before : Fact) :
    request829 before .noRequest = .no := rfl

theorem request_pending (a : Action) :
    request829 .pending (.made a) = .pending ∧
    request829 .yes .pending = .pending := by
  exact ⟨rfl, rfl⟩

theorem compensation_exact (a : Action) (n other : Nat) :
    compensation829 .yes (.made a) (some n) other =
      .assessed n := rfl

theorem unrelated_loss_irrelevant (before : Fact)
    (r : Request) (caused : Option Nat) (x y : Nat) :
    compensation829 before r caused x =
      compensation829 before r caused y := rfl

theorem compensation_missing (a : Action) (other : Nat) :
    compensation829 .yes (.made a) none other = .pending :=
  rfl

theorem compensation_after_delivery (r : Request)
    (caused : Option Nat) (other : Nat) :
    compensation829 .no r caused other = .notTriggered := by
  simp [compensation829, after_delivery, assessedAmount]

-- 第830条：到达、通知、及时提货及逾期费用。

/-- 时限事实由外部核定，不预设具体天数。
overdue 包括迟延履行及期限届满仍未履行。 -/
inductive Timing where
  | timely | notDue | overdue | pending
  deriving DecidableEq, Repr

inductive Duty where
  | notTriggered
  | timely | notDue | overdue | pending
  deriving DecidableEq, Repr

def duty : Fact → Timing → Duty
  | .no, _ => .notTriggered
  | .pending, _ => .pending
  | .yes, .timely => .timely
  | .yes, .notDue => .notDue
  | .yes, .overdue => .overdue
  | .yes, .pending => .pending

/-- knows 指承运人知道收货人，不是第837条身份结论。 -/
def notice830 (arrived knows : Fact) (t : Timing) : Duty :=
  duty (arrived.both knows) t

/-- 提货期限及其起算事实须独立核定，
包括有关通知、提货条件及具体收货人身份。 -/
def pickup830 (arrived : Fact) (t : Timing) : Duty :=
  duty arrived t

/-- 仅核定因逾期提货应付承运人的保管费等费用。 -/
def lateFee830 (arrived : Fact) (t : Timing)
    (fee : Option Nat) : Amount :=
  match pickup830 arrived t with
  | .overdue => assessedAmount .yes fee
  | .pending => .pending
  | _ => .notTriggered

theorem notice_overdue_iff (arrived knows : Fact)
    (t : Timing) :
    notice830 arrived knows t = .overdue ↔
      arrived = .yes ∧ knows = .yes ∧ t = .overdue := by
  cases arrived <;> cases knows <;> cases t <;>
    simp [notice830, Fact.both, duty]

theorem notice_unknown_consignee (arrived : Fact)
    (t : Timing) :
    notice830 arrived .no t = .notTriggered := by
  simp [notice830, Fact.both_no_right, duty]

theorem notice_knowledge_pending (t : Timing) :
    notice830 .yes .pending t = .pending := rfl

theorem pickup_overdue_iff (arrived : Fact) (t : Timing) :
    pickup830 arrived t = .overdue ↔
      arrived = .yes ∧ t = .overdue := by
  cases arrived <;> cases t <;> simp [pickup830, duty]

theorem before_arrival (knows : Fact) (t : Timing)
    (fee : Option Nat) :
    notice830 .no knows t = .notTriggered ∧
    pickup830 .no t = .notTriggered ∧
    lateFee830 .no t fee = .notTriggered := by
  simp [notice830, Fact.both_no_left, pickup830,
    lateFee830, duty]

theorem late_fee_exact (n : Nat) :
    lateFee830 .yes .overdue (some n) = .assessed n := rfl

theorem late_fee_missing :
    lateFee830 .yes .overdue none = .pending := rfl

theorem no_late_fee (fee : Option Nat) :
    lateFee830 .yes .timely fee = .notTriggered ∧
    lateFee830 .yes .notDue fee = .notTriggered := by
  exact ⟨rfl, rfl⟩

theorem pickup_pending (fee : Option Nat) :
    lateFee830 .yes .pending fee = .pending := rfl

theorem arrival_pending (t : Timing) (fee : Option Nat) :
    pickup830 .pending t = .pending ∧
    lateFee830 .pending t fee = .pending := by
  exact ⟨rfl, rfl⟩

-- 第836条：欠费及相应运输货物的留置依据。

inductive Debtor where
  | consignor | consignee | other | pending
  deriving DecidableEq, Repr

inductive FeeKind where
  | freight | storage | otherFee | outside | pending
  deriving DecidableEq, Repr

inductive Agreement where
  | defaultRule | different | pending
  deriving DecidableEq, Repr

inductive Lien where
  | statutoryBasis
  | noBasis
  | otherAgreement
  | pending
  deriving DecidableEq, Repr

def debtorGate : Debtor → Fact
  | .consignor | .consignee => .yes
  | .other => .no
  | .pending => .pending

/-- otherFee 仅指外部已核定属于本条的其他费用。 -/
def feeGate : FeeKind → Fact
  | .freight | .storage | .otherFee => .yes
  | .outside => .no
  | .pending => .pending

/-- 已到期而未支付的余额，不是费用原始总额。 -/
def unpaidGate : Option Nat → Fact
  | none => .pending
  | some 0 => .no
  | some (Nat.succ _) => .yes

def debtGate (d : Debtor) (k : FeeKind)
    (unpaid : Option Nat) (corresponding : Fact) : Fact :=
  (debtorGate d).both
    ((feeGate k).both ((unpaidGate unpaid).both corresponding))

/-- 仅核验第836条特别依据。
另有约定时转查该约定，不推定约定效力或内容。 -/
def lien836 (d : Debtor) (k : FeeKind)
    (unpaid : Option Nat) (corresponding : Fact)
    (a : Agreement) : Lien :=
  match debtGate d k unpaid corresponding with
  | .no => .noBasis
  | .pending => .pending
  | .yes =>
    match a with
    | .defaultRule => .statutoryBasis
    | .different => .otherAgreement
    | .pending => .pending

theorem debtor_yes_iff (d : Debtor) :
    debtorGate d = .yes ↔
      d = .consignor ∨ d = .consignee := by
  cases d <;> simp [debtorGate]

theorem fee_kind_yes_iff (k : FeeKind) :
    feeGate k = .yes ↔
      k = .freight ∨ k = .storage ∨ k = .otherFee := by
  cases k <;> simp [feeGate]

theorem unpaid_yes_iff (u : Option Nat) :
    unpaidGate u = .yes ↔ ∃ n : Nat, u = some (n + 1) := by
  cases u with
  | none => simp [unpaidGate]
  | some n =>
    cases n <;> simp [unpaidGate]

theorem debt_gate_yes (d : Debtor) (k : FeeKind)
    (u : Option Nat) (c : Fact) :
    debtGate d k u c = .yes ↔
      (d = .consignor ∨ d = .consignee) ∧
      (k = .freight ∨ k = .storage ∨ k = .otherFee) ∧
      (∃ n : Nat, u = some (n + 1)) ∧ c = .yes := by
  simp only [debtGate, Fact.both_yes, debtor_yes_iff,
    fee_kind_yes_iff, unpaid_yes_iff]

theorem lien_iff (d : Debtor) (k : FeeKind)
    (u : Option Nat) (c : Fact) (a : Agreement) :
    lien836 d k u c a = .statutoryBasis ↔
      debtGate d k u c = .yes ∧ a = .defaultRule := by
  cases h : debtGate d k u c <;> cases a <;>
    simp [lien836, h]

theorem paid_no_lien (d : Debtor) (k : FeeKind)
    (c : Fact) (a : Agreement) :
    lien836 d k (some 0) c a = .noBasis := by
  simp [lien836, debtGate, unpaidGate,
    Fact.both_no_left, Fact.both_no_right]

theorem unrelated_goods_no_lien (d : Debtor) (k : FeeKind)
    (u : Option Nat) (a : Agreement) :
    lien836 d k u .no a = .noBasis := by
  simp [lien836, debtGate, Fact.both_no_right]

theorem agreement_controls (d : Debtor) (k : FeeKind)
    (u : Option Nat) (c : Fact)
    (h : debtGate d k u c = .yes) :
    lien836 d k u c .different = .otherAgreement ∧
    lien836 d k u c .pending = .pending := by
  simp [lien836, h]

theorem debt_pending (d : Debtor) (k : FeeKind)
    (u : Option Nat) (c : Fact) (a : Agreement)
    (h : debtGate d k u c = .pending) :
    lien836 d k u c a = .pending := by
  simp [lien836, h]

-- 第837条：依法提存的特别条件。

inductive Identity where
  | identified | unidentified | pending
  deriving DecidableEq, Repr

/-- pending 包含是否拒收或拒收理由尚未查明。 -/
inductive Refusal where
  | noRefusal | justified | unjustified | pending
  deriving DecidableEq, Repr

/-- 仅判断第837条特别条件，假设承运人仍持有
可供交付的货物，不判断提存程序及债务消灭。 -/
def deposit837 : Identity → Refusal → Fact
  | .unidentified, _ => .yes
  | _, .unjustified => .yes
  | .identified, .noRefusal => .no
  | .identified, .justified => .no
  | _, _ => .pending

theorem deposit_yes_iff (i : Identity) (r : Refusal) :
    deposit837 i r = .yes ↔
      i = .unidentified ∨ r = .unjustified := by
  cases i <;> cases r <;> simp [deposit837]

theorem deposit_no_iff (i : Identity) (r : Refusal) :
    deposit837 i r = .no ↔
      i = .identified ∧
        (r = .noRefusal ∨ r = .justified) := by
  cases i <;> cases r <;> simp [deposit837]

theorem deposit_pending_identity :
    deposit837 .pending .noRefusal = .pending := rfl

theorem deposit_pending_reason :
    deposit837 .identified .pending = .pending := rfl

/-- 逾期费用与拒收是不同事实、不同法律后果。 -/
theorem delay_not_refusal (n : Nat) :
    lateFee830 .yes .overdue (some n) = .assessed n ∧
    deposit837 .identified .noRefusal = .no := by
  exact ⟨rfl, rfl⟩

-- 正反算例。

example :
    request829 .yes (.made .stopTransport) = .yes ∧
    request829 .yes (.made .returnGoods) = .yes ∧
    request829 .yes (.made .changeDestination) = .yes ∧
    request829 .yes (.made .changeConsignee) = .yes := by
  decide

example :
    compensation829 .yes (.made .changeDestination)
      (some 80000) 20000 = .assessed 80000 ∧
    compensation829 .yes (.made .returnGoods)
      (some 0) 20000 = .assessed 0 ∧
    compensation829 .yes (.made .returnGoods)
      none 20000 = .pending := by
  decide

example :
    request829 .no (.made .changeConsignee) = .no ∧
    request829 .pending (.made .stopTransport) = .pending :=
  by decide

example :
    notice830 .yes .yes .timely = .timely ∧
    notice830 .yes .yes .overdue = .overdue ∧
    notice830 .yes .no .overdue = .notTriggered ∧
    notice830 .yes .pending .timely = .pending := by
  decide

example :
    lateFee830 .yes .overdue (some 5000) = .assessed 5000 ∧
    lateFee830 .yes .notDue (some 5000) = .notTriggered ∧
    lateFee830 .yes .pending (some 5000) = .pending := by
  decide

example :
    lien836 .consignor .freight (some 1)
      .yes .defaultRule = .statutoryBasis ∧
    lien836 .consignee .storage (some 5000)
      .yes .defaultRule = .statutoryBasis ∧
    lien836 .consignor .otherFee (some 1)
      .yes .different = .otherAgreement := by
  decide

example :
    lien836 .other .freight (some 1)
      .yes .defaultRule = .noBasis ∧
    lien836 .consignee .storage (some 0)
      .yes .defaultRule = .noBasis ∧
    lien836 .consignee .storage (some 1)
      .no .defaultRule = .noBasis := by
  decide

example :
    lien836 .consignor .freight none
      .yes .defaultRule = .pending ∧
    lien836 .consignor .freight (some 1)
      .pending .defaultRule = .pending ∧
    lien836 .consignor .freight (some 1)
      .yes .pending = .pending := by
  decide

example :
    deposit837 .unidentified .pending = .yes ∧
    deposit837 .identified .unjustified = .yes ∧
    deposit837 .identified .justified = .no ∧
    deposit837 .identified .noRefusal = .no ∧
    deposit837 .pending .noRefusal = .pending ∧
    deposit837 .identified .pending = .pending := by
  decide

def demoOutput : IO Unit := do
  IO.println s!"829条请求致损：{repr
    (compensation829 .yes (.made .changeDestination)
      (some 80000) 20000)}"
  IO.println s!"830条逾期费用：{repr
    (lateFee830 .yes .overdue (some 5000))}"
  IO.println s!"836条留置依据：{repr
    (lien836 .consignee .storage (some 5000)
      .yes .defaultRule)}"
  IO.println s!"837条仅迟延未拒收：{repr
    (deposit837 .identified .noRefusal)}"

end CnLaw.Semantics.FreightHandover
