import Std

/-!
最高人民法院《关于人民法院网络司法拍卖若干问题的规定》
（法释〔2016〕18号，2017-01-01施行）第17条、第23条、第25条。
官方文本：https://www.court.gov.cn/zixun/xiangqing/24391.html

仅核验普通民事执行网络司法拍卖中的保证金金额及正常结算。
对照最高人民法院《关于进一步规范网络司法拍卖工作的指导意见》
（法〔2024〕238号）第5、9、12点。
第5点的刑事涉案财产无保留价变价规则在本模型范围之外。
第9点的重大事项合议审批与第12点的全程留痕提供实务背景。
-/

namespace CnLaw.Semantics.OnlineAuctionDeposit

/-- 第17条第1款。金额单位为分，正起拍价为适用前提。
下限向上取整，上限向下取整。 -/
def depositRange (startingPrice : Nat) : Nat × Nat :=
  ((startingPrice + 19) / 20, startingPrice / 5)

def validDeposit (startingPrice deposit : Nat) : Bool :=
  let limits := depositRange startingPrice
  decide (0 < startingPrice ∧ limits.1 ≤ deposit ∧ deposit ≤ limits.2)

/-- 交叉相乘后的整数不等式，与按分计算的闭区间等价。 -/
theorem validDeposit_iff (price deposit : Nat) :
    validDeposit price deposit = true ↔
      0 < price ∧ 5 * price ≤ 100 * deposit ∧ 100 * deposit ≤ 20 * price := by
  change decide (0 < price ∧ (price + 19) / 20 ≤ deposit ∧ deposit ≤ price / 5) = true ↔ _
  rw [decide_eq_true_eq]
  omega

theorem deposit_interval_nonempty_iff (price : Nat) :
    (∃ deposit, validDeposit price deposit = true) ↔ 5 ≤ price := by
  constructor
  · rintro ⟨deposit, valid⟩
    have := (validDeposit_iff price deposit).mp valid
    omega
  · intro priceAtLeastFive
    refine ⟨(price + 19) / 20, ?_⟩
    simp [validDeposit, depositRange]
    omega

/-- 第17条第2款。申请执行人债权额由外部核定。 -/
inductive BidderStatus where
  | pendingIdentity
  | ordinary
  | enforcementApplicant (claim : Option Nat)
  deriving DecidableEq, Repr

inductive DepositAssessment where
  | pendingStartingPrice
  | invalidDeposit
  | pendingIdentity
  | pendingClaim
  | pay (amount : Nat)
  | mayProceedWithoutDeposit
  deriving DecidableEq, Repr

/-- 只返回交纳金额或免交选择。实名交纳时点与其他竞买资格条件另行核验。 -/
def assessDeposit (startingPrice : Option Nat) (deposit : Nat) (bidder : BidderStatus) :
    DepositAssessment :=
  match startingPrice with
  | none => .pendingStartingPrice
  | some price =>
    if validDeposit price deposit then
      match bidder with
      | .pendingIdentity => .pendingIdentity
      | .ordinary => .pay deposit
      | .enforcementApplicant none => .pendingClaim
      | .enforcementApplicant (some claim) =>
        if claim < deposit then .pay (deposit - claim) else .mayProceedWithoutDeposit
    else .invalidDeposit

theorem deposit_pending_starting_price (deposit : Nat) (bidder : BidderStatus) :
    assessDeposit none deposit bidder = .pendingStartingPrice := rfl

theorem deposit_invalid (price deposit : Nat) (bidder : BidderStatus)
    (invalid : validDeposit price deposit = false) :
    assessDeposit (some price) deposit bidder = .invalidDeposit := by
  simp [assessDeposit, invalid]

theorem deposit_identity_pending (price deposit : Nat)
    (valid : validDeposit price deposit = true) :
    assessDeposit (some price) deposit .pendingIdentity = .pendingIdentity := by
  simp [assessDeposit, valid]

theorem deposit_claim_pending (price deposit : Nat)
    (valid : validDeposit price deposit = true) :
    assessDeposit (some price) deposit (.enforcementApplicant none) = .pendingClaim := by
  simp [assessDeposit, valid]

theorem ordinary_deposit_due (price deposit : Nat) (valid : validDeposit price deposit = true) :
    assessDeposit (some price) deposit .ordinary = .pay deposit ∧ 0 < deposit := by
  simp only [assessDeposit, valid, ite_true, true_and]
  have := (validDeposit_iff price deposit).mp valid
  omega

theorem applicant_pays_difference_iff (price deposit claim due : Nat) :
    assessDeposit (some price) deposit (.enforcementApplicant (some claim)) = .pay due ↔
      validDeposit price deposit = true ∧ claim < deposit ∧ due = deposit - claim := by
  by_cases valid : validDeposit price deposit = true <;>
    by_cases shortfall : claim < deposit <;> simp [assessDeposit, valid, shortfall, eq_comm]

theorem deposit_waiver_iff (price deposit : Nat) (bidder : BidderStatus) :
    assessDeposit (some price) deposit bidder = .mayProceedWithoutDeposit ↔
      validDeposit price deposit = true ∧
        ∃ claim, bidder = .enforcementApplicant (some claim) ∧ deposit ≤ claim := by
  cases bidder with
  | pendingIdentity | ordinary => by_cases valid : validDeposit price deposit = true <;>
      simp [assessDeposit, valid]
  | enforcementApplicant claim =>
    cases claim with
    | none => by_cases valid : validDeposit price deposit = true <;> simp [assessDeposit, valid]
    | some claim =>
      by_cases valid : validDeposit price deposit = true <;>
        by_cases shortfall : claim < deposit <;> simp [assessDeposit, valid, shortfall] <;> omega

/-- 已核定成交结果及本笔记录对应的竞买人身份。买受人正常履行时适用。
成交或身份待核可记入 pending。 -/
inductive AuctionOutcome where
  | pending
  | unsold
  | soldOtherBidder
  | soldBuyer
  | buyerDefault
  deriving DecidableEq, Repr

/-- 第17条第3款两种交纳方式。noneHeld 表示已查明无保证金可供处置。 -/
inductive DepositHolding where
  | pending
  | noneHeld
  | paidToCourt
  | frozenByProvider
  deriving DecidableEq, Repr

/-- 第23条、第25条。时间戳按同一时基的整秒输入，none 表示时点待核。 -/
structure AuctionClock where
  biddingEndedAt : Option Nat
  soldAt : Option Nat
  deriving DecidableEq, Repr

inductive DepositDisposition where
  | pending
  | outsideScope
  | noDeposit
  | refund (fromBiddingEnd : Option Nat)
  | unfreeze (fromBiddingEnd : Option Nat)
  | mayCredit
  | mayCreditAndTransfer (fromSale : Option Nat)
  deriving DecidableEq, Repr

/-- 冻结款的划转系网络服务提供者划入人民法院指定账户。
充抵价款为许可，冻结款按期划转为义务。 -/
def disposition (outcome : AuctionOutcome) (holding : DepositHolding) (clock : AuctionClock) :
    DepositDisposition :=
  match outcome, holding with
  | .buyerDefault, _ => .outsideScope
  | .pending, _ | _, .pending => .pending
  | _, .noneHeld => .noDeposit
  | .unsold, .paidToCourt | .soldOtherBidder, .paidToCourt => .refund clock.biddingEndedAt
  | .unsold, .frozenByProvider | .soldOtherBidder, .frozenByProvider =>
    .unfreeze clock.biddingEndedAt
  | .soldBuyer, .paidToCourt => .mayCredit
  | .soldBuyer, .frozenByProvider => .mayCreditAndTransfer clock.soldAt

theorem disposition_default_iff (outcome : AuctionOutcome) (holding : DepositHolding)
    (clock : AuctionClock) :
    disposition outcome holding clock = .outsideScope ↔ outcome = .buyerDefault := by
  cases outcome <;> cases holding <;> simp [disposition]

theorem disposition_pending_iff (outcome : AuctionOutcome) (holding : DepositHolding)
    (clock : AuctionClock) :
    disposition outcome holding clock = .pending ↔
      outcome = .pending ∨ (outcome ≠ .buyerDefault ∧ holding = .pending) := by
  cases outcome <;> cases holding <;> simp [disposition]

theorem disposition_no_deposit_iff (outcome : AuctionOutcome) (holding : DepositHolding)
    (clock : AuctionClock) :
    disposition outcome holding clock = .noDeposit ↔
      outcome ≠ .pending ∧ outcome ≠ .buyerDefault ∧ holding = .noneHeld := by
  cases outcome <;> cases holding <;> simp [disposition]

theorem refund_from_bidding_end_iff (outcome : AuctionOutcome) (holding : DepositHolding)
    (clock : AuctionClock) (origin : Option Nat) :
    disposition outcome holding clock = .refund origin ↔
      (outcome = .unsold ∨ outcome = .soldOtherBidder) ∧ holding = .paidToCourt ∧
        origin = clock.biddingEndedAt := by
  cases outcome <;> cases holding <;> simp [disposition, eq_comm]

theorem unfreeze_from_bidding_end_iff (outcome : AuctionOutcome) (holding : DepositHolding)
    (clock : AuctionClock) (origin : Option Nat) :
    disposition outcome holding clock = .unfreeze origin ↔
      (outcome = .unsold ∨ outcome = .soldOtherBidder) ∧ holding = .frozenByProvider ∧
        origin = clock.biddingEndedAt := by
  cases outcome <;> cases holding <;> simp [disposition, eq_comm]

theorem credit_iff (outcome : AuctionOutcome) (holding : DepositHolding)
    (clock : AuctionClock) :
    disposition outcome holding clock = .mayCredit ↔
      outcome = .soldBuyer ∧ holding = .paidToCourt := by
  cases outcome <;> cases holding <;> simp [disposition]

theorem credit_and_transfer_from_sale_iff (outcome : AuctionOutcome) (holding : DepositHolding)
    (clock : AuctionClock) (origin : Option Nat) :
    disposition outcome holding clock = .mayCreditAndTransfer origin ↔
      outcome = .soldBuyer ∧ holding = .frozenByProvider ∧ origin = clock.soldAt := by
  cases outcome <;> cases holding <;> simp [disposition, eq_comm]

inductive Timing where
  | pending
  | noTimedDuty
  | outsideScope
  | beforeStart
  | inTime
  | late
  deriving DecidableEq, Repr

/-- 对要求办理的操作核验闭区间。recordedAt 已核实为对应操作的完成时点。 -/
def checkWithinDay (origin recordedAt : Option Nat) : Timing :=
  match origin, recordedAt with
  | some start, some time =>
    if time < start then .beforeStart
    else if time ≤ start + 86400 then .inTime else .late
  | _, _ => .pending

theorem within_day_pending_iff (origin recordedAt : Option Nat) :
    checkWithinDay origin recordedAt = .pending ↔ origin = none ∨ recordedAt = none := by
  cases origin <;> cases recordedAt <;> simp [checkWithinDay] <;> split <;> simp_all
  split <;> simp_all

theorem within_day_before_start_iff (start time : Nat) :
    checkWithinDay (some start) (some time) = .beforeStart ↔ time < start := by
  by_cases early : time < start <;> by_cases within : time ≤ start + 86400 <;>
    simp [checkWithinDay, early, within]

theorem within_day_in_time_iff (start time : Nat) :
    checkWithinDay (some start) (some time) = .inTime ↔ start ≤ time ∧ time ≤ start + 86400 := by
  by_cases early : time < start <;> simp [checkWithinDay, early] <;> omega

theorem within_day_late_iff (start time : Nat) :
    checkWithinDay (some start) (some time) = .late ↔ start + 86400 < time := by
  by_cases early : time < start <;> simp [checkWithinDay, early] <;> omega

def checkDepositDisposition (duty : DepositDisposition) (recordedAt : Option Nat) : Timing :=
  match duty with
  | .refund origin | .unfreeze origin | .mayCreditAndTransfer origin =>
    checkWithinDay origin recordedAt
  | .noDeposit | .mayCredit => .noTimedDuty
  | .outsideScope => .outsideScope
  | .pending => .pending

theorem deposit_disposition_pending_iff (duty : DepositDisposition) (recordedAt : Option Nat) :
    checkDepositDisposition duty recordedAt = .pending ↔ duty = .pending ∨
      ∃ origin, (duty = .refund origin ∨ duty = .unfreeze origin ∨
        duty = .mayCreditAndTransfer origin) ∧ (origin = none ∨ recordedAt = none) := by
  cases duty <;> simp [checkDepositDisposition, within_day_pending_iff]

theorem deposit_disposition_no_timed_duty (recordedAt : Option Nat) :
    checkDepositDisposition .noDeposit recordedAt = .noTimedDuty ∧
    checkDepositDisposition .mayCredit recordedAt = .noTimedDuty ∧
    checkDepositDisposition .outsideScope recordedAt = .outsideScope := ⟨rfl, rfl, rfl⟩

theorem refund_or_unfreeze_edges (outcome : AuctionOutcome) (holding : DepositHolding)
    (endedAt : Nat) (saleAt : Option Nat)
    (returnRequired : outcome = .unsold ∨ outcome = .soldOtherBidder)
    (held : holding = .paidToCourt ∨ holding = .frozenByProvider) :
    let duty := disposition outcome holding ⟨some endedAt, saleAt⟩
    checkDepositDisposition duty (some (endedAt + 86400)) = .inTime ∧
      checkDepositDisposition duty (some (endedAt + 86401)) = .late := by
  have within := (within_day_in_time_iff endedAt (endedAt + 86400)).mpr (by omega)
  have late := (within_day_late_iff endedAt (endedAt + 86401)).mpr (by omega)
  rcases returnRequired with rfl | rfl <;> rcases held with rfl | rfl <;>
    simp [disposition, checkDepositDisposition, within, late]

theorem frozen_buyer_transfer_edges (biddingEnd : Option Nat) (saleAt : Nat) :
    let duty := disposition .soldBuyer .frozenByProvider ⟨biddingEnd, some saleAt⟩
    checkDepositDisposition duty (some (saleAt + 86400)) = .inTime ∧
      checkDepositDisposition duty (some (saleAt + 86401)) = .late := by
  have within := (within_day_in_time_iff saleAt (saleAt + 86400)).mpr (by omega)
  have late := (within_day_late_iff saleAt (saleAt + 86401)).mpr (by omega)
  simp [disposition, checkDepositDisposition, within, late]

/-- 第25条余款时限独立核验。仅当应付余款已核定，且已查明确系买受人成交后
将足额余款交付人民法院指定账户时，才记录 paidAt。some 0 表示无余款。 -/
def checkBalance (outcome : AuctionOutcome) (balance deadline paidAt : Option Nat) : Timing :=
  match outcome with
  | .pending => .pending
  | .buyerDefault => .outsideScope
  | .unsold | .soldOtherBidder => .noTimedDuty
  | .soldBuyer =>
    match balance, deadline, paidAt with
    | some 0, _, _ => .noTimedDuty
    | some (_ + 1), some due, some paid => if paid ≤ due then .inTime else .late
    | _, _, _ => .pending

theorem balance_pending_iff (outcome : AuctionOutcome) (balance deadline paidAt : Option Nat) :
    checkBalance outcome balance deadline paidAt = .pending ↔ outcome = .pending ∨
      (outcome = .soldBuyer ∧ (balance = none ∨
        (∃ amount, balance = some amount ∧ 0 < amount ∧ (deadline = none ∨ paidAt = none)))) := by
  cases outcome <;> cases balance with
  | none => cases deadline <;> cases paidAt <;> simp [checkBalance]
  | some amount =>
    cases amount <;> cases deadline <;> cases paidAt <;> simp [checkBalance] <;> split <;> simp_all

theorem balance_default (balance deadline paidAt : Option Nat) :
    checkBalance .buyerDefault balance deadline paidAt = .outsideScope := rfl

theorem balance_no_timed_duty_iff (outcome : AuctionOutcome) (balance deadline paidAt : Option Nat) :
    checkBalance outcome balance deadline paidAt = .noTimedDuty ↔
      outcome = .unsold ∨ outcome = .soldOtherBidder ∨ (outcome = .soldBuyer ∧ balance = some 0) := by
  cases outcome <;> cases balance with
  | none => simp [checkBalance]
  | some amount =>
    cases amount <;> cases deadline <;> cases paidAt <;> simp [checkBalance] <;> split <;> simp_all

theorem balance_timing_iff (amount due paid : Nat) (positive : 0 < amount) :
    (checkBalance .soldBuyer (some amount) (some due) (some paid) = .inTime ↔ paid ≤ due) ∧
      (checkBalance .soldBuyer (some amount) (some due) (some paid) = .late ↔ due < paid) := by
  cases amount with
  | zero => omega
  | succ amount =>
    by_cases inTime : paid ≤ due <;> simp [checkBalance, inTime] <;> omega

-- 100万元起拍，保证金闭区间两端及其外侧一分。
example :
    validDeposit 100000000 5000000 = true ∧ validDeposit 100000000 20000000 = true ∧
    validDeposit 100000000 4999999 = false ∧ validDeposit 100000000 20000001 = false := by decide

-- 保证金10万元，已核定债权6万元补交4万元，债权正好10万元可以免交。
example :
    assessDeposit (some 100000000) 10000000 (.enforcementApplicant (some 6000000)) =
      .pay 4000000 ∧
    assessDeposit (some 100000000) 10000000 (.enforcementApplicant (some 10000000)) =
      .mayProceedWithoutDeposit := by decide

example : ¬ (∃ deposit, validDeposit 4 deposit = true) ∧ validDeposit 5 1 = true := by
  exact ⟨by rw [deposit_interval_nonempty_iff]; decide, by decide⟩

-- 同一拍卖的竞价结束与成交时点不同。余款按公告期限独立核验。
example :
    let clock : AuctionClock := ⟨some 100, some 200⟩
    let returned := disposition .soldOtherBidder .paidToCourt clock
    let transfer := disposition .soldBuyer .frozenByProvider clock
    checkDepositDisposition returned (some 86500) = .inTime ∧
    checkDepositDisposition returned (some 86501) = .late ∧
    checkDepositDisposition transfer (some 86600) = .inTime ∧
    checkDepositDisposition transfer (some 86601) = .late ∧
    checkBalance .soldBuyer (some 100) (some 90000) (some 90000) = .inTime ∧
    checkBalance .soldBuyer (some 100) (some 90000) (some 90001) = .late := by decide

example :
    let assess := assessDeposit (some 100000000) 10000000
    assess .ordinary = .pay 10000000 ∧ assess .pendingIdentity = .pendingIdentity ∧
    assess (.enforcementApplicant none) = .pendingClaim ∧
    assessDeposit (some 0) 0 .ordinary = .invalidDeposit := by decide

example :
    let release := disposition .unsold .frozenByProvider ⟨some 100, none⟩
    checkDepositDisposition release (some 86500) = .inTime ∧
    checkDepositDisposition release (some 86501) = .late ∧
    checkDepositDisposition release (some 99) = .beforeStart ∧
    checkDepositDisposition release none = .pending ∧
    disposition .soldBuyer .paidToCourt ⟨some 100, some 200⟩ = .mayCredit := by decide

end CnLaw.Semantics.OnlineAuctionDeposit
