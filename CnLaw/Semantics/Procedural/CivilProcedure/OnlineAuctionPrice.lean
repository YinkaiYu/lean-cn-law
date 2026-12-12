import Std

/-!
最高人民法院《关于人民法院网络司法拍卖若干问题的规定》（法释〔2016〕18 号，
2017 年 1 月 1 日起施行）第 10 条、第 12 条第 1 款、第 26 条。
仅核验普通民事执行中有保留价的首次网拍及首次无人出价流拍后的再拍。
金额以整分表示。本模型的已核定参照价及前次起拍价均须为正，传入 0 时待核。
期间接受按同一日数口径依法计算的结果，0 可表示同日内先后发生。
均由调用方核实所涉证据、事件顺序和标的类别。通过仅指所列检查通过。
-/

namespace CnLaw.Semantics.OnlineAuctionPrice

inductive Scope where
  | ordinaryWithReserve
  | specialProperty
  | withoutReserve
  | otherProcedure
  | pending
  deriving DecidableEq, Repr

inductive Check where
  | passes
  | fails
  | pending
  | outsideScope
  | notTriggered
  deriving DecidableEq, Repr

inductive Fact where
  | confirmed
  | disproved
  | pending
  deriving DecidableEq, Repr

private def Scope.check (scope : Scope) (result : Check) : Check :=
  match scope with
  | .ordinaryWithReserve => result
  | .pending => .pending
  | .specialProperty | .withoutReserve | .otherProcedure => .outsideScope

private def checkCondition (condition : Prop) [Decidable condition] : Check :=
  if condition then .passes else .fails

inductive Assessment where
  | assessed (cents : Nat)
  | confirmedNotAssessed
  | pending
  deriving DecidableEq, Repr

/-- 市价证据应核实其金额及作为第 10 条参照基数的适用性。 -/
inductive MarketEvidence where
  | applicable (cents : Nat)
  | inapplicable
  | pending
  deriving DecidableEq, Repr

inductive Reference where
  | appraisal (cents : Nat)
  | market (cents : Nat)
  | inapplicable
  | pending
  deriving DecidableEq, Repr

def selectReference (assessment : Assessment) (market : MarketEvidence) : Reference :=
  match assessment, market with
  | .assessed cents, _ => if cents = 0 then .pending else .appraisal cents
  | .confirmedNotAssessed, .applicable cents => if cents = 0 then .pending else .market cents
  | .confirmedNotAssessed, .inapplicable => .inapplicable
  | _, _ => .pending

/-- 第 10 条的 70% 下限，向上取到最低整分。 -/
def minimumFirstPrice (reference : Nat) : Nat := (7 * reference + 9) / 10

structure FirstPrice where
  scope : Scope
  assessment : Assessment
  market : MarketEvidence
  partyConsultation : Fact
  reserve : Option Nat
  opening : Option Nat
  deriving Repr

private def checkAmounts (base : Nat) (reserve opening : Option Nat) : Check :=
  match reserve, opening with
  | some reserve, some opening =>
      checkCondition (reserve = opening ∧ minimumFirstPrice base ≤ opening)
  | _, _ => .pending

/-- 市价分支核验是否征询意见，当事人同意与否由相应程序处理。 -/
def checkFirstPrice (input : FirstPrice) : Check :=
  input.scope.check <|
    match selectReference input.assessment input.market with
    | .appraisal base => checkAmounts base input.reserve input.opening
    | .market base =>
        match input.partyConsultation with
        | .confirmed => checkAmounts base input.reserve input.opening
        | .disproved => .fails
        | .pending => .pending
    | .inapplicable => .outsideScope
    | .pending => .pending

inductive Property where
  | movable
  | immovable
  | otherPropertyRight
  deriving DecidableEq, Repr

def firstNoticeDays : Property → Int
  | .movable => 15
  | .immovable | .otherPropertyRight => 30

def repeatNoticeDays : Property → Int
  | .movable => 7
  | .immovable | .otherPropertyRight => 15

structure Notice where
  statutoryChannel : Fact
  auctionPlatform : Fact
  simultaneous : Fact
  leadDays : Option Int
  deriving Repr

/-- 第 12 条第 1 款的发布条件与适用的公告提前期。 -/
def checkNotice (minimum : Int) (notice : Notice) : Check :=
  match notice.statutoryChannel, notice.auctionPlatform, notice.simultaneous, notice.leadDays with
  | .confirmed, .confirmed, .confirmed, some days => checkCondition (minimum ≤ days)
  | .disproved, _, _, _ | _, .disproved, _, _ | _, _, .disproved, _ => .fails
  | _, _, _, _ => .pending

def checkFirstNotice (scope : Scope) (property : Property) (notice : Notice) : Check :=
  scope.check (checkNotice (firstNoticeDays property) notice)

def checkRepeatNotice (scope : Scope) (property : Property) (notice : Notice) : Check :=
  scope.check (checkNotice (repeatNoticeDays property) notice)

/-- 由调用方依法核定竞价期间是否无人有效出价。待核包括出价记录不完整。 -/
inductive BidEvidence where
  | noValidBid
  | hasValidBid
  | pending
  deriving DecidableEq, Repr

/-- 第 26 条第 1 款的至多 20% 降幅，等价于前次起拍价的 80% 下限。 -/
def minimumRepeatPrice (previous : Nat) : Nat := (4 * previous + 4) / 5

structure RepeatAuction where
  scope : Scope
  property : Property
  firstBids : BidEvidence
  firstPlatform : Option Nat
  repeatPlatform : Option Nat
  daysSinceFailure : Option Int
  notice : Notice
  previousOpening : Option Nat
  repeatOpening : Option Nat
  deriving Repr

/-- 公告早于首次流拍的记录转人工核对时序，不据此认定违反第26条。 -/
private def repeatRequirements (input : RepeatAuction) : Check :=
  match input.firstPlatform, input.repeatPlatform, input.daysSinceFailure,
      input.previousOpening, input.repeatOpening with
  | some first, some second, some days, some previous, some opening =>
      if previous = 0 then .pending
      else if days < input.notice.leadDays.getD days then .pending
      else if first = second ∧ 0 ≤ days ∧ days ≤ 30 ∧ minimumRepeatPrice previous ≤ opening then
        checkNotice (repeatNoticeDays input.property) input.notice
      else .fails
  | _, _, _, _, _ => .pending

/-- 只从已核定的首次无人有效出价流拍进入再拍检查。平台标识须经核验。 -/
def checkRepeatAuction (input : RepeatAuction) : Check :=
  input.scope.check <|
    match input.firstBids with
    | .noValidBid => repeatRequirements input
    | .hasValidBid => .notTriggered
    | .pending => .pending

inductive SaleOption where
  | maySellOn (platform : Nat)
  | notTriggered
  | pending
  | outsideScope
  deriving DecidableEq, Repr

/-- 第 26 条第 2 款在已核定再拍流拍后留下依法变卖的选择。 -/
def saleAfterRepeat (scope : Scope) (repeatBids : BidEvidence)
    (repeatPlatform : Option Nat) : SaleOption :=
  match scope, repeatBids, repeatPlatform with
  | .ordinaryWithReserve, .noValidBid, some platform => .maySellOn platform
  | .ordinaryWithReserve, .hasValidBid, _ => .notTriggered
  | .ordinaryWithReserve, _, _ | .pending, _, _ => .pending
  | _, _, _ => .outsideScope

theorem minimumFirstPrice_iff (reference opening : Nat) :
    minimumFirstPrice reference ≤ opening ↔ 7 * reference ≤ 10 * opening := by
  unfold minimumFirstPrice
  omega

theorem minimumRepeatPrice_iff (previous opening : Nat) :
    minimumRepeatPrice previous ≤ opening ↔ 4 * previous ≤ 5 * opening := by
  unfold minimumRepeatPrice
  omega

theorem firstPrice_least_cent (reference : Nat) :
    7 * reference ≤ 10 * minimumFirstPrice reference ∧
    ∀ opening < minimumFirstPrice reference, 10 * opening < 7 * reference := by
  constructor
  · exact (minimumFirstPrice_iff _ _).mp (Nat.le_refl _)
  · intro opening below
    exact Nat.lt_of_not_ge (mt (minimumFirstPrice_iff _ _).mpr (Nat.not_le.mpr below))

theorem repeatPrice_least_cent (previous : Nat) :
    4 * previous ≤ 5 * minimumRepeatPrice previous ∧
    ∀ opening < minimumRepeatPrice previous, 5 * opening < 4 * previous := by
  constructor
  · exact (minimumRepeatPrice_iff _ _).mp (Nat.le_refl _)
  · intro opening below
    exact Nat.lt_of_not_ge (mt (minimumRepeatPrice_iff _ _).mpr (Nat.not_le.mpr below))

theorem appraisal_takes_precedence (base : Nat) (market : MarketEvidence) :
    selectReference (.assessed base) market = (if base = 0 then .pending else .appraisal base) := rfl

theorem market_requires_confirmed_no_assessment (assessment : Assessment) (market : MarketEvidence)
    (base : Nat) :
    selectReference assessment market = .market base ↔
      assessment = .confirmedNotAssessed ∧ market = .applicable base ∧ base ≠ 0 := by
  cases assessment <;> cases market <;> simp [selectReference] <;> split <;> simp_all
  intro equality
  subst base
  assumption

theorem reference_pending_iff (assessment : Assessment) (market : MarketEvidence) :
    selectReference assessment market = .pending ↔
      assessment = .pending ∨ assessment = .assessed 0 ∨
        assessment = .confirmedNotAssessed ∧ (market = .pending ∨ market = .applicable 0) := by
  cases assessment <;> cases market <;> simp [selectReference] <;> split <;> simp_all

theorem reference_inapplicable_iff (assessment : Assessment) (market : MarketEvidence) :
    selectReference assessment market = .inapplicable ↔
      assessment = .confirmedNotAssessed ∧ market = .inapplicable := by
  cases assessment <;> cases market <;> simp [selectReference] <;> split <;> simp_all

theorem firstPrice_assessed (market : MarketEvidence) (consultation : Fact)
    (base reserve opening : Nat) (positive : base ≠ 0) :
    checkFirstPrice ⟨.ordinaryWithReserve, .assessed base, market, consultation,
      some reserve, some opening⟩ =
      (if reserve = opening ∧ 7 * base ≤ 10 * opening then .passes else .fails) := by
  simp [checkFirstPrice, Scope.check, selectReference, checkAmounts, checkCondition,
    minimumFirstPrice_iff, positive]

theorem firstPrice_market (consultation : Fact) (base reserve opening : Nat) (positive : base ≠ 0) :
    checkFirstPrice ⟨.ordinaryWithReserve, .confirmedNotAssessed, .applicable base, consultation,
      some reserve, some opening⟩ =
      (match consultation with
      | .confirmed => if reserve = opening ∧ 7 * base ≤ 10 * opening then .passes else .fails
      | .disproved => .fails
      | .pending => .pending) := by
  cases consultation <;>
    simp [checkFirstPrice, Scope.check, selectReference, checkAmounts, checkCondition,
      minimumFirstPrice_iff, positive]

theorem firstPrice_zero_reference (market : MarketEvidence) (consultation : Fact)
    (reserve opening : Option Nat) :
    checkFirstPrice ⟨.ordinaryWithReserve, .assessed 0, market, consultation, reserve, opening⟩ =
      .pending ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .confirmedNotAssessed, .applicable 0,
      consultation, reserve, opening⟩ = .pending := by
  simp [checkFirstPrice, Scope.check, selectReference]

theorem firstPrice_reference_guards (input : FirstPrice) (scope : input.scope = .ordinaryWithReserve) :
    (selectReference input.assessment input.market = .pending →
      checkFirstPrice input = .pending) ∧
    (selectReference input.assessment input.market = .inapplicable →
      checkFirstPrice input = .outsideScope) := by
  constructor <;> intro reference <;> simp [checkFirstPrice, scope, Scope.check, reference]

theorem firstPrice_missing_amount (input : FirstPrice) (scope : input.scope = .ordinaryWithReserve)
    (missing : input.reserve = none ∨ input.opening = none)
    (ready : (∃ base, selectReference input.assessment input.market = .appraisal base) ∨
      (∃ base, selectReference input.assessment input.market = .market base) ∧
        input.partyConsultation = .confirmed) :
    checkFirstPrice input = .pending := by
  unfold checkFirstPrice
  rw [scope]
  rcases ready with ⟨base, reference⟩ | ⟨⟨base, reference⟩, consulted⟩
  · rcases missing with missing | missing
    · simp [Scope.check, reference, checkAmounts, missing]
    · cases input.reserve <;> simp [Scope.check, checkAmounts, *]
  · rcases missing with missing | missing
    · simp [Scope.check, reference, checkAmounts, missing, consulted]
    · cases input.reserve <;> simp [Scope.check, checkAmounts, *]

theorem firstPrice_market_consultation_guard (input : FirstPrice) (base : Nat)
    (scope : input.scope = .ordinaryWithReserve)
    (reference : selectReference input.assessment input.market = .market base) :
    (input.partyConsultation = .disproved → checkFirstPrice input = .fails) ∧
    (input.partyConsultation = .pending → checkFirstPrice input = .pending) := by
  constructor <;> intro consultation <;>
    simp [checkFirstPrice, Scope.check, scope, reference, consultation]

theorem checkNotice_passes_iff (minimum : Int) (notice : Notice) :
    checkNotice minimum notice = .passes ↔
      notice.statutoryChannel = .confirmed ∧ notice.auctionPlatform = .confirmed ∧
      notice.simultaneous = .confirmed ∧ ∃ days, notice.leadDays = some days ∧ minimum ≤ days := by
  rcases notice with ⟨statutory, platform, simultaneous, days⟩
  cases statutory <;> cases platform <;> cases simultaneous <;> cases days <;>
    simp [checkNotice, checkCondition]

theorem checkNotice_fails_iff (minimum : Int) (notice : Notice) :
    checkNotice minimum notice = .fails ↔
      notice.statutoryChannel = .disproved ∨ notice.auctionPlatform = .disproved ∨
      notice.simultaneous = .disproved ∨
      notice.statutoryChannel = .confirmed ∧ notice.auctionPlatform = .confirmed ∧
        notice.simultaneous = .confirmed ∧ ∃ days, notice.leadDays = some days ∧ days < minimum := by
  rcases notice with ⟨statutory, platform, simultaneous, days⟩
  cases statutory <;> cases platform <;> cases simultaneous <;> cases days <;>
    simp [checkNotice, checkCondition, Int.not_le]

theorem checkNotice_pending_iff (minimum : Int) (notice : Notice) :
    checkNotice minimum notice = .pending ↔
      notice.statutoryChannel ≠ .disproved ∧ notice.auctionPlatform ≠ .disproved ∧
      notice.simultaneous ≠ .disproved ∧
        (notice.statutoryChannel = .pending ∨ notice.auctionPlatform = .pending ∨
          notice.simultaneous = .pending ∨ notice.leadDays = none) := by
  rcases notice with ⟨statutory, platform, simultaneous, days⟩
  cases statutory <;> cases platform <;> cases simultaneous <;> cases days <;>
    simp [checkNotice, checkCondition]
  split <;> simp

theorem notice_boundaries (property : Property) :
    checkFirstNotice .ordinaryWithReserve property
      ⟨.confirmed, .confirmed, .confirmed, some (firstNoticeDays property)⟩ = .passes ∧
    checkFirstNotice .ordinaryWithReserve property
      ⟨.confirmed, .confirmed, .confirmed, some (firstNoticeDays property - 1)⟩ = .fails ∧
    checkRepeatNotice .ordinaryWithReserve property
      ⟨.confirmed, .confirmed, .confirmed, some (repeatNoticeDays property)⟩ = .passes ∧
    checkRepeatNotice .ordinaryWithReserve property
      ⟨.confirmed, .confirmed, .confirmed, some (repeatNoticeDays property - 1)⟩ = .fails := by
  cases property <;> decide

theorem repeat_auction_bid_guards (input : RepeatAuction) (scope : input.scope = .ordinaryWithReserve) :
    (input.firstBids = .pending → checkRepeatAuction input = .pending) ∧
    (input.firstBids = .hasValidBid → checkRepeatAuction input = .notTriggered) := by
  constructor <;> intro bids <;> simp [checkRepeatAuction, Scope.check, scope, bids]

theorem repeat_auction_missing_facts (input : RepeatAuction) (scope : input.scope = .ordinaryWithReserve)
    (bids : input.firstBids = .noValidBid)
    (missing : input.firstPlatform = none ∨ input.repeatPlatform = none ∨
      input.daysSinceFailure = none ∨ input.previousOpening = none ∨ input.repeatOpening = none) :
    checkRepeatAuction input = .pending := by
  rcases input with ⟨scope', property, bids', first, second, days, notice, previous, opening⟩
  cases scope
  cases bids
  cases first <;> cases second <;> cases days <;> cases previous <;> cases opening <;>
    simp_all [checkRepeatAuction, Scope.check, repeatRequirements]

theorem repeat_auction_zero_previous (input : RepeatAuction)
    (scope : input.scope = .ordinaryWithReserve) (bids : input.firstBids = .noValidBid)
    (zero : input.previousOpening = some 0) :
    checkRepeatAuction input = .pending := by
  rcases input with ⟨scope', property, bids', first, second, days, notice, previous, opening⟩
  cases scope
  cases bids
  cases zero
  cases first <;> cases second <;> cases days <;> cases opening <;>
    simp [checkRepeatAuction, Scope.check, repeatRequirements]

theorem repeat_auction_known_facts (property : Property) (notice : Notice)
    (firstPlatform repeatPlatform previous opening : Nat) (days : Int) (positive : previous ≠ 0) :
    checkRepeatAuction
      ⟨.ordinaryWithReserve, property, .noValidBid, some firstPlatform, some repeatPlatform,
        some days, notice, some previous, some opening⟩ =
      (if days < notice.leadDays.getD days then .pending
       else if firstPlatform = repeatPlatform ∧ 0 ≤ days ∧ days ≤ 30 ∧ 4 * previous ≤ 5 * opening then
        checkNotice (repeatNoticeDays property) notice else .fails) := by
  simp [checkRepeatAuction, Scope.check, repeatRequirements, minimumRepeatPrice_iff, positive]

theorem repeat_auction_known_passes_iff (property : Property) (notice : Notice)
    (firstPlatform repeatPlatform previous opening : Nat) (days : Int) (positive : previous ≠ 0) :
    checkRepeatAuction
      ⟨.ordinaryWithReserve, property, .noValidBid, some firstPlatform, some repeatPlatform,
        some days, notice, some previous, some opening⟩ = .passes ↔
      firstPlatform = repeatPlatform ∧ 0 ≤ days ∧ days ≤ 30 ∧
        notice.leadDays.getD days ≤ days ∧ 4 * previous ≤ 5 * opening ∧
        checkRepeatNotice .ordinaryWithReserve property notice = .passes := by
  rw [repeat_auction_known_facts _ _ _ _ _ _ _ positive]
  simp only [checkRepeatNotice, Scope.check]
  split
  · rename_i h
    simp [Int.not_le.mpr h]
  · rename_i h
    have ordered : notice.leadDays.getD days ≤ days := by omega
    split <;> simp_all <;> omega

theorem repeat_auction_inconsistent_notice (property : Property) (notice : Notice)
    (firstPlatform repeatPlatform previous opening : Nat) (days lead : Int)
    (positive : previous ≠ 0) (noticeLead : notice.leadDays = some lead) (tooEarly : days < lead) :
    checkRepeatAuction
      ⟨.ordinaryWithReserve, property, .noValidBid, some firstPlatform, some repeatPlatform,
        some days, notice, some previous, some opening⟩ = .pending := by
  rw [repeat_auction_known_facts _ _ _ _ _ _ _ positive]
  simp [noticeLead, tooEarly]

theorem saleAfterRepeat_available_iff (scope : Scope) (bids : BidEvidence)
    (evidence : Option Nat) (platform : Nat) :
    saleAfterRepeat scope bids evidence = .maySellOn platform ↔
      scope = .ordinaryWithReserve ∧ bids = .noValidBid ∧ evidence = some platform := by
  cases scope <;> cases bids <;> cases evidence <;> simp [saleAfterRepeat]

theorem saleAfterRepeat_pending_iff (scope : Scope) (bids : BidEvidence) (platform : Option Nat) :
    saleAfterRepeat scope bids platform = .pending ↔
      scope = .pending ∨
        scope = .ordinaryWithReserve ∧ (bids = .pending ∨ bids = .noValidBid ∧ platform = none) := by
  cases scope <;> cases bids <;> cases platform <;> simp [saleAfterRepeat]

theorem saleAfterRepeat_not_triggered_iff (scope : Scope) (bids : BidEvidence)
    (platform : Option Nat) :
    saleAfterRepeat scope bids platform = .notTriggered ↔
      scope = .ordinaryWithReserve ∧ bids = .hasValidBid := by
  cases scope <;> cases bids <;> cases platform <;> simp [saleAfterRepeat]

theorem excluded_scope (scope : Scope)
    (excluded : scope = .specialProperty ∨ scope = .withoutReserve ∨ scope = .otherProcedure)
    (price : FirstPrice) (auction : RepeatAuction) (property : Property) (notice : Notice)
    (bids : BidEvidence) (platform : Option Nat) :
    checkFirstPrice { price with scope } = .outsideScope ∧
    checkFirstNotice scope property notice = .outsideScope ∧
    checkRepeatNotice scope property notice = .outsideScope ∧
    checkRepeatAuction { auction with scope } = .outsideScope ∧
    saleAfterRepeat scope bids platform = .outsideScope := by
  rcases excluded with rfl | rfl | rfl <;>
    simp [checkFirstPrice, checkFirstNotice, checkRepeatNotice, checkRepeatAuction,
      Scope.check, saleAfterRepeat]

theorem pending_scope (price : FirstPrice) (auction : RepeatAuction) (property : Property)
    (notice : Notice) (bids : BidEvidence) (platform : Option Nat) :
    checkFirstPrice { price with scope := .pending } = .pending ∧
    checkFirstNotice .pending property notice = .pending ∧
    checkRepeatNotice .pending property notice = .pending ∧
    checkRepeatAuction { auction with scope := .pending } = .pending ∧
    saleAfterRepeat .pending bids platform = .pending := by
  simp [checkFirstPrice, checkFirstNotice, checkRepeatNotice, checkRepeatAuction,
    Scope.check, saleAfterRepeat]

-- 验收算例。金额以分、提前期和流拍后经过期间以日为单位。
example :
    minimumFirstPrice 100000000 = 70000000 ∧ minimumFirstPrice 80000000 = 56000000 ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .assessed 100000000, .applicable 80000000,
      .pending, some 56000000, some 56000000⟩ = .fails ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .assessed 100000000, .applicable 80000000,
      .pending, some 70000000, some 70000000⟩ = .passes ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .confirmedNotAssessed, .applicable 80000000,
      .confirmed, some 56000000, some 56000000⟩ = .passes ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .pending, .applicable 80000000,
      .confirmed, some 56000000, some 56000000⟩ = .pending := by decide

example :
    minimumFirstPrice 101 = 71 ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .assessed 101, .pending, .pending,
      some 71, some 71⟩ = .passes ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .assessed 101, .pending, .pending,
      some 70, some 70⟩ = .fails ∧
    checkFirstPrice ⟨.ordinaryWithReserve, .assessed 101, .pending, .pending,
      some 72, some 71⟩ = .fails := by decide

private def verifiedNotice (days : Int) : Notice :=
  ⟨.confirmed, .confirmed, .confirmed, some days⟩

example :
    checkFirstNotice .ordinaryWithReserve .movable (verifiedNotice 15) = .passes ∧
    checkFirstNotice .ordinaryWithReserve .movable (verifiedNotice 14) = .fails ∧
    checkRepeatNotice .ordinaryWithReserve .movable (verifiedNotice 7) = .passes ∧
    checkRepeatNotice .ordinaryWithReserve .movable (verifiedNotice 6) = .fails := by decide

example :
    checkFirstNotice .ordinaryWithReserve .immovable (verifiedNotice 30) = .passes ∧
    checkFirstNotice .ordinaryWithReserve .immovable (verifiedNotice 29) = .fails ∧
    checkRepeatNotice .ordinaryWithReserve .immovable (verifiedNotice 15) = .passes ∧
    checkRepeatNotice .ordinaryWithReserve .immovable (verifiedNotice 14) = .fails := by decide

example :
    checkFirstNotice .ordinaryWithReserve .otherPropertyRight (verifiedNotice 30) = .passes ∧
    checkFirstNotice .ordinaryWithReserve .otherPropertyRight (verifiedNotice 29) = .fails ∧
    checkRepeatNotice .ordinaryWithReserve .otherPropertyRight (verifiedNotice 15) = .passes ∧
    checkRepeatNotice .ordinaryWithReserve .otherPropertyRight (verifiedNotice 14) = .fails := by decide

example :
    let auction : RepeatAuction :=
      ⟨.ordinaryWithReserve, .movable, .noValidBid, some 1, some 1, some 30,
        ⟨.confirmed, .confirmed, .confirmed, some 7⟩, some 70000000, some 56000000⟩
    checkRepeatAuction auction = .passes ∧
    checkRepeatAuction { auction with repeatOpening := some 55999999 } = .fails ∧
    checkRepeatAuction { auction with daysSinceFailure := some 31 } = .fails ∧
    checkRepeatAuction { auction with daysSinceFailure := some 6 } = .pending ∧
    checkRepeatAuction { auction with repeatPlatform := some 2 } = .fails ∧
    checkRepeatAuction { auction with firstBids := .pending } = .pending := by decide

example :
    let market : FirstPrice :=
      ⟨.ordinaryWithReserve, .confirmedNotAssessed, .applicable 80000000,
        .pending, some 56000000, some 56000000⟩
    checkFirstPrice market = .pending ∧
    checkFirstPrice { market with partyConsultation := .disproved } = .fails ∧
    checkFirstPrice { market with assessment := .assessed 0 } = .pending ∧
    saleAfterRepeat .ordinaryWithReserve .noValidBid (some 3) = .maySellOn 3 ∧
    saleAfterRepeat .ordinaryWithReserve .hasValidBid (some 3) = .notTriggered := by decide

end CnLaw.Semantics.OnlineAuctionPrice
