import CnLaw.Kernel.Basic

/-!
《票据法》（2004 年 8 月 28 日修正）第 41、42 条及第 89–91 条。
适用范围、票据要件、实际行为和日历事实由外部核定。日序采用同一基准的公历日序数，
起算当天不计入期间。日历核定给出末日顺延的天数，零表示核定无需顺延。
-/

namespace CnLaw.Semantics.BillDates

inductive Scope where
  | ordinaryDomesticPaper | pending | outsideModel
  deriving Repr, DecidableEq

inductive DayTiming where
  | startPending | beforeStart | calendarPending | timely | late
  deriving Repr, DecidableEq

/-- `none` 表示起算日或末日顺延事实待核。 -/
def periodEnd (start : Option Nat) (days : Nat) (extension : Option Nat) : Option Nat := do
  let first ← start
  let extra ← extension
  pure (first + days + extra)

def dayTiming (start : Option Nat) (days : Nat) (extension : Option Nat) (day : Nat) : DayTiming :=
  match start with
  | none => .startPending
  | some first =>
    if day < first then .beforeStart
    else match periodEnd start days extension with
      | none => .calendarPending
      | some last => if day ≤ last then .timely else .late

theorem dayTiming_exact (first days extra day : Nat) :
    (dayTiming (some first) days (some extra) day = .beforeStart ↔ day < first) ∧
    (dayTiming (some first) days (some extra) day = .timely ↔
      first ≤ day ∧ day ≤ first + days + extra) ∧
    (dayTiming (some first) days (some extra) day = .late ↔ first + days + extra < day) := by
  by_cases early : day < first
  · have within : day ≤ first + days + extra := by omega
    simp [dayTiming, early, within, Nat.not_le.mpr early, Nat.not_lt.mpr within]
  · by_cases within : day ≤ first + days + extra
    · simp [dayTiming, periodEnd, early, within, Nat.le_of_not_gt early]
    · simp [dayTiming, periodEnd, early, within, Nat.lt_of_not_ge within]

theorem dayTiming_missing (first days day : Nat) (extension : Option Nat) :
    dayTiming none days extension day = .startPending ∧
    (dayTiming (some first) days none day = .beforeStart ↔ day < first) ∧
    (dayTiming (some first) days none day = .calendarPending ↔ first ≤ day) := by
  by_cases early : day < first
  · simp [dayTiming, early, Nat.not_le.mpr early]
  · simp [dayTiming, periodEnd, early, Nat.le_of_not_gt early]

structure Bill where
  scope : Scope
  received : Option Nat
  extension : Option Nat
  deriving Repr

inductive AcceptanceNotation where
  | pending | omitted | recorded (day : Nat)
  deriving Repr, DecidableEq

/-- 答复日是外部核定的事件日。`pending` 可带已知答复日，此时答复的性质仍待核。
    `accepted` 要求除承兑日期外的承兑要件已经核实。 -/
inductive BillReply where
  | noReply
  | pending (day : Option Nat)
  | refused (day : Option Nat)
  | accepted (day : Option Nat) (printedDate : AcceptanceNotation)
  deriving Repr, DecidableEq

inductive ReplyTiming where
  | outsideModel | scopePending | noReply | replyDatePending | dated (timing : DayTiming)
  deriving Repr, DecidableEq

private def datedReply (bill : Bill) (day : Option Nat) : ReplyTiming :=
  match day with
  | none => .replyDatePending
  | some actual => .dated (dayTiming bill.received 3 bill.extension actual)

/-- 第 41 条第 1 款。仅比较实际答复日期与提示承兑的期间。 -/
def replyTiming (bill : Bill) (reply : BillReply) : ReplyTiming :=
  match bill.scope with
  | .outsideModel => .outsideModel
  | .pending => .scopePending
  | .ordinaryDomesticPaper =>
    match reply with
    | .noReply => .noReply
    | .pending day | .refused day | .accepted day _ => datedReply bill day

inductive AcceptanceDate where
  | outsideModel | scopePending | noAcceptance | acceptancePending | notationPending
  | receiptPending | calendarPending | invalidChronology | recorded (day : Nat) | statutory (day : Nat)
  deriving Repr, DecidableEq

/-- 第 42 条第 2 款。经核实已经承兑且漏记日期时，取核定期限末日。
    明载日期照录。实际答复是否及时由 `replyTiming` 单独核验。 -/
def acceptanceDate (bill : Bill) (reply : BillReply) : AcceptanceDate :=
  match bill.scope with
  | .outsideModel => .outsideModel
  | .pending => .scopePending
  | .ordinaryDomesticPaper =>
    match reply with
    | .noReply | .refused _ => .noAcceptance
    | .pending _ => .acceptancePending
    | .accepted _ .pending => .notationPending
    | .accepted _ (.recorded day) => .recorded day
    | .accepted actual .omitted =>
      match bill.received with
      | none => .receiptPending
      | some first =>
        if actual.any (· < first) then .invalidChronology
        else match periodEnd bill.received 3 bill.extension with
          | none => .calendarPending
          | some last => .statutory last

theorem bill_scope (received extension : Option Nat) (reply : BillReply) :
    replyTiming ⟨.outsideModel, received, extension⟩ reply = .outsideModel ∧
    acceptanceDate ⟨.outsideModel, received, extension⟩ reply = .outsideModel ∧
    replyTiming ⟨.pending, received, extension⟩ reply = .scopePending ∧
    acceptanceDate ⟨.pending, received, extension⟩ reply = .scopePending := by
  simp [replyTiming, acceptanceDate]

theorem bill_reply_day (received extension : Option Nat) (day : Nat) (printedDate : AcceptanceNotation) :
    replyTiming ⟨.ordinaryDomesticPaper, received, extension⟩ (.accepted (some day) printedDate) =
      .dated (dayTiming received 3 extension day) ∧
    replyTiming ⟨.ordinaryDomesticPaper, received, extension⟩ (.refused (some day)) =
      .dated (dayTiming received 3 extension day) ∧
    replyTiming ⟨.ordinaryDomesticPaper, received, extension⟩ (.pending (some day)) =
      .dated (dayTiming received 3 extension day) := by
  simp [replyTiming, datedReply]

theorem bill_reply_missing (received extension : Option Nat) (printedDate : AcceptanceNotation) :
    replyTiming ⟨.ordinaryDomesticPaper, received, extension⟩ .noReply = .noReply ∧
    replyTiming ⟨.ordinaryDomesticPaper, received, extension⟩ (.accepted none printedDate) =
      .replyDatePending ∧
    replyTiming ⟨.ordinaryDomesticPaper, received, extension⟩ (.refused none) = .replyDatePending ∧
    replyTiming ⟨.ordinaryDomesticPaper, received, extension⟩ (.pending none) = .replyDatePending := by
  simp [replyTiming, datedReply]

theorem bill_reply_boundary (received extra : Nat) (printedDate : AcceptanceNotation) :
    let bill : Bill := ⟨.ordinaryDomesticPaper, some received, some extra⟩
    replyTiming bill (.accepted (some (received + 3 + extra)) printedDate) = .dated .timely ∧
    replyTiming bill (.accepted (some (received + 3 + extra + 1)) printedDate) = .dated .late := by
  have atEnd := (dayTiming_exact received 3 extra (received + 3 + extra)).2.1.mpr
    ⟨by omega, Nat.le_refl _⟩
  have afterEnd := (dayTiming_exact received 3 extra (received + 3 + extra + 1)).2.2.mpr (by omega)
  simp [replyTiming, datedReply, atEnd, afterEnd]

theorem bill_acceptance_not_inferred (received extension actual : Option Nat) :
    let bill : Bill := ⟨.ordinaryDomesticPaper, received, extension⟩
    acceptanceDate bill .noReply = .noAcceptance ∧
    acceptanceDate bill (.refused actual) = .noAcceptance ∧
    acceptanceDate bill (.pending actual) = .acceptancePending ∧
    acceptanceDate bill (.accepted actual .pending) = .notationPending := by
  simp [acceptanceDate]

theorem bill_recorded_preserved (received extension actual : Option Nat) (recorded : Nat) :
    acceptanceDate ⟨.ordinaryDomesticPaper, received, extension⟩
      (.accepted actual (.recorded recorded)) = .recorded recorded := by
  rfl

theorem bill_omission_verified (received extra : Nat) (actual : Option Nat) (day : Nat) :
    acceptanceDate ⟨.ordinaryDomesticPaper, some received, some extra⟩ (.accepted actual .omitted) =
      .statutory day ↔
    (∀ observed, actual = some observed → received ≤ observed) ∧ day = received + 3 + extra := by
  cases actual with
  | none => simp [acceptanceDate, periodEnd, eq_comm]
  | some observed =>
    by_cases early : observed < received
    · simp [acceptanceDate, early, Nat.not_le.mpr early]
    · simp [acceptanceDate, periodEnd, early, Nat.le_of_not_gt early, eq_comm]

theorem bill_omission_missing (received : Nat) (extension actual : Option Nat) :
    acceptanceDate ⟨.ordinaryDomesticPaper, none, extension⟩ (.accepted actual .omitted) =
      .receiptPending ∧
    (acceptanceDate ⟨.ordinaryDomesticPaper, some received, none⟩ (.accepted actual .omitted) =
      .calendarPending ↔ ∀ observed, actual = some observed → received ≤ observed) := by
  cases actual with
  | none => simp [acceptanceDate, periodEnd]
  | some observed =>
    by_cases early : observed < received
    · simp [acceptanceDate, early, Nat.not_le.mpr early]
    · simp [acceptanceDate, periodEnd, early, Nat.le_of_not_gt early]

theorem bill_omission_before_receipt (received actual : Nat) (extension : Option Nat)
    (early : actual < received) :
    acceptanceDate ⟨.ordinaryDomesticPaper, some received, extension⟩ (.accepted (some actual) .omitted) =
      .invalidChronology := by
  simp [acceptanceDate, early]

inductive CheckPlace where
  | samePlace | differentPlace | pending
  deriving Repr, DecidableEq

structure Check where
  scope : Scope
  place : CheckPlace
  issued : Option Nat
  extension : Option Nat
  additionalPaymentDate : Option Nat
  deriving Repr

inductive CheckMaturity where
  | outsideModel | scopePending | onSight (additionalDateIneffective : Bool)
  deriving Repr, DecidableEq

/-- 第 90 条。见票即付。另载付款日存在时，该日期记载无效。 -/
def checkMaturity (check : Check) : CheckMaturity :=
  match check.scope with
  | .outsideModel => .outsideModel
  | .pending => .scopePending
  | .ordinaryDomesticPaper => .onSight check.additionalPaymentDate.isSome

inductive CheckTiming where
  | outsideModel | scopePending | placePending | differentPlace | presentationPending
  | dated (timing : DayTiming)
  deriving Repr, DecidableEq

/-- 第 91 条第 1 款。另载付款日不参与计算。异地提示另行分流。 -/
def checkTiming (check : Check) (presentation : Option Nat) : CheckTiming :=
  match check.scope with
  | .outsideModel => .outsideModel
  | .pending => .scopePending
  | .ordinaryDomesticPaper =>
    match check.place with
    | .pending => .placePending
    | .differentPlace => .differentPlace
    | .samePlace =>
      match presentation with
      | none => .presentationPending
      | some day => .dated (dayTiming check.issued 10 check.extension day)

inductive CheckPaymentFacts where
  | pending | sufficientAndClear | insufficientOrObstructed
  deriving Repr, DecidableEq

inductive CheckPayment where
  | timingUnresolved (timing : CheckTiming)
  | factsPending | conditionsUnmet | payFullOnPresentation | mayRefuse
  deriving Repr, DecidableEq

/-- 第 89 条第 2 款及第 91 条第 2 款。逾期可拒付，实际付款结果另行输入。 -/
def checkPayment (check : Check) (presentation : Option Nat) (facts : CheckPaymentFacts) : CheckPayment :=
  match checkTiming check presentation with
  | .dated .timely =>
    match facts with
    | .pending => .factsPending
    | .insufficientOrObstructed => .conditionsUnmet
    | .sufficientAndClear => .payFullOnPresentation
  | .dated .late => .mayRefuse
  | timing => .timingUnresolved timing

inductive CheckOutcome where
  | pending | paid | refused
  deriving Repr, DecidableEq

inductive CheckIssuerAfterLatePresentation where
  | noLateFinding (timing : CheckTiming) | outcomePending | paid | stillLiable
  deriving Repr, DecidableEq

/-- 第 91 条第 2 款所定逾期且实际拒付后的出票人票据责任。
    第 89 条第 1 款所定一般担保责任及其他责任事由另行核验。 -/
def checkIssuer (check : Check) (presentation : Option Nat) (outcome : CheckOutcome) :
    CheckIssuerAfterLatePresentation :=
  match checkTiming check presentation with
  | .dated .late =>
    match outcome with
    | .pending => .outcomePending
    | .paid => .paid
    | .refused => .stillLiable
  | timing => .noLateFinding timing

theorem check_scope (place : CheckPlace) (issued extension written presentation : Option Nat) :
    checkMaturity ⟨.outsideModel, place, issued, extension, written⟩ = .outsideModel ∧
    checkMaturity ⟨.pending, place, issued, extension, written⟩ = .scopePending ∧
    checkTiming ⟨.outsideModel, place, issued, extension, written⟩ presentation = .outsideModel ∧
    checkTiming ⟨.pending, place, issued, extension, written⟩ presentation = .scopePending := by
  simp [checkMaturity, checkTiming]

theorem check_place (issued extension written presentation : Option Nat) :
    checkTiming ⟨.ordinaryDomesticPaper, .differentPlace, issued, extension, written⟩ presentation =
      .differentPlace ∧
    checkTiming ⟨.ordinaryDomesticPaper, .pending, issued, extension, written⟩ presentation =
      .placePending := by
  simp [checkTiming]

theorem check_on_sight (place : CheckPlace) (issued extension : Option Nat) (written : Nat) :
    checkMaturity ⟨.ordinaryDomesticPaper, place, issued, extension, none⟩ = .onSight false ∧
    checkMaturity ⟨.ordinaryDomesticPaper, place, issued, extension, some written⟩ = .onSight true := by
  simp [checkMaturity]

theorem check_additional_date_irrelevant (check : Check) (written presentation : Option Nat)
    (facts : CheckPaymentFacts) (outcome : CheckOutcome) :
    let updated := { check with additionalPaymentDate := written }
    checkTiming updated presentation = checkTiming check presentation ∧
    checkPayment updated presentation facts = checkPayment check presentation facts ∧
    checkIssuer updated presentation outcome = checkIssuer check presentation outcome := by
  cases check
  simp [checkTiming, checkPayment, checkIssuer]

theorem check_timing (issued extension written : Option Nat) (day : Nat) :
    let check : Check := ⟨.ordinaryDomesticPaper, .samePlace, issued, extension, written⟩
    checkTiming check none = .presentationPending ∧
    checkTiming check (some day) = .dated (dayTiming issued 10 extension day) := by
  simp [checkTiming]

theorem check_timely_payment (check : Check) (presentation : Option Nat)
    (timely : checkTiming check presentation = .dated .timely) :
    checkPayment check presentation .sufficientAndClear = .payFullOnPresentation ∧
    checkPayment check presentation .pending = .factsPending ∧
    checkPayment check presentation .insufficientOrObstructed = .conditionsUnmet := by
  simp [checkPayment, timely]

theorem check_late_results (check : Check) (presentation : Option Nat) (facts : CheckPaymentFacts)
    (late : checkTiming check presentation = .dated .late) :
    checkPayment check presentation facts = .mayRefuse ∧
    checkIssuer check presentation .pending = .outcomePending ∧
    checkIssuer check presentation .paid = .paid ∧
    checkIssuer check presentation .refused = .stillLiable := by
  simp [checkPayment, checkIssuer, late]

theorem check_issuer_late_refusal_iff (check : Check) (presentation : Option Nat) (outcome : CheckOutcome) :
    checkIssuer check presentation outcome = .stillLiable ↔
      checkTiming check presentation = .dated .late ∧ outcome = .refused := by
  cases h : checkTiming check presentation with
  | dated timing => cases timing <;> cases outcome <;> simp [checkIssuer, h]
  | _ => simp [checkIssuer, h]

theorem check_payment_trigger (check : Check) (presentation : Option Nat) (facts : CheckPaymentFacts) :
    (checkPayment check presentation facts = .payFullOnPresentation ↔
      checkTiming check presentation = .dated .timely ∧ facts = .sufficientAndClear) ∧
    (checkPayment check presentation facts = .mayRefuse ↔ checkTiming check presentation = .dated .late) := by
  cases h : checkTiming check presentation with
  | dated timing => cases timing <;> cases facts <;> simp [checkPayment, h]
  | _ => simp [checkPayment, h]

theorem check_deadline_boundary (issued extra : Nat) (written : Option Nat) (facts : CheckPaymentFacts) :
    let check : Check := ⟨.ordinaryDomesticPaper, .samePlace, some issued, some extra, written⟩
    let last := issued + 10 + extra
    checkPayment check (some last) .sufficientAndClear = .payFullOnPresentation ∧
    checkPayment check (some (last + 1)) facts = .mayRefuse ∧
    checkIssuer check (some (last + 1)) .refused = .stillLiable ∧
    checkIssuer check (some (last + 1)) .paid = .paid := by
  have atEnd := (dayTiming_exact issued 10 extra (issued + 10 + extra)).2.1.mpr
    ⟨by omega, Nat.le_refl _⟩
  have afterEnd := (dayTiming_exact issued 10 extra (issued + 10 + extra + 1)).2.2.mpr (by omega)
  simp [checkPayment, checkIssuer, checkTiming, atEnd, afterEnd]

private def billExample : Bill := ⟨.ordinaryDomesticPaper, some 100, some 2⟩
private def checkExample : Check := ⟨.ordinaryDomesticPaper, .samePlace, some 200, some 1, some 240⟩

example : replyTiming billExample (.accepted (some 105) .omitted) = .dated .timely := by decide
example : replyTiming billExample (.refused (some 106)) = .dated .late := by decide
example : acceptanceDate billExample (.accepted (some 106) .omitted) = .statutory 105 := by decide
example : acceptanceDate billExample (.accepted (some 104) (.recorded 104)) = .recorded 104 := by decide
example : acceptanceDate billExample .noReply = .noAcceptance := by decide
example : acceptanceDate billExample (.refused (some 105)) = .noAcceptance := by decide
example : acceptanceDate billExample (.pending (some 105)) = .acceptancePending := by decide
example : acceptanceDate billExample (.accepted (some 99) .omitted) = .invalidChronology := by decide
example : checkMaturity checkExample = .onSight true := by decide
example : checkPayment checkExample (some 211) .sufficientAndClear = .payFullOnPresentation := by decide
example : checkPayment checkExample (some 212) .sufficientAndClear = .mayRefuse := by decide
example : checkIssuer checkExample (some 212) .refused = .stillLiable := by decide
example : checkIssuer checkExample (some 212) .paid = .paid := by decide
example : checkTiming { checkExample with place := .differentPlace } (some 211) = .differentPlace := by decide
example : checkTiming { checkExample with extension := none } (some 211) = .dated .calendarPending := by decide
example : checkTiming checkExample (some 199) = .dated .beforeStart := by decide

def demoOutput : IO Unit := do
  IO.println s!"Bill acceptance: day 105={repr (replyTiming billExample (.accepted (some 105) .omitted))}, day 106={repr (replyTiming billExample (.accepted (some 106) .omitted))}, omitted date={repr (acceptanceDate billExample (.accepted (some 106) .omitted))}"
  IO.println s!"Check: maturity={repr (checkMaturity checkExample)}, day 211={repr (checkPayment checkExample (some 211) .sufficientAndClear)}, day 212={repr (checkPayment checkExample (some 212) .sufficientAndClear)}, issuer after refusal={repr (checkIssuer checkExample (some 212) .refused)}"

end CnLaw.Semantics.BillDates
