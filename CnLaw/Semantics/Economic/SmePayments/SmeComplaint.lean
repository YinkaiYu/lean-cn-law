import Init

/-!
《保障中小企业款项支付条例》（国务院令第802号，2025年6月1日起施行）第24条、
第25条第1、2款。官方文本：https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml

仅核验经外部核定适用本版本的境内普通采购拖欠投诉。投诉主体、受理与转交部门的
权限和程序由外部核定。第36条第2款的军队采购及其他特别规定适用情形排除在外。
-/

namespace CnLaw.SmeComplaint

/-- 事由须经核定。特殊原因的认定及所批准延长是否适当，由外部核定。 -/
inductive ExtensionGround where
  | complex | otherSpecialReason
  deriving DecidableEq, Repr

inductive GroundEvidence where
  | absent | unverified | established (reason : ExtensionGround)
  deriving DecidableEq, Repr

/-- 延期证据。负责人批准记为已证实、已证实未批准或待核；批准日数为相对
30日基础期限的额外自然日数，空值表示日数待核。 -/
structure Extension where
  ground : GroundEvidence
  headApproved : Option Bool
  approvedExtraDays : Option Nat
  deriving DecidableEq, Repr

inductive ExtensionAssessment where
  | ordinary
  | groundUnverified | approvalUnverified | approvedDurationUnverified
  | invalidDuration (extra : Nat)
  | extended (extra : Nat)
  deriving DecidableEq, Repr

/-- 空记录表示已核定无延期。已确定缺少事由或未批准时，适用基础期限。
其余关键事实待核或批准日数异常时，待查明适用期限。 -/
def assessExtension : Option Extension → ExtensionAssessment
  | none => .ordinary
  | some e =>
    if e.ground = .absent ∨ e.headApproved = some false then .ordinary
    else if e.ground = .unverified then .groundUnverified
    else if e.headApproved = none then .approvalUnverified
    else match e.approvedExtraDays with
      | none => .approvedDurationUnverified
      | some extra => if 0 < extra ∧ extra ≤ 60 then .extended extra else .invalidDuration extra

def ExtensionAssessment.nominalDays : ExtensionAssessment → Option Nat
  | .ordinary => some 30
  | .extended extra => some (30 + extra)
  | _ => none

def handlingLimit (extension : Option Extension) : Option Nat :=
  (assessExtension extension).nominalDays

/-- 两个核定日历接口均返回相对各自起算日的到期自然日序位，起算日为0。
转交接口从正式受理日出发，使用核定工作日历定位第指定个工作日及顺延后的末日。
处理接口从处理部门实际收件日出发，按指定自然日数适用核定的顺延事实。
处理末日超过第90日时交复核。无顺延时返回原日数，缺乏日历或顺延事实时返回 `none`。 -/
structure Calendar where
  fromAcceptanceInWorkingDays : Nat → Option Nat
  fromReceiptInCalendarDays : Nat → Option Nat

/-- 拒绝逆向顺延及少于工作日数的自然日期限。此校验不替代日历核定。 -/
def effectiveLimit (calendar : Nat → Option Nat) (nominal : Nat) : Option Nat := do
  let effective ← calendar nominal
  if nominal ≤ effective then some effective else none

/-- 第25条第2款的处理期限上限。外部日历与上限冲突时，保留期限待核。 -/
def handlingEffectiveLimit (calendar : Nat → Option Nat) (nominal : Nat) : Option Nat := do
  let effective ← effectiveLimit calendar nominal
  if effective ≤ 90 then some effective else none

theorem handling_effective_limit_iff (calendar : Nat → Option Nat) (nominal due : Nat) :
    handlingEffectiveLimit calendar nominal = some due ↔
      effectiveLimit calendar nominal = some due ∧ due ≤ 90 := by
  cases h : effectiveLimit calendar nominal with
  | none => simp [handlingEffectiveLimit, h]
  | some day => by_cases cap : day ≤ 90 <;> simp [handlingEffectiveLimit, h, cap] <;> grind

/-- 日期是相对本环节起算日的、经核定的自然日序位。
`ongoing` 表示截至查核日确定尚未发生，`unverified` 表示证据不足。 -/
inductive EventEvidence where
  | ongoing (observationDay : Nat)
  | occurred (eventDay : Nat)
  | unverified
  deriving DecidableEq, Repr

inductive Timing where
  | notStarted | triggerUnverified | calendarUnverified | eventUnverified | extensionUnresolved
  | pending | overdue | timely | late
  deriving DecidableEq, Repr

def assessEvent (deadline : Option Nat) (event : EventEvidence) : Timing :=
  match event, deadline with
  | .unverified, _ => .eventUnverified
  | _, none => .calendarUnverified
  | .ongoing day, some due => if day ≤ due then .pending else .overdue
  | .occurred day, some due => if day ≤ due then .timely else .late

inductive Transfer where
  | beforeFormalAcceptance
  | acceptanceUnverified
  | accepted (forwarding : EventEvidence)

def assessTransfer (calendar : Calendar) : Transfer → Timing
  | .beforeFormalAcceptance => .notStarted
  | .acceptanceUnverified => .triggerUnverified
  | .accepted forwarding =>
    assessEvent (effectiveLimit calendar.fromAcceptanceInWorkingDays 10) forwarding

/-- 处理部门收到投诉材料后分别核验结果形成、书面反馈投诉人、反馈受理部门。
投诉人只收到口头反馈时，书面反馈仍未发生。对受理部门的反馈不加设书面条件。
各项时间状态用于与办理期限对照，处罚与责任由相应规定另行判断。 -/
structure HandlingEvidence where
  resultFormed : EventEvidence
  complainantWrittenFeedback : EventEvidence
  acceptingDepartmentFeedback : EventEvidence
  deriving DecidableEq, Repr

inductive Handling where
  | beforeReceipt
  | receiptUnverified
  | received (extension : Option Extension) (events : HandlingEvidence)

structure EventAssessment where
  evidence : EventEvidence
  timing : Timing
  deriving DecidableEq, Repr

inductive HandlingAssessment where
  | beforeReceipt
  | receiptUnverified
  | inconsistentEvidence (events : HandlingEvidence)
  | received (extension : ExtensionAssessment) (effectiveDays : Option Nat)
      (resultFormed complainantWrittenFeedback acceptingDepartmentFeedback : EventAssessment)
  deriving DecidableEq, Repr

/-- 反馈须针对同一处理结果。已确认尚未形成的截止日按该日结束时核对。 -/
def feedbackConflict : EventEvidence → EventEvidence → Bool
  | .occurred formed, .occurred sent => decide (sent < formed)
  | .ongoing throughDay, .occurred sent => decide (sent ≤ throughDay)
  | _, _ => false

def HandlingEvidence.conflicts (e : HandlingEvidence) : Bool :=
  feedbackConflict e.resultFormed e.complainantWrittenFeedback ||
    feedbackConflict e.resultFormed e.acceptingDepartmentFeedback

def assessHandling (calendar : Calendar) : Handling → HandlingAssessment
  | .beforeReceipt => .beforeReceipt
  | .receiptUnverified => .receiptUnverified
  | .received extension events =>
    if events.conflicts then .inconsistentEvidence events else
    let extensionStatus := assessExtension extension
    let nominal := extensionStatus.nominalDays
    let effective := nominal.bind (handlingEffectiveLimit calendar.fromReceiptInCalendarDays)
    let assessEvidence (event : EventEvidence) : EventAssessment :=
      ⟨event, if nominal.isNone then .extensionUnresolved else assessEvent effective event⟩
    .received extensionStatus effective (assessEvidence events.resultFormed)
      (assessEvidence events.complainantWrittenFeedback) (assessEvidence events.acceptingDepartmentFeedback)

def assess (calendar : Calendar) (transfer : Transfer) (handling : Handling) :
    Timing × HandlingAssessment :=
  (assessTransfer calendar transfer, assessHandling calendar handling)

theorem extension_approved_iff (e : Extension) (extra : Nat) :
    assessExtension (some e) = .extended extra ↔
      (∃ ground, e.ground = .established ground) ∧ e.headApproved = some true ∧
        e.approvedExtraDays = some extra ∧ 0 < extra ∧ 30 + extra ≤ 90 := by
  have cap : ∀ n : Nat, n ≤ 60 ↔ 30 + n ≤ 90 := by intro n; omega
  obtain ⟨ground, approval, days⟩ := e
  cases ground with
  | absent => simp [assessExtension]
  | unverified =>
    simp [assessExtension]
    split <;> simp
  | established ground =>
    cases approval with
    | none => simp [assessExtension]
    | some approved =>
      cases approved <;> cases days <;> simp [assessExtension, cap]
      rename_i approvedDays
      by_cases valid : 0 < approvedDays ∧ 30 + approvedDays ≤ 90
      · simp [valid]
        rintro rfl
        exact valid
      · simp [valid]
        rintro rfl
        omega

theorem ordinary_when_extension_excluded (e : Extension)
    (h : e.ground = .absent ∨ e.headApproved = some false) :
    assessExtension (some e) = .ordinary ∧ handlingLimit (some e) = some 30 := by
  simp [handlingLimit, assessExtension, h, ExtensionAssessment.nominalDays]

theorem unverified_extension_facts (ground : ExtensionGround) (days : Option Nat) :
    assessExtension (some ⟨.unverified, some true, days⟩) = .groundUnverified ∧
    assessExtension (some ⟨.established ground, none, days⟩) = .approvalUnverified ∧
    assessExtension (some ⟨.established ground, some true, none⟩) =
      .approvedDurationUnverified := ⟨rfl, rfl, rfl⟩

theorem invalid_duration_iff (ground : ExtensionGround) (extra : Nat) :
    assessExtension (some ⟨.established ground, some true, some extra⟩) =
      .invalidDuration extra ↔ extra = 0 ∨ 90 < 30 + extra := by
  simp [assessExtension]
  omega

theorem approved_handling_limit (e : Extension) (extra : Nat)
    (approved : assessExtension (some e) = .extended extra) :
    handlingLimit (some e) = some (30 + extra) := by
  simp [handlingLimit, approved, ExtensionAssessment.nominalDays]

theorem handling_limit_bounds (extension : Option Extension) (days : Nat)
    (h : handlingLimit extension = some days) : 30 ≤ days ∧ days ≤ 90 := by
  cases extension with
  | none =>
    simp [handlingLimit, assessExtension, ExtensionAssessment.nominalDays] at h
    omega
  | some e =>
    cases status : assessExtension (some e) <;>
      simp [handlingLimit, status, ExtensionAssessment.nominalDays] at h
    · omega
    · rename_i extra
      have valid := (extension_approved_iff e extra).mp status
      omega

theorem effective_limit_iff (calendar : Nat → Option Nat) (nominal effective : Nat) :
    effectiveLimit calendar nominal = some effective ↔
      calendar nominal = some effective ∧ nominal ≤ effective := by
  cases h : calendar nominal with
  | none => simp [effectiveLimit, h]
  | some day =>
    by_cases ordered : nominal ≤ day
    · simp [effectiveLimit, h, ordered]
      intro eq
      simpa [eq] using ordered
    · simp [effectiveLimit, h, ordered]
      intro eq
      simpa [eq] using ordered

theorem effective_limit_unverified_iff (calendar : Nat → Option Nat) (nominal : Nat) :
    effectiveLimit calendar nominal = none ↔
      calendar nominal = none ∨ ∃ day, calendar nominal = some day ∧ day < nominal := by
  cases h : calendar nominal <;> simp [effectiveLimit, h]

theorem event_boundary (due : Nat) :
    assessEvent (some due) (.occurred due) = .timely ∧
    assessEvent (some due) (.occurred (due + 1)) = .late ∧
    assessEvent (some due) (.ongoing due) = .pending ∧
    assessEvent (some due) (.ongoing (due + 1)) = .overdue := by
  simp [assessEvent]

theorem dated_event_iff (due day : Nat) :
    (assessEvent (some due) (.occurred day) = .timely ↔ day ≤ due) ∧
    (assessEvent (some due) (.occurred day) = .late ↔ due < day) ∧
    (assessEvent (some due) (.ongoing day) = .pending ↔ day ≤ due) ∧
    (assessEvent (some due) (.ongoing day) = .overdue ↔ due < day) := by
  simp [assessEvent]

theorem transfer_timely_iff (calendar : Calendar) (day : Nat) :
    assessTransfer calendar (.accepted (.occurred day)) = .timely ↔
      ∃ due, calendar.fromAcceptanceInWorkingDays 10 = some due ∧ 10 ≤ due ∧ day ≤ due := by
  cases h : effectiveLimit calendar.fromAcceptanceInWorkingDays 10 with
  | none =>
    simp [assessTransfer, assessEvent, h]
    intro due hc hNominal
    have found := (effective_limit_iff calendar.fromAcceptanceInWorkingDays 10 due).mpr ⟨hc, hNominal⟩
    simp [h] at found
  | some due =>
    have found := (effective_limit_iff calendar.fromAcceptanceInWorkingDays 10 due).mp h
    simp [assessTransfer, assessEvent, h, found.1, found.2]

theorem handling_before_receipt (calendar : Calendar) (transfer : Transfer) :
    (assess calendar transfer .beforeReceipt).2 = .beforeReceipt ∧
    (assess calendar transfer .receiptUnverified).2 = .receiptUnverified := ⟨rfl, rfl⟩

theorem handling_independent_of_transfer (calendar : Calendar) (first second : Transfer)
    (handling : Handling) :
    (assess calendar first handling).2 = (assess calendar second handling).2 := rfl

theorem inconsistent_iff (calendar : Calendar) (extension : Option Extension)
    (events : HandlingEvidence) :
    assessHandling calendar (.received extension events) = .inconsistentEvidence events ↔
      feedbackConflict events.resultFormed events.complainantWrittenFeedback = true ∨
      feedbackConflict events.resultFormed events.acceptingDepartmentFeedback = true := by
  cases h : feedbackConflict events.resultFormed events.complainantWrittenFeedback <;>
    simp [assessHandling, HandlingEvidence.conflicts, h]

theorem received_assessment (calendar : Calendar) (extension : Option Extension)
    (events : HandlingEvidence) (nominal due : Nat)
    (consistent : events.conflicts = false)
    (hNominal : handlingLimit extension = some nominal)
    (hDue : calendar.fromReceiptInCalendarDays nominal = some due)
    (hOrder : nominal ≤ due) (hCap : due ≤ 90) :
    assessHandling calendar (.received extension events) =
      .received (assessExtension extension) (some due)
        ⟨events.resultFormed, assessEvent (some due) events.resultFormed⟩
        ⟨events.complainantWrittenFeedback, assessEvent (some due) events.complainantWrittenFeedback⟩
        ⟨events.acceptingDepartmentFeedback, assessEvent (some due) events.acceptingDepartmentFeedback⟩ := by
  have effective := (effective_limit_iff calendar.fromReceiptInCalendarDays nominal due).mpr ⟨hDue, hOrder⟩
  simp only [handlingLimit] at hNominal
  simp [assessHandling, consistent, hNominal, handlingEffectiveLimit, effective, hCap]

theorem unresolved_extension (calendar : Calendar) (extension : Option Extension)
    (events : HandlingEvidence) (consistent : events.conflicts = false)
    (h : handlingLimit extension = none) :
    assessHandling calendar (.received extension events) =
      .received (assessExtension extension) none
        ⟨events.resultFormed, .extensionUnresolved⟩
        ⟨events.complainantWrittenFeedback, .extensionUnresolved⟩
        ⟨events.acceptingDepartmentFeedback, .extensionUnresolved⟩ := by
  simp only [handlingLimit] at h
  simp [assessHandling, consistent, h]

private def ordinaryCalendar : Calendar := ⟨some, some⟩

private def datedResult (day : Nat) : HandlingEvidence :=
  ⟨.occurred day, .unverified, .ongoing day⟩

example :
    assessTransfer ordinaryCalendar (.accepted (.occurred 10)) = .timely ∧
    assessTransfer ordinaryCalendar (.accepted (.occurred 11)) = .late := by decide

example :
    assessHandling ordinaryCalendar (.received none (datedResult 30)) =
      .received .ordinary (some 30) ⟨.occurred 30, .timely⟩ ⟨.unverified, .eventUnverified⟩
        ⟨.ongoing 30, .pending⟩ ∧
    assessHandling ordinaryCalendar (.received none (datedResult 31)) =
      .received .ordinary (some 30) ⟨.occurred 31, .late⟩ ⟨.unverified, .eventUnverified⟩
        ⟨.ongoing 31, .overdue⟩ := by decide

example :
    let approved := some ⟨.established .complex, some true, some 60⟩
    assessHandling ordinaryCalendar (.received approved (datedResult 90)) =
      .received (.extended 60) (some 90) ⟨.occurred 90, .timely⟩ ⟨.unverified, .eventUnverified⟩
        ⟨.ongoing 90, .pending⟩ ∧
    assessHandling ordinaryCalendar (.received approved (datedResult 91)) =
      .received (.extended 60) (some 90) ⟨.occurred 91, .late⟩ ⟨.unverified, .eventUnverified⟩
        ⟨.ongoing 91, .overdue⟩ := by decide

example :
    assessHandling ordinaryCalendar (.received (some ⟨.established .complex, some false, some 60⟩) (datedResult 31)) =
      .received .ordinary (some 30) ⟨.occurred 31, .late⟩ ⟨.unverified, .eventUnverified⟩
        ⟨.ongoing 31, .overdue⟩ ∧
    assess ordinaryCalendar (.accepted (.occurred 10)) .beforeReceipt = (.timely, .beforeReceipt) ∧
    assessExtension (some ⟨.established .otherSpecialReason, some true, some 61⟩) = .invalidDuration 61 := by decide

example :
    let adjusted : Calendar := ⟨fun _ => some 14, fun d => some (d + 2)⟩
    assessTransfer adjusted (.accepted (.occurred 14)) = .timely ∧
    assessTransfer adjusted (.accepted (.occurred 15)) = .late ∧
    assessHandling adjusted (.received none (datedResult 32)) =
      .received .ordinary (some 32) ⟨.occurred 32, .timely⟩ ⟨.unverified, .eventUnverified⟩
        ⟨.ongoing 32, .pending⟩ ∧
    assessHandling ⟨some, fun _ => some 29⟩ (.received none (datedResult 32)) =
      .received .ordinary none ⟨.occurred 32, .calendarUnverified⟩ ⟨.unverified, .eventUnverified⟩
        ⟨.ongoing 32, .calendarUnverified⟩ := by decide

example :
    assessHandling ordinaryCalendar
        (.received (some ⟨.established .complex, none, some 60⟩) (datedResult 31)) =
      .received .approvalUnverified none ⟨.occurred 31, .extensionUnresolved⟩
        ⟨.unverified, .extensionUnresolved⟩ ⟨.ongoing 31, .extensionUnresolved⟩ ∧
    assessExtension (some ⟨.established .complex, some true, none⟩) = .approvedDurationUnverified := by
  decide

example :
    let approved := some ⟨.established .otherSpecialReason, some true, some 15⟩
    let events : HandlingEvidence := ⟨.occurred 44, .ongoing 46, .occurred 45⟩
    assess ordinaryCalendar (.accepted (.occurred 11)) (.received approved events) =
      (.late, .received (.extended 15) (some 45) ⟨.occurred 44, .timely⟩
        ⟨.ongoing 46, .overdue⟩ ⟨.occurred 45, .timely⟩) ∧
    assess ordinaryCalendar .beforeFormalAcceptance .beforeReceipt = (.notStarted, .beforeReceipt) := by
  decide

example :
    let a : HandlingEvidence := ⟨.occurred 31, .occurred 29, .unverified⟩
    let b : HandlingEvidence := ⟨.ongoing 31, .unverified, .occurred 29⟩
    assessHandling ordinaryCalendar (.received none a) = .inconsistentEvidence a ∧
    assessHandling ordinaryCalendar (.received none b) = .inconsistentEvidence b ∧
    feedbackConflict (.occurred 30) (.occurred 30) = false := by decide

example :
    let approved := some ⟨.established .complex, some true, some 60⟩
    let events : HandlingEvidence := ⟨.occurred 91, .occurred 91, .occurred 91⟩
    assessHandling ⟨some, fun _ => some 91⟩ (.received approved events) =
      .received (.extended 60) none ⟨.occurred 91, .calendarUnverified⟩
        ⟨.occurred 91, .calendarUnverified⟩ ⟨.occurred 91, .calendarUnverified⟩ := by decide

end CnLaw.SmeComplaint
