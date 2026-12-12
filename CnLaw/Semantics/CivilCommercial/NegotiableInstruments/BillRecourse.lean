import CnLaw.Kernel.Basic

/-!
境内普通纸质汇票拒绝事由通知。票据法（2004 年修正）第 66、67、107 条，
最高人民法院关于审理票据纠纷案件若干问题的规定（2020 年修正）第 20 条。
通知路径、收件、内容、法定或约定地址、期间顺延及损失因果关系均须据外部证据核实。
日期为同一日历原点的连续日序，金额为整数分。范围及法源见 docs/legal-mapping.md。
-/
namespace CnLaw.Semantics.BillRecourse

inductive HolderPath where
  | immediatePredecessor | allBillDebtors
  deriving Repr, DecidableEq

/-- 逐手通知使用各通知人实际收件日。持票人选择同时通知时仍以收证日起算。 -/
inductive Trigger where
  | holder (path : HolderPath) (proofReceivedOn : Option Nat)
  | predecessor (noticeReceivedOn : Option Nat)
  deriving Repr, DecidableEq

def receiptDay : Trigger → Option Nat
  | .holder _ day | .predecessor day => day

/-- 由外部核定日历和顺延事实，extendedTo 给出核定末日。 -/
inductive Calendar where
  | pending | unextended | extendedTo (lastDay : Nat)
  deriving Repr, DecidableEq

inductive Deadline where
  | unresolved | invalid | ends (day : Nat)
  deriving Repr, DecidableEq

def deadline (trigger : Trigger) (calendar : Calendar) : Deadline :=
  match receiptDay trigger, calendar with
  | none, _ | _, .pending => .unresolved
  | some day, .unextended => .ends (day + 3)
  | some day, .extendedTo lastDay =>
      if day + 3 < lastDay then .ends lastDay else .invalid

/-- 其他地址不能直接适用第 66 条第 3 款，保留另行认定通知事实的空间。 -/
inductive Address where
  | statutory | agreed | other | unverified
  deriving Repr, DecidableEq

/-- independentlyVerified 表示已查明以信函以外的方式发出书面通知。 -/
inductive Dispatch where
  | independentlyVerified
  | posted (address : Address)
  deriving Repr, DecidableEq

/-- written 的日期为查明的发出日，posted 时为投寄邮戳记载之日。
    日期未查明时用 pending。article67 核对主要记载事项及退票说明。
    properTarget 按路径核对收件对象。同时通知路径须核实同时向各汇票债务人发出。
    noNoticeThrough 表示已查明截至该日始终没有符合要求的通知。 -/
inductive NoticeEvidence where
  | pending
  | noNoticeThrough (day : Nat)
  | written (sentOn : Nat) (receivedOn : Option Nat) (dispatch : Dispatch)
      (article67 properTarget : Option Bool)
  deriving Repr, DecidableEq

inductive Timing where
  | outsideScope | unresolved | invalid | deficient | timely | late
  deriving Repr, DecidableEq

/-- 第 66 条第 3 款仅对按法定或约定地址的期内交邮认定已经发出。
    票据纠纷司法解释第 20 条以投寄邮戳日核对信函是否逾期。 -/
private def checkDispatch (lastDay sentOn : Nat) : Dispatch → Timing
  | .independentlyVerified | .posted .statutory | .posted .agreed =>
      if sentOn ≤ lastDay then .timely else .late
  | .posted .other => .unresolved
  | .posted .unverified => .unresolved

/-- 时间顺序冲突与证据缺失分别返回。收到通知的时间只供下游通知人起算。 -/
def assessTiming (trigger : Trigger) (calendar : Calendar) (evidence : NoticeEvidence) : Timing :=
  match receiptDay trigger, deadline trigger calendar with
  | _, .invalid => .invalid
  | some start, .ends lastDay =>
    match evidence with
    | .pending => .unresolved
    | .noNoticeThrough day =>
      if day < start then .invalid else if lastDay < day then .late else .unresolved
    | .written sentOn receivedOn dispatch article67 properTarget =>
      if sentOn < start ∨ (∃ day, receivedOn = some day ∧ day < sentOn) then .invalid
      else if article67 = some false ∨ properTarget = some false then .deficient
      else if article67 = some true ∧ properTarget = some true then
        checkDispatch lastDay sentOn dispatch
      else .unresolved
  | _, _ => .unresolved

inductive Compensation where
  | unresolved | invalid | notDue | amount (cents : Nat)
  deriving Repr, DecidableEq

/-- 仅核算一名责任人因迟延给其前手或出票人造成的单笔损失。
    verifiedLoss 的 none 表示因果关系或金额待核，some 0 表示已核实无该损失。 -/
def compensation (face : Nat) (timing : Timing) (verifiedLoss : Option Nat) : Compensation :=
  if face = 0 then .invalid
  else
    match timing with
    | .invalid => .invalid
    | .timely => .notDue
    | .late =>
      match verifiedLoss with
      | none => .unresolved
      | some loss => .amount (min face loss)
    | _ => .unresolved

structure Assessment where
  timing : Timing
  recourse : Option Bool
  damages : Compensation
  deriving Repr, DecidableEq

/-- domesticPaper 表示已核查的适用范围。otherRecourse 仅反映另经核实的其他追索要件。 -/
def assess (domesticPaper otherRecourse : Option Bool) (trigger : Trigger) (calendar : Calendar)
    (evidence : NoticeEvidence) (face : Nat) (verifiedLoss : Option Nat) : Assessment :=
  match domesticPaper with
  | none => ⟨.unresolved, none, .unresolved⟩
  | some false => ⟨.outsideScope, none, .unresolved⟩
  | some true =>
    let timing := assessTiming trigger calendar evidence
    ⟨timing, otherRecourse, compensation face timing verifiedLoss⟩

theorem three_day_deadlines (proofReceived noticeReceived : Nat) :
    deadline (.holder .immediatePredecessor (some proofReceived)) .unextended =
      .ends (proofReceived + 3) ∧
    deadline (.holder .allBillDebtors (some proofReceived)) .unextended =
      .ends (proofReceived + 3) ∧
    deadline (.predecessor (some noticeReceived)) .unextended = .ends (noticeReceived + 3) := by
  exact ⟨rfl, rfl, rfl⟩

theorem extended_deadline (trigger : Trigger) (start lastDay : Nat)
    (received : receiptDay trigger = some start) :
    (deadline trigger (.extendedTo lastDay) = .ends lastDay ↔ start + 3 < lastDay) ∧
    (deadline trigger (.extendedTo lastDay) = .invalid ↔ lastDay ≤ start + 3) ∧
    (lastDay ≤ start + 3 → ∀ notice,
      assessTiming trigger (.extendedTo lastDay) notice = .invalid) := by
  refine ⟨by simp [deadline, received], by simp [deadline, received], ?_⟩
  intro invalid notice
  simp [assessTiming, deadline, received, Nat.not_lt.mpr invalid]

theorem missing_deadline (trigger : Trigger) (calendar : Calendar) (notice : NoticeEvidence)
    (missing : receiptDay trigger = none ∨ calendar = .pending) :
    deadline trigger calendar = .unresolved ∧ assessTiming trigger calendar notice = .unresolved := by
  rcases missing with missing | rfl
  · simp [assessTiming, deadline, missing]
  · cases h : receiptDay trigger <;> simp [assessTiming, deadline, h]

theorem assessed_scope (prerequisites : Option Bool) (trigger : Trigger) (calendar : Calendar)
    (notice : NoticeEvidence) (face : Nat) (loss : Option Nat) :
    assess none prerequisites trigger calendar notice face loss =
      ⟨.unresolved, none, .unresolved⟩ ∧
    assess (some false) prerequisites trigger calendar notice face loss =
      ⟨.outsideScope, none, .unresolved⟩ := by
  exact ⟨rfl, rfl⟩

theorem missing_notice (trigger : Trigger) (calendar : Calendar) (face : Nat) (loss : Option Nat)
    (start lastDay : Nat) (startKnown : receiptDay trigger = some start)
    (endKnown : deadline trigger calendar = .ends lastDay) (positive : 0 < face) :
    assess (some true) (some true) trigger calendar .pending face loss =
      ⟨.unresolved, some true, .unresolved⟩ := by
  simp [assess, assessTiming, startKnown, endKnown, compensation, Nat.ne_of_gt positive]

theorem dispatch_dates_invalid (trigger : Trigger) (calendar : Calendar) (start lastDay sentOn : Nat)
    (receivedOn : Option Nat) (dispatch : Dispatch) (contents target : Option Bool)
    (startKnown : receiptDay trigger = some start) (endKnown : deadline trigger calendar = .ends lastDay)
    (conflict : sentOn < start ∨ ∃ day, receivedOn = some day ∧ day < sentOn) :
    assessTiming trigger calendar (.written sentOn receivedOn dispatch contents target) =
      .invalid := by
  simp [assessTiming, startKnown, endKnown, conflict]

theorem unverified_notice (trigger : Trigger) (calendar : Calendar) (start lastDay sentOn : Nat)
    (receivedOn : Option Nat) (dispatch : Dispatch)
    (startKnown : receiptDay trigger = some start) (endKnown : deadline trigger calendar = .ends lastDay)
    (ordered : start ≤ sentOn) (arrivalOrdered : ∀ day, receivedOn = some day → sentOn ≤ day) :
    assessTiming trigger calendar (.written sentOn receivedOn dispatch none (some true)) =
      .unresolved ∧
    assessTiming trigger calendar (.written sentOn receivedOn dispatch (some true) none) =
      .unresolved ∧
    assessTiming trigger calendar (.written sentOn receivedOn dispatch (some false) (some true)) =
      .deficient ∧
    assessTiming trigger calendar (.written sentOn receivedOn dispatch (some true) (some false)) =
      .deficient := by
  have noConflict : ¬ ∃ day, receivedOn = some day ∧ day < sentOn := by
    rintro ⟨day, received, early⟩
    exact Nat.not_lt.mpr (arrivalOrdered day received) early
  simp [assessTiming, startKnown, endKnown, Nat.not_lt.mpr ordered, noConflict]

theorem independent_dispatch_boundary (trigger : Trigger) (calendar : Calendar) (start lastDay sentOn : Nat)
    (startKnown : receiptDay trigger = some start) (endKnown : deadline trigger calendar = .ends lastDay)
    (ordered : start ≤ sentOn) :
    (assessTiming trigger calendar (.written sentOn none .independentlyVerified (some true) (some true)) =
      .timely ↔ sentOn ≤ lastDay) ∧
    (assessTiming trigger calendar (.written sentOn none .independentlyVerified (some true) (some true)) =
      .late ↔ lastDay < sentOn) := by
  simp [assessTiming, startKnown, endKnown, Nat.not_lt.mpr ordered, checkDispatch]

theorem mail_timing_boundary (trigger : Trigger) (calendar : Calendar) (start lastDay sentOn : Nat)
    (receivedOn : Option Nat) (address : Address)
    (startKnown : receiptDay trigger = some start) (endKnown : deadline trigger calendar = .ends lastDay)
    (ordered : start ≤ sentOn) (arrivalOrdered : ∀ day, receivedOn = some day → sentOn ≤ day)
    (addressed : address = .statutory ∨ address = .agreed) :
    (assessTiming trigger calendar (.written sentOn receivedOn (.posted address) (some true) (some true)) =
      .timely ↔ sentOn ≤ lastDay) ∧
    (assessTiming trigger calendar (.written sentOn receivedOn (.posted address) (some true) (some true)) =
      .late ↔ lastDay < sentOn) := by
  have noConflict : ¬ ∃ day, receivedOn = some day ∧ day < sentOn := by
    rintro ⟨day, received, early⟩
    exact Nat.not_lt.mpr (arrivalOrdered day received) early
  rcases addressed with rfl | rfl <;>
    simp [assessTiming, startKnown, endKnown, Nat.not_lt.mpr ordered, noConflict, checkDispatch]

theorem unverified_mail_address (trigger : Trigger) (calendar : Calendar) (start lastDay sentOn : Nat)
    (startKnown : receiptDay trigger = some start) (endKnown : deadline trigger calendar = .ends lastDay)
    (ordered : start ≤ sentOn) :
    assessTiming trigger calendar (.written sentOn none (.posted .unverified) (some true) (some true)) =
      .unresolved ∧
    assessTiming trigger calendar (.written sentOn none (.posted .other) (some true) (some true)) =
      .unresolved := by
  simp [assessTiming, startKnown, endKnown, Nat.not_lt.mpr ordered, checkDispatch]

/-- 在末日当天尚无通知的证据不足以认定逾期，须核实末日之后的状态。 -/
theorem continued_absence_boundary (trigger : Trigger) (calendar : Calendar) (start lastDay day : Nat)
    (startKnown : receiptDay trigger = some start) (endKnown : deadline trigger calendar = .ends lastDay) :
    (assessTiming trigger calendar (.noNoticeThrough day) = .invalid ↔ day < start) ∧
    (assessTiming trigger calendar (.noNoticeThrough day) = .late ↔ start ≤ day ∧ lastDay < day) ∧
    (assessTiming trigger calendar (.noNoticeThrough day) = .unresolved ↔ start ≤ day ∧ day ≤ lastDay) := by
  by_cases early : day < start
  · simp [assessTiming, startKnown, endKnown, early, Nat.not_le.mpr early]
  · by_cases late : lastDay < day <;>
      simp [assessTiming, startKnown, endKnown, early, Nat.le_of_not_gt early, late,
        Nat.not_le.mpr, Nat.le_of_not_gt]

theorem recourse_independent_of_notice (prerequisites : Option Bool) (trigger : Trigger)
    (calendar : Calendar) (notice : NoticeEvidence) (face : Nat) (loss : Option Nat) :
    (assess (some true) prerequisites trigger calendar notice face loss).recourse = prerequisites := by
  rfl

theorem invalid_face (timing : Timing) (loss : Option Nat) :
    compensation 0 timing loss = .invalid := by
  simp [compensation]

theorem late_unverified_loss (face : Nat) (positive : 0 < face) :
    compensation face .late none = .unresolved := by
  simp [compensation, Nat.ne_of_gt positive]

theorem timely_no_compensation (face : Nat) (loss : Option Nat) (positive : 0 < face) :
    compensation face .timely loss = .notDue := by
  simp [compensation, Nat.ne_of_gt positive]

theorem late_compensation_cap (face loss : Nat) (positive : 0 < face) :
    compensation face .late (some loss) = .amount (min face loss) ∧
    min face loss ≤ face ∧ min face loss ≤ loss := by
  exact ⟨by simp [compensation, Nat.ne_of_gt positive], Nat.min_le_left _ _, Nat.min_le_right _ _⟩

theorem cent_boundaries (face : Nat) (positive : 0 < face) :
    compensation face .late (some 0) = .amount 0 ∧
    compensation face .late (some 1) = .amount 1 ∧
    compensation face .late (some (face - 1)) = .amount (face - 1) ∧
    compensation face .late (some face) = .amount face ∧
    compensation face .late (some (face + 1)) = .amount face := by
  have penny : 1 ≤ face := by omega
  simp [compensation, Nat.ne_of_gt positive, Nat.min_eq_right penny,
    Nat.min_eq_right (Nat.sub_le face 1), Nat.min_eq_left (Nat.le_succ face)]

private def sampleHolder : Trigger := .holder .immediatePredecessor (some 10)

private def sampleMail : NoticeEvidence := .written 13 (some 14) (.posted .agreed) (some true) (some true)

private def sampleLate : NoticeEvidence := .written 14 none (.posted .agreed) (some true) (some true)

private def sampleAssessment (notice : NoticeEvidence) (loss : Option Nat) : Assessment :=
  assess (some true) (some true) sampleHolder .unextended notice 10000000 loss

example :
    sampleAssessment sampleMail none = ⟨.timely, some true, .notDue⟩ ∧
    deadline (.predecessor (some 14)) .unextended = .ends 17 ∧
    assessTiming (.holder .allBillDebtors (some 10)) (.extendedTo 14) sampleLate = .timely ∧
    sampleAssessment .pending (some 6000000) = ⟨.unresolved, some true, .unresolved⟩ ∧
    sampleAssessment sampleLate (some 6000000) = ⟨.late, some true, .amount 6000000⟩ ∧
    sampleAssessment sampleLate (some 12000000) = ⟨.late, some true, .amount 10000000⟩ ∧
    sampleAssessment sampleLate none = ⟨.late, some true, .unresolved⟩ := by
  decide

example :
    assessTiming sampleHolder .unextended (.written 13 (some 12) (.posted .agreed)
      (some true) (some true)) = .invalid ∧
    assessTiming sampleHolder .unextended (.written 13 none (.posted .statutory)
      none (some true)) = .unresolved ∧
    assessTiming sampleHolder .unextended (.written 13 none (.posted .statutory)
      (some false) (some true)) = .deficient ∧
    compensation 0 .late (some 1) = .invalid := by decide

def demoOutput : IO Unit := do
  IO.println s!"Bill recourse: posted on day 13, received on day 14: {repr (sampleAssessment sampleMail none)}"
  IO.println s!"Bill recourse: predecessor who received notice on day 14: {repr (deadline (.predecessor (some 14)) .unextended)}"
  IO.println s!"Bill recourse: late, losses of 6000000 fen, 12000000 fen, and unverified: {repr (sampleAssessment sampleLate (some 6000000))}, {repr (sampleAssessment sampleLate (some 12000000))}, {repr (sampleAssessment sampleLate none)}"

end CnLaw.Semantics.BillRecourse
