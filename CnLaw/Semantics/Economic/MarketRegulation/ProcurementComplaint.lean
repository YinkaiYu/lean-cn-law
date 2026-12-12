import Init.Data.List.Lemmas

/-!
Measures for Government Procurement Challenges and Complaints (Ministry of Finance
Order No. 94, effective 2018-03-01), Arts. 18–21 and 42.
Source: https://www.mof.gov.cn/gp/xxgkml/tfs/201801/t20180102_2791702.htm

The input records verified findings at intake by a finance department. In particular,
filing timeliness is a separate Art. 19 finding, including the Art. 42 mailing rule
when applicable. The department's Art. 21 duties use the actual receipt date where
the provision specifies receipt. Day numbers are consecutive civil dates.
-/
namespace CnLaw.Semantics.ProcurementComplaint

/-- One classification per complaint matter. The Art. 20 exception depends on
the content of the challenge reply for that particular matter. -/
inductive MatterScope where
  | previouslyChallenged
  | basedOnChallengeReply
  | outside
  deriving DecidableEq, Repr

def withinArt20 (matters : List MatterScope) : Bool :=
  matters.all (· != .outside)

structure IntakeFacts where
  /-- Art. 18 complaint content and formalities, including item (2) supporting
  materials on the challenge and reply, and the applicable signature or seal. -/
  documentCompliant : Option Bool
  /-- Copies and required evidence outside the complaint content only.
  Never count Art. 18 item (2) materials again here. -/
  otherMaterialsComplete : Option Bool
  /-- Art. 19 filing information and method, lawful prior challenge, valid filing
  period, no previous finance-department disposition of the same matter, and
  other applicable Ministry of Finance conditions. Art. 19 para. 2 item (2)
  refers to document compliance, already checked for Art. 18. -/
  independentConditionsMet : Option Bool
  /-- `none` means the factual findings under Art. 20 are still unverified. -/
  matters : Option (List MatterScope)
  hasJurisdiction : Option Bool
  deriving Repr

inductive Intake where
  | pendingVerification
  | materialsNeedReview
  | scopeNeedsReview
  | overlappingGrounds
  | cureOnceInWriting
  | nonacceptanceInWritingWithReasons
  | referInWritingToCompetentDepartment
  | acceptedOnReceipt (day : Nat)
  deriving DecidableEq, Repr

private def route (received : Nat) (document conditions jurisdiction : Bool) : Intake :=
  match document, conditions, jurisdiction with
  | true, true, true => .acceptedOnReceipt received
  | false, true, true => .cureOnceInWriting
  | true, false, true => .nonacceptanceInWritingWithReasons
  | true, true, false => .referInWritingToCompetentDepartment
  | _, _, _ => .overlappingGrounds

/-- Art. 21 intake. Unverified facts, separate materials problems and Art. 20
scope questions can require further review before selecting a statutory path. -/
def assess (received : Nat) (facts : IntakeFacts) : Intake :=
  match facts.documentCompliant, facts.otherMaterialsComplete, facts.independentConditionsMet,
    facts.matters, facts.hasJurisdiction with
  | some document, some true, some conditions, some matters, some jurisdiction =>
    if !withinArt20 matters then .scopeNeedsReview
    else if document && matters.isEmpty then .pendingVerification
    else route received document conditions jurisdiction
  | _, some false, _, _, _ => .materialsNeedReview
  | _, _, _, _, _ => .pendingVerification

/-- Art. 21(1) requires a single written notice specifying the items to correct
and a reasonable cure period. The reasonableness and the response are findings
made separately. A timely compliant response goes to reassessment. -/
inductive CureFinding where
  | unverified
  | missingOrLate
  | stillNoncompliant
  | timelyAndCompliant
  deriving DecidableEq, Repr

inductive AfterCure where
  | pendingVerification
  | doNotAccept
  | reassess
  deriving DecidableEq, Repr

def assessCure : CureFinding → AfterCure
  | .unverified => .pendingVerification
  | .missingOrLate | .stillNoncompliant => .doNotAccept
  | .timelyAndCompliant => .reassess

/-- A validated run of consecutive calendar days. A flag is true for a working
day according to the supplied calendar, including any designated makeup workday. -/
structure Calendar where
  firstDay : Nat
  workingDays : List Bool
  deriving Repr

def Calendar.covers (calendar : Calendar) (day : Nat) : Bool :=
  decide (calendar.firstDay ≤ day ∧ day < calendar.firstDay + calendar.workingDays.length)

/-- The last day of a positive working-day period. Art. 42 excludes the start.
If the calendar cannot establish the deadline, the result is `none`. -/
def Calendar.deadline (calendar : Calendar) (start workdays : Nat) : Option Nat :=
  if calendar.covers start && workdays != 0 then
    ((calendar.workingDays.zipIdx calendar.firstDay).filter fun (work, day) =>
      work && decide (start < day))[workdays - 1]?.map Prod.snd
  else none

/-- The caller supplies the date of the act (e.g. dispatch of a notice). Same-day
performance is allowed. A calendar day after the last working day is outside
the period even if that later day is a holiday. -/
def Calendar.inTime (calendar : Calendar) (start workdays performed : Nat) : Option Bool :=
  if performed < start then none
  else (calendar.deadline start workdays).map fun last => decide (performed ≤ last)

/-- The five-working-day examination duty in the opening of Art. 21. -/
def examinationDeadline (calendar : Calendar) (received : Nat) : Option Nat :=
  calendar.deadline received 5

inductive Notice where
  | cureOnceInWriting
  | nonacceptanceInWritingWithReasons
  | referInWritingToCompetentDepartment
  | sendReplyNoticeAndCopies
  deriving DecidableEq, Repr

/-- The Art. 21(4) reply notice and copies are sent to the respondents and other
interested parties. Each of the other notices is addressed to the complainant. -/
def Intake.notice : Intake → Option Notice
  | .cureOnceInWriting => some .cureOnceInWriting
  | .nonacceptanceInWritingWithReasons => some .nonacceptanceInWritingWithReasons
  | .referInWritingToCompetentDepartment => some .referInWritingToCompetentDepartment
  | .acceptedOnReceipt _ => some .sendReplyNoticeAndCopies
  | _ => none

/-- Art. 21(2) and (3) specify three working days without expressly naming the
start. Their deadlines require a verified start on or after receipt. The
examination period is an independent duty. -/
private def Notice.clock (notice : Notice) (received : Nat)
    (confirmedThreeDayStart : Option Nat) : Option (Nat × Nat) :=
  match notice with
  | .cureOnceInWriting => some (received, 5)
  | .sendReplyNoticeAndCopies => some (received, 8)
  | .nonacceptanceInWritingWithReasons | .referInWritingToCompetentDepartment =>
    confirmedThreeDayStart.bind fun start =>
      if received ≤ start then some (start, 3) else none

def Notice.deadline (notice : Notice) (calendar : Calendar) (received : Nat)
    (confirmedThreeDayStart : Option Nat) : Option Nat :=
  (notice.clock received confirmedThreeDayStart).bind fun (start, workdays) =>
    calendar.deadline start workdays

def Notice.inTime (notice : Notice) (calendar : Calendar) (received : Nat)
    (confirmedThreeDayStart : Option Nat) (dispatched : Nat) : Option Bool :=
  (notice.clock received confirmedThreeDayStart).bind fun (start, workdays) =>
    calendar.inTime start workdays dispatched

theorem scope_iff (matters : List MatterScope) :
    withinArt20 matters = true ↔ ∀ matter ∈ matters, matter ≠ .outside := by
  simp [withinArt20, List.all_eq_true, bne_iff_ne]

theorem scope_reply_exception (matters : List MatterScope) :
    withinArt20 (.basedOnChallengeReply :: matters) = withinArt20 matters := rfl

theorem incomplete_materials (received : Nat) (facts : IntakeFacts)
    (incomplete : facts.otherMaterialsComplete = some false) :
    assess received facts = .materialsNeedReview := by
  simp [assess, incomplete]

theorem missing_materials_assessment (received : Nat) (facts : IntakeFacts)
    (unverified : facts.otherMaterialsComplete = none) :
    assess received facts = .pendingVerification := by
  simp [assess, unverified]

/-- Intake facts whose individual findings are all available and whose materials are complete. -/
def IntakeFacts.verified (document conditions jurisdiction : Bool) (matters : List MatterScope) :
    IntakeFacts := ⟨some document, some true, some conditions, some matters, some jurisdiction⟩

theorem unverified_route (received : Nat) (facts : IntakeFacts)
    (complete : facts.otherMaterialsComplete = some true)
    (unverified : facts.documentCompliant = none ∨ facts.independentConditionsMet = none ∨
      facts.matters = none ∨ facts.hasJurisdiction = none) :
    assess received facts = .pendingVerification := by
  rcases unverified with h | h | h | h <;> simp [assess, complete, h]

theorem scope_requires_review (received : Nat) (document conditions jurisdiction : Bool)
    (matters : List MatterScope) (outside : MatterScope.outside ∈ matters) :
    assess received (IntakeFacts.verified document conditions jurisdiction matters) = .scopeNeedsReview := by
  have failed : withinArt20 matters = false := by
    cases checked : withinArt20 matters
    · rfl
    · exact False.elim ((scope_iff matters).mp checked .outside outside rfl)
  simp [assess, IntakeFacts.verified, failed]

theorem empty_matter_list_with_compliant_document (received : Nat) (conditions jurisdiction : Bool) :
    assess received (IntakeFacts.verified true conditions jurisdiction []) = .pendingVerification := rfl

theorem routes (received : Nat) (matters : List MatterScope)
    (withinScope : withinArt20 matters = true) (nonempty : matters ≠ []) :
    assess received (IntakeFacts.verified false true true matters) = .cureOnceInWriting ∧
    assess received (IntakeFacts.verified true false true matters) = .nonacceptanceInWritingWithReasons ∧
    assess received (IntakeFacts.verified true true false matters) = .referInWritingToCompetentDepartment ∧
    assess received (IntakeFacts.verified true true true matters) = .acceptedOnReceipt received := by
  cases matters with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail => simp [assess, IntakeFacts.verified, withinScope, route]

theorem only_document_defect (received : Nat) (matters : List MatterScope)
    (withinScope : withinArt20 matters = true) :
    assess received (IntakeFacts.verified false true true matters) = .cureOnceInWriting := by
  simp [assess, IntakeFacts.verified, withinScope, route]

/-- Item (2) evidence is part of the complaint itself. The rest of the
document includes the statement about the challenge and its reply. -/
def IntakeFacts.withEvidence (itemTwoEvidence otherContent otherMaterials independent
    jurisdiction : Bool) (matters : List MatterScope) : IntakeFacts :=
  ⟨some (itemTwoEvidence && otherContent), some otherMaterials, some independent,
    some matters, some jurisdiction⟩

theorem missing_challenge_evidence_only (received : Nat) (matters : List MatterScope)
    (withinScope : withinArt20 matters = true) :
    assess received (IntakeFacts.withEvidence false true true true true matters) =
      .cureOnceInWriting :=
  only_document_defect received matters withinScope

theorem overlaps_iff (received : Nat) (document conditions jurisdiction : Bool)
    (matters : List MatterScope) (withinScope : withinArt20 matters = true) (nonempty : matters ≠ []) :
    assess received (IntakeFacts.verified document conditions jurisdiction matters) = .overlappingGrounds ↔
      (document = false ∧ conditions = false) ∨ (document = false ∧ jurisdiction = false) ∨
      (conditions = false ∧ jurisdiction = false) := by
  cases matters with
  | nil => exact False.elim (nonempty rfl)
  | cons head tail =>
    cases document <;> cases conditions <;> cases jurisdiction <;>
      simp [assess, IntakeFacts.verified, withinScope, route]

theorem cure_outcomes (finding : CureFinding) :
    (assessCure finding = .doNotAccept ↔ finding = .missingOrLate ∨ finding = .stillNoncompliant) ∧
    (assessCure finding = .reassess ↔ finding = .timelyAndCompliant) ∧
    (assessCure finding = .pendingVerification ↔ finding = .unverified) := by
  cases finding <;> decide

theorem deadline_missing (calendar : Calendar) (start workdays : Nat)
    (uncovered : calendar.covers start = false ∨ workdays = 0) :
    calendar.deadline start workdays = none := by
  rcases uncovered with h | rfl
  · simp [Calendar.deadline, h]
  · simp [Calendar.deadline]

theorem deadline_insufficient_coverage (calendar : Calendar) (start workdays : Nat)
    (insufficient : ((calendar.workingDays.zipIdx calendar.firstDay).filter fun (work, day) =>
      work && decide (start < day)).length < workdays) :
    calendar.deadline start workdays = none := by
  have pastEnd : ((calendar.workingDays.zipIdx calendar.firstDay).filter fun (work, day) =>
      work && decide (start < day)).length ≤ workdays - 1 := by omega
  simp [Calendar.deadline, List.getElem?_eq_none pastEnd]

theorem deadline_after_start (calendar : Calendar) (start workdays last : Nat)
    (known : calendar.deadline start workdays = some last) : start < last := by
  unfold Calendar.deadline at known
  split at known
  · generalize h : ((calendar.workingDays.zipIdx calendar.firstDay).filter fun (work, day) =>
      work && decide (start < day))[workdays - 1]? = item at known
    cases item with
    | none => simp at known
    | some item =>
      have member := List.mem_of_getElem? h
      rw [List.mem_filter] at member
      have workAndLater : item.1 = true ∧ start < item.2 := by simpa using member.2
      have sameDay : item.2 = last := Option.some.inj known
      exact sameDay ▸ workAndLater.2
  · simp at known

theorem no_timing_result (calendar : Calendar) (start workdays performed : Nat)
    (invalid : performed < start ∨ calendar.deadline start workdays = none) :
    calendar.inTime start workdays performed = none := by
  rcases invalid with h | h <;> simp [Calendar.inTime, h]

theorem timing_boundary (calendar : Calendar) (start workdays last : Nat)
    (known : calendar.deadline start workdays = some last) :
    calendar.inTime start workdays start = some true ∧
    calendar.inTime start workdays last = some true ∧
    calendar.inTime start workdays (last + 1) = some false := by
  have after := deadline_after_start calendar start workdays last known
  simp [Calendar.inTime, known, Nat.le_of_lt after, Nat.not_lt_of_ge (Nat.le_of_lt after),
    Nat.not_lt_of_ge (by omega : start ≤ last + 1)]

theorem receipt_notice_deadlines (calendar : Calendar) (received : Nat) (clock : Option Nat) :
    Notice.cureOnceInWriting.deadline calendar received clock = calendar.deadline received 5 ∧
    Notice.sendReplyNoticeAndCopies.deadline calendar received clock =
      calendar.deadline received 8 := ⟨rfl, rfl⟩

theorem three_day_notice_no_start (calendar : Calendar) (received : Nat) :
    Notice.nonacceptanceInWritingWithReasons.deadline calendar received none = none ∧
    Notice.referInWritingToCompetentDepartment.deadline calendar received none = none := ⟨rfl, rfl⟩

theorem three_day_notice_verified_start (calendar : Calendar) (received start : Nat) :
    Notice.nonacceptanceInWritingWithReasons.deadline calendar received (some start) =
      (if received ≤ start then calendar.deadline start 3 else none) ∧
    Notice.referInWritingToCompetentDepartment.deadline calendar received (some start) =
      (if received ≤ start then calendar.deadline start 3 else none) := by
  by_cases valid : received ≤ start <;> simp [Notice.deadline, Notice.clock, valid]

theorem receipt_notice_timing (calendar : Calendar) (received dispatched : Nat)
    (clock : Option Nat) :
    Notice.cureOnceInWriting.inTime calendar received clock dispatched =
      calendar.inTime received 5 dispatched ∧
    Notice.sendReplyNoticeAndCopies.inTime calendar received clock dispatched =
      calendar.inTime received 8 dispatched := ⟨rfl, rfl⟩

theorem three_day_notice_no_timing_result (calendar : Calendar)
    (received dispatched : Nat) (clock : Option Nat)
    (unverified : clock = none ∨ ∃ start, clock = some start ∧ start < received) :
    Notice.nonacceptanceInWritingWithReasons.inTime calendar received clock dispatched = none ∧
    Notice.referInWritingToCompetentDepartment.inTime calendar received clock dispatched = none := by
  rcases unverified with rfl | ⟨start, rfl, early⟩
  · exact ⟨rfl, rfl⟩
  · simp [Notice.inTime, Notice.clock, Nat.not_le_of_lt early]

theorem three_day_notice_timing (calendar : Calendar) (received start dispatched : Nat)
    (validStart : received ≤ start) :
    Notice.nonacceptanceInWritingWithReasons.inTime calendar received (some start) dispatched =
      calendar.inTime start 3 dispatched ∧
    Notice.referInWritingToCompetentDepartment.inTime calendar received (some start) dispatched =
      calendar.inTime start 3 dispatched := by
  simp [Notice.inTime, Notice.clock, validStart]

/- Illustrative calendar. Days 5, 6, 12 and 13 are holidays. -/
private def sampleCalendar : Calendar :=
  ⟨0, [true, true, true, true, true, false, false, true, true, true, true, true,
    false, false, true]⟩

theorem complaint_examples :
    assess 0 (IntakeFacts.verified true true true [.previouslyChallenged, .basedOnChallengeReply]) =
      .acceptedOnReceipt 0 ∧
    Intake.notice (.acceptedOnReceipt 0) = some .sendReplyNoticeAndCopies ∧
    examinationDeadline sampleCalendar 0 = some 7 ∧
    Notice.sendReplyNoticeAndCopies.deadline sampleCalendar 0 none = some 10 ∧
    Notice.sendReplyNoticeAndCopies.inTime sampleCalendar 0 none 10 = some true ∧
    Notice.sendReplyNoticeAndCopies.inTime sampleCalendar 0 none 11 = some false ∧
    assess 0 (IntakeFacts.verified false true true [.previouslyChallenged]) = .cureOnceInWriting ∧
    Notice.cureOnceInWriting.inTime sampleCalendar 0 none 7 = some true ∧
    Notice.cureOnceInWriting.inTime sampleCalendar 0 none 8 = some false ∧
    assess 0 (IntakeFacts.verified true true false [.previouslyChallenged]) =
      .referInWritingToCompetentDepartment ∧
    Notice.referInWritingToCompetentDepartment.deadline sampleCalendar 0 (some 0) = some 3 ∧
    Notice.referInWritingToCompetentDepartment.inTime sampleCalendar 0 (some 0) 3 = some true ∧
    Notice.referInWritingToCompetentDepartment.inTime sampleCalendar 0 (some 0) 4 = some false ∧
    Notice.referInWritingToCompetentDepartment.deadline sampleCalendar 0 (some 2) = some 7 ∧
    sampleCalendar.inTime 0 4 5 = some false ∧
    assess 0 (IntakeFacts.verified true false true [.previouslyChallenged]) =
      .nonacceptanceInWritingWithReasons ∧
    assess 0 (IntakeFacts.verified false true false [.previouslyChallenged]) = .overlappingGrounds ∧
    assess 0 (IntakeFacts.verified true true true [.previouslyChallenged, .outside]) = .scopeNeedsReview := by
  decide

def demoOutput : IO Unit := do
  let intake := assess 0 (IntakeFacts.verified true true true [.previouslyChallenged])
  let sent := Notice.sendReplyNoticeAndCopies.inTime sampleCalendar 0 none
  IO.println s!"财政部令第94号第21条：{repr intake}，第8个工作日发出是否及时 {repr (sent 10)}，第9个工作日 {repr (sent 11)}"

end CnLaw.Semantics.ProcurementComplaint
