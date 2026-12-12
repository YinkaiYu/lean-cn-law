import CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkCalendar

/-!
《商标法》2019 年修正第 25、26 条与 2026 年修订第 29、30 条的规则核验。
主席令第 77 号规定修订法自 2027 年 1 月 1 日起施行。2014 年
《商标法实施条例》第 12 条第 1 款给出期限算法，第 20 条规定境外首次
申请副本的证明及记载要求。跨期适用和修订法实施后的条例衔接须核实。
本模块的通过结果表示所建模要件满足，法律适用输入及证据由外部核实。
-/

namespace CnLaw.Semantics.TrademarkPriority

open CnLaw.Semantics.TrademarkCalendar

structure Calendar where
  /-- 核定工作日历。部分日历可把日期标为待核，须包含调休工作日。 -/
  isWorkday : Date → Option Bool
  /-- 最多继续核验多少日。超出覆盖范围时返回待核。 -/
  rollLimit : Nat

def rollDeadline (workday : Date → Option Bool) (date : Date) : Nat → Option Date
  | 0 => if workday date = some true then some date else none
  | fuel + 1 =>
    match workday date with
    | some true => some date
    | some false => rollDeadline workday date.next fuel
    | none => none

def deadline (calendar : Calendar) (anchor : Date) (months : Nat) : Option Date :=
  if anchor.valid then
    rollDeadline calendar.isWorkday (anchor.addMonths months) calendar.rollLimit
  else none

inductive Verification where
  | confirmed
  | rejected
  | unverified
  deriving DecidableEq, Repr

inductive ForeignBasis where
  | bilateralAgreement
  | sharedTreaty
  | reciprocity
  deriving DecidableEq, Repr

inductive ExhibitionBasis where
  | governmentOrganized
  | governmentRecognized
  deriving DecidableEq, Repr

structure ForeignFacts where
  firstForeignFiling : Verification
  sameMark : Verification
  sameGoods : Verification
  /-- 所列协议、共同参加条约或相互承认原则的适用性由外部核定。 -/
  basis : Option ForeignBasis
  applicableBasis : Verification
  deriving Repr

structure ExhibitionFacts where
  firstUseOnExhibitedGoods : Verification
  /-- 展览会属于中国政府主办或者承认的国际展览会，由外部核定。 -/
  basis : Option ExhibitionBasis
  qualifyingExhibition : Verification
  deriving Repr

inductive Route where
  | foreignFiling (facts : ForeignFacts)
  | exhibition (facts : ExhibitionFacts)
  deriving Repr

structure ForeignCopy where
  firstApplicationCopy : Verification
  certifiedByReceivingTrademarkAuthority : Verification
  recordsFilingDate : Verification
  recordsApplicationNumber : Verification
  /-- 条例第六条：中文材料或已附中文译文为 confirmed，缺必需译文视为未提交。 -/
  languageRequirement : Verification
  deriving Repr

structure ExhibitionProof where
  exhibitionName : Verification
  markUseOnExhibitedGoods : Verification
  exhibitionDate : Verification
  /-- 其余依法需核实的证明材料及文件整体的充分性。 -/
  otherRequiredProof : Verification
  /-- 条例第六条：中文材料或已附中文译文为 confirmed，缺必需译文视为未提交。 -/
  languageRequirement : Verification
  deriving Repr

inductive Document where
  | foreignCopy (copy : ForeignCopy)
  | exhibitionProof (proof : ExhibitionProof)
  deriving Repr

inductive FilingRecord where
  /-- 核实全卷后选取本路径最早的合格提交；仅见不合格材料时可送检该材料。
  只有孤立的迟交记录、不能排除先前合格提交时，必须输入 unverified。 -/
  | submitted (date : Date) (document : Document)
  /-- 案卷已核对至该日，未查到本路径所需证明文件。 -/
  | absentAsOf (date : Date)
  | unverified
  deriving Repr

structure Case where
  route : Route
  firstEvent : Date
  chinaFiling : Date
  /-- 核实是否在提出中国商标注册申请时提出书面声明。 -/
  declarationAtFiling : Verification
  proof : FilingRecord
  deriving Repr

inductive Edition where
  | amended2019
  | revised2026
  deriving DecidableEq, Repr

def oldEffective : Date := ⟨2019, 11, 1⟩
def revisedEffective : Date := ⟨2027, 1, 1⟩

inductive Scope where
  /-- 只有外部核实了过渡规定及个案适用时，才填写跨期个案的适用版本。 -/
  | actual (asOf : Date) (transitionalEdition : Option Edition)
  | comparison
  deriving Repr

inductive PendingReason where
  | date
  | calendar
  | edition
  | implementation
  | eligibility
  | declaration
  | evidence
  deriving DecidableEq, Repr

inductive UnclaimedReason where
  | noWrittenDeclarationAtFiling
  | evidenceOverdue
  deriving DecidableEq, Repr

inductive Result where
  | requirementsMet
  | outsideSixMonthPeriod
  | eligibilityRejected
  | evidenceRejected
  | deemedUnclaimed (reason : UnclaimedReason)
  | pending (reason : PendingReason)
  deriving DecidableEq, Repr

private def allVerified (checks : List Verification) : Verification :=
  if checks.contains .rejected then .rejected
  else if checks.contains .unverified then .unverified
  else .confirmed

private def selectedBasis (basis : Option α) : Verification :=
  if basis.isSome then .confirmed else .unverified

def routeEligibility : Route → Verification
  | .foreignFiling f => allVerified
      [f.firstForeignFiling, f.sameMark, f.sameGoods, selectedBasis f.basis, f.applicableBasis]
  | .exhibition f => allVerified
      [f.firstUseOnExhibitedGoods, selectedBasis f.basis, f.qualifyingExhibition]

def documentCheck : Route → Document → Verification
  | .foreignFiling _, .foreignCopy copy => allVerified
      [copy.firstApplicationCopy, copy.certifiedByReceivingTrademarkAuthority,
        copy.recordsFilingDate, copy.recordsApplicationNumber, copy.languageRequirement]
  | .exhibition _, .exhibitionProof proof => allVerified
      [proof.exhibitionName, proof.markUseOnExhibitedGoods, proof.exhibitionDate,
        proof.otherRequiredProof, proof.languageRequirement]
  | _, _ => .rejected

def checkProof (route : Route) (filing endDay : Date) : FilingRecord → Result
  | .unverified => .pending .evidence
  | .absentAsOf day =>
    if !day.valid || day.key < filing.key then .pending .date
    else if endDay.key < day.key then .deemedUnclaimed .evidenceOverdue
    else .pending .evidence
  | .submitted day document =>
    if !day.valid || day.key < filing.key then .pending .date
    else
      match documentCheck route document with
      | .confirmed =>
        if endDay.key < day.key then .deemedUnclaimed .evidenceOverdue
        else .requirementsMet
      | .rejected => .evidenceRejected
      | .unverified => .pending .evidence

/-- 在核定两项届满日和适用版本后核验具体规则。 -/
def checkRules (input : Case) (applicationEnd proofEnd : Date) : Result :=
  if input.chinaFiling.key < input.firstEvent.key ||
    applicationEnd.key < input.firstEvent.key || proofEnd.key < input.chinaFiling.key then
    .pending .date
  else if applicationEnd.key < input.chinaFiling.key then .outsideSixMonthPeriod
  else if input.declarationAtFiling = .rejected then .deemedUnclaimed .noWrittenDeclarationAtFiling
  else
    match routeEligibility input.route with
    | .rejected => .eligibilityRejected
    | .unverified => .pending .eligibility
    | .confirmed =>
      if input.declarationAtFiling = .unverified then .pending .declaration
      else checkProof input.route input.chinaFiling proofEnd input.proof

private def recordDate (proof : FilingRecord) : Option Date :=
  match proof with
  | .submitted date _ | .absentAsOf date => some date
  | .unverified => none

private def verifiedDateThrough (asOf : Date) (date : Date) : Bool :=
  date.valid && decide (date.key ≤ asOf.key)

def scopeCheck (edition : Edition) (scope : Scope) (input : Case)
    (applicationEnd proofEnd : Date) : Option PendingReason :=
  match scope with
  | .comparison => none
  | .actual asOf transitionalEdition =>
    let observed := [input.firstEvent, input.chinaFiling] ++ (recordDate input.proof).toList
    let timeline := observed ++ [applicationEnd, proofEnd]
    if !asOf.valid || !(observed.all (verifiedDateThrough asOf)) then some .date
    else if asOf.key < oldEffective.key ||
      (edition = .revised2026 && asOf.key < revisedEffective.key) then some .edition
    else if timeline.all (fun date => decide (oldEffective.key ≤ date.key ∧
      date.key < revisedEffective.key)) then
      if edition = .amended2019 then none else some .edition
    else if timeline.all (fun date => decide (revisedEffective.key ≤ date.key)) then
      if edition = .revised2026 then none else some .edition
    else if transitionalEdition = some edition then none
    else some .edition

/-- 修订法的配套期限及副本规则须外部核实适用后使用。
对照模式可传入假定已经核定的配套规则，不作实际案件的时际判定。 -/
def evaluate (edition : Edition) (scope : Scope) (revisedImplementation : Verification)
    (calendar : Calendar) (input : Case) : Result :=
  if !input.firstEvent.valid || !input.chinaFiling.valid then .pending .date
  else
    match deadline calendar input.firstEvent 6, deadline calendar input.chinaFiling 3 with
    | some applicationEnd, some proofEnd =>
      match scopeCheck edition scope input applicationEnd proofEnd with
      | some reason => .pending reason
      | none =>
        if edition = .revised2026 && revisedImplementation != .confirmed then
          .pending .implementation
        else checkRules input applicationEnd proofEnd
    | some applicationEnd, none =>
      -- No proof deadline is needed when the application itself is dispositive.
      match scopeCheck edition scope input applicationEnd input.chinaFiling with
      | some reason => .pending reason
      | none =>
        if edition = .revised2026 && revisedImplementation != .confirmed then
          .pending .implementation
        else if input.chinaFiling.key < input.firstEvent.key then .pending .date
        else if applicationEnd.key < input.chinaFiling.key then .outsideSixMonthPeriod
        else if input.declarationAtFiling = .rejected then
          .deemedUnclaimed .noWrittenDeclarationAtFiling
        else .pending .calendar
    | none, _ => .pending .calendar

theorem deadline_invalid_anchor (calendar : Calendar) (d : Date) (months : Nat)
    (invalid : d.valid = false) : deadline calendar d months = none := by
  simp [deadline, invalid]

theorem deadline_on_workday (calendar : Calendar) (d : Date) (months : Nat)
    (valid : d.valid = true) (working : calendar.isWorkday (d.addMonths months) = some true) :
    deadline calendar d months = some (d.addMonths months) := by
  cases limit : calendar.rollLimit <;> simp [deadline, valid, limit, rollDeadline, working]

theorem roll_holiday_step (workday : Date → Option Bool) (d : Date) (fuel : Nat)
    (holiday : workday d = some false) :
    rollDeadline workday d (fuel + 1) = rollDeadline workday d.next fuel := by
  simp [rollDeadline, holiday]

theorem roll_unknown_stops (workday : Date → Option Bool) (d : Date) (fuel : Nat)
    (unknown : workday d = none) : rollDeadline workday d fuel = none := by
  cases fuel <;> simp [rollDeadline, unknown]

theorem paths_do_not_exchange_documents
    (foreign : ForeignFacts) (exhibition : ExhibitionFacts) (copy : ForeignCopy)
    (proof : ExhibitionProof) :
    documentCheck (.exhibition exhibition) (.foreignCopy copy) = .rejected ∧
    documentCheck (.foreignFiling foreign) (.exhibitionProof proof) = .rejected :=
  ⟨rfl, rfl⟩

private theorem allVerified_iff (checks : List Verification) :
    allVerified checks = .confirmed ↔ ∀ check ∈ checks, check = .confirmed := by
  unfold allVerified
  induction checks with
  | nil => simp
  | cons head tail ih =>
    cases head with
    | confirmed => simpa using ih
    | rejected => simp
    | unverified => simp <;> split <;> simp

theorem foreign_copy_requirements (facts : ForeignFacts) (copy : ForeignCopy) :
    documentCheck (.foreignFiling facts) (.foreignCopy copy) = .confirmed ↔
      copy.firstApplicationCopy = .confirmed ∧
      copy.certifiedByReceivingTrademarkAuthority = .confirmed ∧
      copy.recordsFilingDate = .confirmed ∧ copy.recordsApplicationNumber = .confirmed ∧
      copy.languageRequirement = .confirmed := by
  simp [documentCheck, allVerified_iff, or_imp, forall_and]

theorem exhibition_document_requirements (facts : ExhibitionFacts) (proof : ExhibitionProof) :
    documentCheck (.exhibition facts) (.exhibitionProof proof) = .confirmed ↔
      proof.exhibitionName = .confirmed ∧ proof.markUseOnExhibitedGoods = .confirmed ∧
      proof.exhibitionDate = .confirmed ∧ proof.otherRequiredProof = .confirmed ∧
      proof.languageRequirement = .confirmed := by
  simp [documentCheck, allVerified_iff, or_imp, forall_and]

theorem foreign_eligibility_requirements (facts : ForeignFacts) :
    routeEligibility (.foreignFiling facts) = .confirmed ↔
      facts.firstForeignFiling = .confirmed ∧ facts.sameMark = .confirmed ∧
      facts.sameGoods = .confirmed ∧ facts.basis.isSome = true ∧
      facts.applicableBasis = .confirmed := by
  cases basis : facts.basis <;>
    simp_all [routeEligibility, selectedBasis, allVerified_iff, or_imp, forall_and]

theorem exhibition_eligibility_requirements (facts : ExhibitionFacts) :
    routeEligibility (.exhibition facts) = .confirmed ↔
      facts.firstUseOnExhibitedGoods = .confirmed ∧ facts.basis.isSome = true ∧
      facts.qualifyingExhibition = .confirmed := by
  cases basis : facts.basis <;>
    simp_all [routeEligibility, selectedBasis, allVerified_iff, or_imp, forall_and]

private theorem proof_ne_outside (route : Route) (filing endDay : Date) (record : FilingRecord) :
    checkProof route filing endDay record ≠ .outsideSixMonthPeriod := by
  cases record with
  | unverified => simp [checkProof]
  | absentAsOf day =>
    simp only [checkProof]
    split
    · simp
    · split <;> simp
  | submitted day document =>
    simp only [checkProof]
    split
    · simp
    · cases documentCheck route document <;> simp
      split <;> simp

theorem six_month_boundary (input : Case) (endDay nextDay proofEnd : Date)
    (atEnd : input.chinaFiling = endDay)
    (startsBeforeEnd : input.firstEvent.key ≤ endDay.key)
    (proofEndValid : nextDay.key ≤ proofEnd.key)
    (later : endDay.key < nextDay.key) :
    checkRules input endDay proofEnd ≠ .outsideSixMonthPeriod ∧
    checkRules { input with chinaFiling := nextDay } endDay proofEnd = .outsideSixMonthPeriod := by
  have proofEndAt : endDay.key ≤ proofEnd.key :=
    Nat.le_trans (Nat.le_of_lt later) proofEndValid
  simp [checkRules, atEnd, Nat.not_lt_of_ge startsBeforeEnd, Nat.not_lt_of_ge proofEndAt,
    Nat.not_lt_of_ge proofEndValid, later,
    Nat.not_lt_of_ge (Nat.le_trans startsBeforeEnd (Nat.le_of_lt later))]
  cases input.declarationAtFiling <;>
    cases routeEligibility input.route <;> simp [proof_ne_outside]

theorem three_month_boundary (route : Route) (filing endDay nextDay : Date) (document : Document)
    (endValid : endDay.valid = true) (nextValid : nextDay.valid = true)
    (filingFirst : filing.key ≤ endDay.key) (later : endDay.key < nextDay.key)
    (confirmed : documentCheck route document = .confirmed) :
    checkProof route filing endDay (.submitted endDay document) = .requirementsMet ∧
    checkProof route filing endDay (.submitted nextDay document) =
      .deemedUnclaimed .evidenceOverdue := by
  have nextAfterFiling := Nat.le_trans filingFirst (Nat.le_of_lt later)
  simp [checkProof, endValid, nextValid, Nat.not_lt_of_ge filingFirst,
    Nat.not_lt_of_ge nextAfterFiling, confirmed, later]

theorem missing_declaration (input : Case) (applicationEnd proofEnd : Date)
    (afterEvent : input.firstEvent.key ≤ input.chinaFiling.key)
    (timely : input.chinaFiling.key ≤ applicationEnd.key)
    (validProofEnd : input.chinaFiling.key ≤ proofEnd.key)
    (absent : input.declarationAtFiling = .rejected) :
    checkRules input applicationEnd proofEnd = .deemedUnclaimed .noWrittenDeclarationAtFiling := by
  simp [checkRules, Nat.not_lt_of_ge afterEvent, Nat.not_lt_of_ge timely,
    Nat.not_lt_of_ge (Nat.le_trans afterEvent timely), Nat.not_lt_of_ge validProofEnd, absent]

theorem unverified_declaration (input : Case) (applicationEnd proofEnd : Date)
    (afterEvent : input.firstEvent.key ≤ input.chinaFiling.key)
    (timely : input.chinaFiling.key ≤ applicationEnd.key)
    (validProofEnd : input.chinaFiling.key ≤ proofEnd.key)
    (eligible : routeEligibility input.route = .confirmed)
    (unverified : input.declarationAtFiling = .unverified) :
    checkRules input applicationEnd proofEnd = .pending .declaration := by
  simp [checkRules, Nat.not_lt_of_ge afterEvent, Nat.not_lt_of_ge timely,
    Nat.not_lt_of_ge (Nat.le_trans afterEvent timely), Nat.not_lt_of_ge validProofEnd,
    eligible, unverified]

theorem proof_absent_after_deadline (route : Route) (filing endDay asOf : Date)
    (valid : asOf.valid = true) (afterFiling : filing.key ≤ asOf.key)
    (expired : endDay.key < asOf.key) :
    checkProof route filing endDay (.absentAsOf asOf) = .deemedUnclaimed .evidenceOverdue := by
  simp [checkProof, valid, Nat.not_lt_of_ge afterFiling, expired]

theorem proof_absent_before_expiry (route : Route) (filing endDay asOf : Date)
    (valid : asOf.valid = true) (afterFiling : filing.key ≤ asOf.key)
    (openPeriod : asOf.key ≤ endDay.key) :
    checkProof route filing endDay (.absentAsOf asOf) = .pending .evidence := by
  simp [checkProof, valid, Nat.not_lt_of_ge afterFiling, Nat.not_lt_of_ge openPeriod]

theorem proof_unverified (route : Route) (filing endDay : Date) :
    checkProof route filing endDay .unverified = .pending .evidence := rfl

theorem submitted_document_unverified (route : Route) (filing endDay day : Date)
    (document : Document) (valid : day.valid = true)
    (afterFiling : filing.key ≤ day.key)
    (unverified : documentCheck route document = .unverified) :
    checkProof route filing endDay (.submitted day document) = .pending .evidence := by
  simp [checkProof, valid, Nat.not_lt_of_ge afterFiling, unverified]

theorem revised_before_effective (input : Case) (asOf applicationEnd proofEnd : Date)
    (transition : Option Edition) (early : asOf.key < revisedEffective.key) :
    scopeCheck .revised2026 (.actual asOf transition) input applicationEnd proofEnd ≠ none := by
  simp only [scopeCheck, early, decide_true, Bool.and_true, Bool.or_true]
  split <;> simp

theorem transition_unverified (edition : Edition) (input : Case)
    (asOf applicationEnd proofEnd : Date)
    (datesValid : asOf.valid = true)
    (eventsVerified : ([input.firstEvent, input.chinaFiling] ++ (recordDate input.proof).toList).all
      (verifiedDateThrough asOf) = true)
    (oldEvent : input.firstEvent.key < revisedEffective.key)
    (revisedEnd : revisedEffective.key ≤ proofEnd.key) :
    scopeCheck edition (.actual asOf none) input applicationEnd proofEnd = some .edition := by
  simp only [scopeCheck, datesValid, eventsVerified, Bool.not_true, Bool.false_or,
    Bool.false_eq_true, ite_false]
  split
  · rfl
  · simp [Nat.not_lt_of_ge revisedEnd, Nat.not_le_of_lt oldEvent]

theorem revised_implementation_unverified (scope : Scope) (calendar : Calendar) (input : Case)
    (applicationEnd proofEnd : Date) (implementation : Verification)
    (firstValid : input.firstEvent.valid = true) (filingValid : input.chinaFiling.valid = true)
    (applicationDeadline : deadline calendar input.firstEvent 6 = some applicationEnd)
    (proofDeadline : deadline calendar input.chinaFiling 3 = some proofEnd)
    (inScope : scopeCheck .revised2026 scope input applicationEnd proofEnd = none)
    (unconfirmed : implementation ≠ .confirmed) :
    evaluate .revised2026 scope implementation calendar input = .pending .implementation := by
  cases implementation <;>
    simp_all [evaluate]

theorem proof_sufficient_iff (route : Route) (filing endDay : Date) (record : FilingRecord) :
    checkProof route filing endDay record = .requirementsMet ↔
      ∃ day document, record = .submitted day document ∧ day.valid = true ∧
        filing.key ≤ day.key ∧ day.key ≤ endDay.key ∧ documentCheck route document = .confirmed := by
  cases record with
  | unverified => simp [checkProof]
  | absentAsOf day =>
    simp only [checkProof]
    split
    · simp
    · split <;> simp
  | submitted day document =>
    by_cases valid : day.valid = true
    · by_cases order : filing.key ≤ day.key
      · cases checked : documentCheck route document <;>
          simp [checkProof, valid, Nat.not_lt_of_ge order, order, checked, Nat.not_lt, and_assoc]
      · simp [checkProof, valid, Nat.lt_of_not_ge order, order]
    · cases check : day.valid <;> simp_all [checkProof]

theorem case_sufficient_iff (input : Case) (applicationEnd proofEnd : Date) :
    checkRules input applicationEnd proofEnd = .requirementsMet ↔
      input.firstEvent.key ≤ input.chinaFiling.key ∧
      input.chinaFiling.key ≤ applicationEnd.key ∧
      input.chinaFiling.key ≤ proofEnd.key ∧
      input.declarationAtFiling = .confirmed ∧
      routeEligibility input.route = .confirmed ∧
      checkProof input.route input.chinaFiling proofEnd input.proof = .requirementsMet := by
  by_cases order : input.firstEvent.key ≤ input.chinaFiling.key
  · by_cases timely : input.chinaFiling.key ≤ applicationEnd.key
    · by_cases proofEndValid : input.chinaFiling.key ≤ proofEnd.key
      · cases declaration : input.declarationAtFiling <;>
          cases eligible : routeEligibility input.route <;>
          simp [checkRules, Nat.not_lt_of_ge order, Nat.not_lt_of_ge timely,
            Nat.not_lt_of_ge (Nat.le_trans order timely), Nat.not_lt_of_ge proofEndValid,
            order, timely, proofEndValid, declaration, eligible]
      · simp [checkRules, Nat.lt_of_not_ge proofEndValid, proofEndValid]
    · by_cases firstBeforeEnd : input.firstEvent.key ≤ applicationEnd.key
      · by_cases proofEndValid : input.chinaFiling.key ≤ proofEnd.key
        · simp [checkRules, Nat.not_lt_of_ge order, Nat.lt_of_not_ge timely,
            Nat.not_lt_of_ge firstBeforeEnd, Nat.not_lt_of_ge proofEndValid, timely]
        · simp [checkRules, Nat.lt_of_not_ge proofEndValid, timely]
      · simp [checkRules, Nat.lt_of_not_ge firstBeforeEnd, timely]
  · simp [checkRules, Nat.lt_of_not_ge order, order]

-- 下列核定日历仅为复算夹具。月底补齐和节假日顺延来自上面的同一个算法。
private def demoCalendar : Calendar where
  isWorkday d :=
    some (!(d == ⟨2026, 1, 31⟩ || d == ⟨2026, 2, 1⟩ ||
      (d.year == 2026 && d.month == 5 && decide (2 ≤ d.day ∧ d.day ≤ 5))))
  rollLimit := 7

private def demoForeign : Route :=
  .foreignFiling ⟨.confirmed, .confirmed, .confirmed, some .sharedTreaty, .confirmed⟩

private def demoExhibition : Route :=
  .exhibition ⟨.confirmed, some .governmentRecognized, .confirmed⟩

private def demoCopy : Document := .foreignCopy ⟨.confirmed, .confirmed, .confirmed, .confirmed, .confirmed⟩

private def demoExhibitionProof : Document :=
  .exhibitionProof ⟨.confirmed, .confirmed, .confirmed, .confirmed, .confirmed⟩

private def demoCase (route : Route) (filing : Date) (proof : FilingRecord) : Case :=
  ⟨route, ⟨2025, 7, 31⟩, filing, .confirmed, proof⟩

private def demoCheck (input : Case) : Result :=
  evaluate .amended2019 (.actual ⟨2026, 6, 1⟩ none) .unverified demoCalendar input

example : (Date.mk 2023 8 31).addMonths 6 = ⟨2024, 2, 29⟩ ∧
    (Date.mk 2099 8 31).addMonths 6 = ⟨2100, 2, 28⟩ := by decide

example : deadline demoCalendar ⟨2025, 7, 31⟩ 6 = some ⟨2026, 2, 2⟩ ∧
    deadline demoCalendar ⟨2026, 2, 2⟩ 3 = some ⟨2026, 5, 6⟩ := by decide

example :
    demoCheck (demoCase demoForeign ⟨2026, 2, 2⟩ (.submitted ⟨2026, 5, 6⟩ demoCopy)) =
      .requirementsMet ∧
    demoCheck (demoCase demoExhibition ⟨2026, 2, 2⟩
      (.submitted ⟨2026, 5, 6⟩ demoExhibitionProof)) = .requirementsMet := by decide

example :
    demoCheck (demoCase demoForeign ⟨2026, 2, 3⟩ (.submitted ⟨2026, 5, 6⟩ demoCopy)) =
      .outsideSixMonthPeriod ∧
    demoCheck (demoCase demoExhibition ⟨2026, 2, 3⟩
      (.submitted ⟨2026, 5, 6⟩ demoExhibitionProof)) = .outsideSixMonthPeriod := by decide

example :
    demoCheck (demoCase demoForeign ⟨2026, 2, 2⟩ (.submitted ⟨2026, 5, 7⟩ demoCopy)) =
      .deemedUnclaimed .evidenceOverdue ∧
    demoCheck (demoCase demoExhibition ⟨2026, 2, 2⟩
      (.submitted ⟨2026, 5, 7⟩ demoExhibitionProof)) =
      .deemedUnclaimed .evidenceOverdue := by decide

example :
    demoCheck (demoCase demoExhibition ⟨2026, 2, 2⟩ (.submitted ⟨2026, 5, 6⟩ demoCopy)) =
      .evidenceRejected ∧
    demoCheck (demoCase demoForeign ⟨2026, 2, 2⟩
      (.submitted ⟨2026, 5, 6⟩ demoExhibitionProof)) = .evidenceRejected := by decide

example :
    demoCheck { demoCase demoExhibition ⟨2026, 2, 2⟩ .unverified with
      declarationAtFiling := .rejected } = .deemedUnclaimed .noWrittenDeclarationAtFiling ∧
    demoCheck (demoCase demoForeign ⟨2026, 2, 2⟩ .unverified) = .pending .evidence := by decide

example :
    let input := demoCase demoExhibition ⟨2026, 2, 2⟩
      (.submitted ⟨2026, 5, 6⟩ demoExhibitionProof)
    evaluate .revised2026 (.actual ⟨2026, 6, 1⟩ none) .confirmed demoCalendar input =
      .pending .edition ∧
    evaluate .revised2026 .comparison .confirmed demoCalendar input = .requirementsMet := by decide

example :
    let input : Case := ⟨demoForeign, ⟨2026, 8, 1⟩, ⟨2027, 1, 1⟩,
      .confirmed, .submitted ⟨2027, 2, 1⟩ demoCopy⟩
    evaluate .revised2026 (.actual ⟨2027, 3, 1⟩ none) .confirmed demoCalendar input =
      .pending .edition := by decide

example :
    let limited : Calendar := ⟨fun d => if d.month ≥ 4 then none else some true, 0⟩
    evaluate .amended2019 .comparison .unverified limited
      (demoCase demoForeign ⟨2026, 2, 3⟩ .unverified) = .outsideSixMonthPeriod ∧
    evaluate .amended2019 .comparison .unverified limited
      { demoCase demoExhibition ⟨2026, 1, 31⟩ .unverified with
        declarationAtFiling := .rejected } = .deemedUnclaimed .noWrittenDeclarationAtFiling := by decide

example : documentCheck demoForeign
    (.foreignCopy ⟨.confirmed, .confirmed, .confirmed, .confirmed, .rejected⟩) = .rejected ∧
    documentCheck demoExhibition
    (.exhibitionProof ⟨.confirmed, .confirmed, .confirmed, .confirmed, .unverified⟩) =
      .unverified := by decide

end CnLaw.Semantics.TrademarkPriority
