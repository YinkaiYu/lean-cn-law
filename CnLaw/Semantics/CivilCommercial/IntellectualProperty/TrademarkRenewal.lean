import CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkCalendar

/-!
Domestic registered trademark renewal. Sources: Trademark Law (2019 amendment) arts.
39–40; Trademark Law (2026 revision) arts. 43–44 and 87; implementing regulations
(State Council Order No. 651) arts. 12 and 33. Calendar and case evidence are inputs.
-/
namespace CnLaw.Semantics.TrademarkRenewal

open CnLaw.Semantics.TrademarkCalendar

def monthIndex (d : Date) : Nat :=
  d.year * 12 + (d.month - 1)

def correspondingDay (index day : Nat) : Date :=
  ⟨index / 12, index % 12 + 1, day⟩

def clampDay (d : Date) : Date :=
  { d with day := min d.day (daysInMonth d.year d.month) }

/-- Article 12(1): the anchor is excluded, and an absent corresponding day is clamped. -/
def nominalFilingDeadline (anchor : Date) (months : Nat) : Date :=
  anchor.addMonths months

/-- Article 12(2): the legal starting day counts. There is no holiday adjustment. -/
def validityLast (start : Date) : Date :=
  let anniversary := correspondingDay (monthIndex start + 120) start.day
  if start.day ≤ daysInMonth anniversary.year anniversary.month then anniversary.previous
  else clampDay anniversary

structure Term where
  first : Date
  last : Date
  deriving DecidableEq, Repr

def initialTerm (approvedRegistration : Date) : Option Term :=
  if approvedRegistration.valid then some ⟨approvedRegistration, validityLast approvedRegistration⟩
  else none

def nextTerm (previousLast : Date) : Term :=
  ⟨previousLast.next, validityLast previousLast.next⟩

theorem initial_term_iff (d : Date) (t : Term) :
    initialTerm d = some t ↔ d.valid = true ∧ t = ⟨d, validityLast d⟩ := by
  by_cases h : d.valid <;> simp [initialTerm, h, eq_comm]

theorem next_term_exact (d : Date) :
    nextTerm d = ⟨d.next, validityLast d.next⟩ := rfl

theorem nominal_deadline_clamps (d : Date) (m : Nat) :
    let a := correspondingDay (monthIndex d + m) d.day
    nominalFilingDeadline d m = { a with day := min d.day (daysInMonth a.year a.month) } := rfl

theorem validity_corresponding_day (d : Date)
    (h : d.day ≤ daysInMonth (correspondingDay (monthIndex d + 120) d.day).year
      (correspondingDay (monthIndex d + 120) d.day).month) :
    validityLast d = (correspondingDay (monthIndex d + 120) d.day).previous := by
  simp [validityLast, h]

theorem validity_missing_day (d : Date)
    (h : daysInMonth (correspondingDay (monthIndex d + 120) d.day).year
      (correspondingDay (monthIndex d + 120) d.day).month < d.day) :
    validityLast d = clampDay (correspondingDay (monthIndex d + 120) d.day) := by
  simp [validityLast, Nat.not_le.mpr h]

inductive Workday where
  | working | holiday | unknown
  deriving DecidableEq, Repr

/-- Use a verified work calendar, including adjusted working days. The bound supplies the
maximum number of consecutive holiday days the caller can verify. -/
def filingDeadline (calendar : Date → Workday) (nominal : Date) (coveredDays : Nat) :
    Option Date :=
  match calendar nominal with
  | .working => some nominal
  | .unknown => none
  | .holiday =>
      match coveredDays with
      | 0 => none
      | n + 1 => filingDeadline calendar nominal.next n

theorem deadline_on_workday (calendar : Date → Workday) (d : Date) (n : Nat)
    (h : calendar d = .working) :
    filingDeadline calendar d n = some d := by
  cases n <;> simp [filingDeadline, h]

theorem deadline_unknown (calendar : Date → Workday) (d : Date) (n : Nat)
    (h : calendar d = .unknown) :
    filingDeadline calendar d n = none := by
  cases n <;> simp [filingDeadline, h]

theorem deadline_after_holiday (calendar : Date → Workday) (d : Date) (n : Nat)
    (h : calendar d = .holiday) :
    filingDeadline calendar d (n + 1) = filingDeadline calendar d.next n := by
  simp [filingDeadline, h]

theorem deadline_holiday_at_coverage_limit (calendar : Date → Workday) (d : Date)
    (h : calendar d = .holiday) :
    filingDeadline calendar d 0 = none := by simp [filingDeadline, h]

theorem resolved_deadline_is_workday (calendar : Date → Workday) (d result : Date) (n : Nat)
    (h : filingDeadline calendar d n = some result) : calendar result = .working := by
  induction n generalizing d with
  | zero =>
    cases status : calendar d <;> simp [filingDeadline, status] at h
    simpa [← h] using status
  | succ n ih =>
    cases status : calendar d <;> simp [filingDeadline, status] at h
    · simpa [← h] using status
    · exact ih d.next h

inductive Edition where
  | amended2019 | revised2026
  deriving DecidableEq, Repr

def amendmentStart : Date := ⟨2019, 11, 1⟩

def revisionStart : Date := ⟨2027, 1, 1⟩

/-- Text in force on a given day within the two modeled editions. -/
def textEdition (d : Date) : Option Edition :=
  if !d.valid || d.key < amendmentStart.key then none
  else if d.key < revisionStart.key then some .amended2019
  else some .revised2026

/-- A supplied edition for a span crossing the revision boundary represents a separately
verified transition basis. Article 87(2) preserves earlier registrations. -/
def caseEdition (first through : Date) (verifiedTransition : Option Edition) : Option Edition :=
  if through.key < first.key then none
  else
    match textEdition first, textEdition through with
    | some .amended2019, some .amended2019 => some .amended2019
    | some .revised2026, some .revised2026 => some .revised2026
    | some .amended2019, some .revised2026 => verifiedTransition
    | _, _ => none

theorem revised_text_before_start (d : Date) (h : d.key < revisionStart.key) :
    textEdition d ≠ some .revised2026 := by
  simp [textEdition, h]

theorem revised_text_on_or_after_start (d : Date) (valid : d.valid = true)
    (h : revisionStart.key ≤ d.key) : textEdition d = some .revised2026 := by
  have order : amendmentStart.key ≤ d.key := Nat.le_trans (by decide) h
  simp [textEdition, valid, Nat.not_lt.mpr h, Nat.not_lt.mpr order]

theorem crossing_needs_transition (first through : Date)
    (old : textEdition first = some .amended2019) (new : textEdition through = some .revised2026) :
    caseEdition first through none = none := by
  simp [caseEdition, old, new]

theorem crossing_uses_verified_transition (first through : Date) (edition : Edition)
    (order : first.key ≤ through.key)
    (old : textEdition first = some .amended2019) (new : textEdition through = some .revised2026) :
    caseEdition first through (some edition) = some edition := by
  simp [caseEdition, Nat.not_lt.mpr order, old, new]

structure Windows where
  normalOpens : Date
  normalCloses : Date
  graceCloses : Date
  deriving DecidableEq, Repr

/-- Take the date twelve calendar months before the next term's first day, clamping an
absent corresponding day. The last day of the current term is the procedural grace anchor. -/
def normalOpening (previousLast : Date) : Date :=
  let next := previousLast.next
  clampDay (correspondingDay (monthIndex next - 12) next.day)

/-- Apply the procedural calendar to both closing dates, leaving the prior term untouched. -/
def renewalWindows (calendar : Date → Workday) (coveredDays : Nat) (previousLast : Date) :
    Option Windows := do
  if !previousLast.valid then none else
    let opens := normalOpening previousLast
    let normal ← filingDeadline calendar previousLast coveredDays
    let grace ← filingDeadline calendar (nominalFilingDeadline previousLast 6) coveredDays
    if opens.key ≤ previousLast.key ∧ previousLast.key ≤ normal.key ∧ normal.key ≤ grace.key
    then some ⟨opens, normal, grace⟩
    else none

theorem windows_invalid_last (calendar : Date → Workday) (n : Nat) (d : Date)
    (h : d.valid = false) : renewalWindows calendar n d = none := by
  simp [renewalWindows, h]

theorem windows_exact (calendar : Date → Workday) (n : Nat) (d : Date) (w : Windows) :
    renewalWindows calendar n d = some w ↔
      d.valid = true ∧ w.normalOpens = normalOpening d ∧
        filingDeadline calendar d n = some w.normalCloses ∧
        filingDeadline calendar (nominalFilingDeadline d 6) n = some w.graceCloses ∧
        w.normalOpens.key ≤ d.key ∧ d.key ≤ w.normalCloses.key ∧
        w.normalCloses.key ≤ w.graceCloses.key := by
  cases w with
  | mk opens normal grace =>
    by_cases valid : d.valid <;> simp [renewalWindows, valid]
    cases filingDeadline calendar d n <;>
      cases filingDeadline calendar (nominalFilingDeadline d 6) n <;> simp
    constructor
    · rintro ⟨h, rfl, rfl, rfl⟩
      exact ⟨rfl, rfl, rfl, h⟩
    · rintro ⟨rfl, rfl, rfl, h⟩
      exact ⟨h, rfl, rfl, rfl⟩

inductive FilingWindow where
  | before | normal | grace | after
  deriving DecidableEq, Repr

def filingWindow (w : Windows) (d : Date) : FilingWindow :=
  if d.key < w.normalOpens.key then .before
  else if d.key ≤ w.normalCloses.key then .normal
  else if d.key ≤ w.graceCloses.key then .grace
  else .after

theorem before_window_iff (w : Windows) (d : Date) :
    filingWindow w d = .before ↔ d.key < w.normalOpens.key := by
  by_cases h₁ : d.key < w.normalOpens.key <;>
    by_cases h₂ : d.key ≤ w.normalCloses.key <;>
    by_cases h₃ : d.key ≤ w.graceCloses.key <;> simp [filingWindow, h₁, h₂, h₃]

theorem normal_window_iff (w : Windows) (d : Date) :
    filingWindow w d = .normal ↔ w.normalOpens.key ≤ d.key ∧ d.key ≤ w.normalCloses.key := by
  by_cases h₁ : d.key < w.normalOpens.key <;>
    by_cases h₂ : d.key ≤ w.normalCloses.key <;>
    by_cases h₃ : d.key ≤ w.graceCloses.key <;> simp [filingWindow, h₁, h₂, h₃] <;> omega

theorem grace_window_iff (w : Windows) (d : Date) :
    filingWindow w d = .grace ↔
      w.normalOpens.key ≤ d.key ∧ w.normalCloses.key < d.key ∧ d.key ≤ w.graceCloses.key := by
  by_cases h₁ : d.key < w.normalOpens.key <;>
    by_cases h₂ : d.key ≤ w.normalCloses.key <;>
    by_cases h₃ : d.key ≤ w.graceCloses.key <;> simp [filingWindow, h₁, h₂, h₃] <;> omega

theorem after_window_iff (w : Windows) (d : Date) :
    filingWindow w d = .after ↔
      w.normalOpens.key ≤ d.key ∧ w.normalCloses.key < d.key ∧ w.graceCloses.key < d.key := by
  by_cases h₁ : d.key < w.normalOpens.key <;>
    by_cases h₂ : d.key ≤ w.normalCloses.key <;>
    by_cases h₃ : d.key ≤ w.graceCloses.key <;> simp [filingWindow, h₁, h₂, h₃] <;> omega

inductive GraceGrant where
  | granted | denied | unverified
  deriving DecidableEq, Repr

inductive Procedure where
  | notHandled
  | underReview
  | unknown
  /-- Confirmed date of handling for timeliness purposes. Supplementation requires
  verification if it is unclear which procedural date counts. -/
  | handled (day : Date)
  deriving DecidableEq, Repr

inductive Approval where
  | approved | rejected | pending | unknown
  deriving DecidableEq, Repr

inductive Route where
  | normal | grace
  deriving DecidableEq, Repr

inductive Outcome where
  | beforeWindow | outsideWindow | noHandlingYet | graceDenied | graceReview
  | procedureReview | approvalPending | approvalUnknown | rejected | cancellationCondition
  | editionReview | calendarReview | inconsistentFacts
  | renewed (edition : Edition) (route : Route) (term : Term)
  deriving DecidableEq, Repr

/-- Assessment facts as of the stated date. A confirmed filing deadline remains distinct
from the previous last day. -/
structure Case where
  previousLast : Date
  asOf : Date
  grace : GraceGrant
  procedure : Procedure
  approval : Approval
  verifiedTransition : Option Edition := none
  /-- Independent confirmation that the modeled calendar rules apply under the revised text. -/
  revisedCalendarConfirmed : Bool := false
  deriving DecidableEq, Repr

private def decideApproval (c : Case) (edition : Edition) (route : Route) : Outcome :=
  match c.approval with
  | .approved => .renewed edition route (nextTerm c.previousLast)
  | .rejected => .rejected
  | .pending => .approvalPending
  | .unknown => .approvalUnknown

private def unhandledAfterNormal (grace : GraceGrant) (pastDeadline : Bool) : Outcome :=
  match grace with
  | .denied => .graceDenied
  | .unverified => .graceReview
  | .granted => if pastDeadline then .cancellationCondition else .noHandlingYet

/-- Assess procedural facts with independently resolved edition and deadlines. -/
def assessProcedure (c : Case) (edition : Edition) (w : Windows) : Outcome :=
  match c.procedure with
  | .notHandled =>
    if c.approval = .approved then .inconsistentFacts
    else
      match filingWindow w c.asOf with
      | .before => .beforeWindow
      | .normal => .noHandlingYet
      | .grace => unhandledAfterNormal c.grace false
      | .after => unhandledAfterNormal c.grace true
  | .underReview | .unknown => .procedureReview
  | .handled d =>
    if !d.valid || c.asOf.key < d.key then .inconsistentFacts
    else
      match filingWindow w d with
      | .before => .beforeWindow
      | .after => .outsideWindow
      | .normal => decideApproval c edition .normal
      | .grace =>
        match c.grace with
        | .granted => decideApproval c edition .grace
        | .denied => .graceDenied
        | .unverified => .graceReview

/-- Use the observation day alone before the window opens. Thereafter the edition
envelope starts at the opening of the window. -/
def Case.firstRelevant (c : Case) : Date :=
  let opens := normalOpening c.previousLast
  if c.asOf.key < opens.key then c.asOf else opens

/-- For an already handled case, stop as soon as the ordinary window is
decisive. The repeated endpoints are lower bounds used only in this comparison.
Use renewalWindows for the actual pair of adjusted deadlines. -/
def windowsForCase (calendar : Date → Workday) (n : Nat) (c : Case) : Option Windows := do
  let opens := normalOpening c.previousLast
  match c.procedure with
  | .handled d =>
    if d.key ≤ c.previousLast.key then
      some ⟨opens, c.previousLast, c.previousLast⟩
    else
      let normal ← filingDeadline calendar c.previousLast n
      if d.key ≤ normal.key then some ⟨opens, normal, normal⟩
      else renewalWindows calendar n c.previousLast
  | _ => renewalWindows calendar n c.previousLast

theorem ordinary_handling_independent_of_grace_calendar (calendar : Date → Workday)
    (n : Nat) (c : Case) (d : Date) (handled : c.procedure = .handled d)
    (byExpiry : d.key ≤ c.previousLast.key) :
    windowsForCase calendar n c =
      some ⟨normalOpening c.previousLast, c.previousLast, c.previousLast⟩ := by
  simp [windowsForCase, handled, byExpiry]

def assess (calendar : Date → Workday) (coveredDays : Nat) (c : Case) : Outcome :=
  if !c.previousLast.valid || !c.asOf.valid then .inconsistentFacts
  else
    match caseEdition c.firstRelevant c.asOf c.verifiedTransition with
    | none => .editionReview
    | some edition =>
      if edition = .revised2026 ∧ !c.revisedCalendarConfirmed then .calendarReview
      else
        match windowsForCase calendar coveredDays c with
        | none => .calendarReview
        | some w => assessProcedure c edition w

theorem normal_renewal (c : Case) (edition : Edition) (w : Windows) (d : Date)
    (handled : c.procedure = .handled d) (valid : d.valid = true)
    (observed : d.key ≤ c.asOf.key) (timely : filingWindow w d = .normal)
    (approved : c.approval = .approved) :
    assessProcedure c edition w = .renewed edition .normal (nextTerm c.previousLast) := by
  simp [assessProcedure, decideApproval, handled, valid, Nat.not_lt.mpr observed, timely, approved]

theorem grace_renewal (c : Case) (edition : Edition) (w : Windows) (d : Date)
    (handled : c.procedure = .handled d) (valid : d.valid = true)
    (observed : d.key ≤ c.asOf.key) (timely : filingWindow w d = .grace)
    (granted : c.grace = .granted) (approved : c.approval = .approved) :
    assessProcedure c edition w = .renewed edition .grace (nextTerm c.previousLast) := by
  simp [assessProcedure, decideApproval, handled, valid, Nat.not_lt.mpr observed, timely, granted,
    approved]

theorem grace_handling_without_grant (c : Case) (edition : Edition) (w : Windows) (d : Date)
    (handled : c.procedure = .handled d) (valid : d.valid = true)
    (observed : d.key ≤ c.asOf.key) (timely : filingWindow w d = .grace)
    (notGranted : c.grace ≠ .granted) :
    assessProcedure c edition w =
      if c.grace = .denied then .graceDenied else .graceReview := by
  cases grant : c.grace <;>
    simp_all [assessProcedure, Nat.not_lt.mpr observed]

theorem procedural_review (c : Case) (edition : Edition) (w : Windows)
    (pending : c.procedure = .underReview ∨ c.procedure = .unknown) :
    assessProcedure c edition w = .procedureReview := by
  rcases pending with h | h <;> simp [assessProcedure, h]

theorem invalid_or_future_handling (c : Case) (edition : Edition) (w : Windows) (d : Date)
    (handled : c.procedure = .handled d) (invalid : d.valid = false ∨ c.asOf.key < d.key) :
    assessProcedure c edition w = .inconsistentFacts := by
  rcases invalid with h | h <;> simp [assessProcedure, handled, h]

theorem procedure_renewed_iff (c : Case) (edition issued : Edition) (w : Windows)
    (route : Route) (t : Term) :
    assessProcedure c edition w = .renewed issued route t ↔
      issued = edition ∧ t = nextTerm c.previousLast ∧ c.approval = .approved ∧
        ∃ d, c.procedure = .handled d ∧ d.valid = true ∧ d.key ≤ c.asOf.key ∧
          ((route = .normal ∧ filingWindow w d = .normal) ∨
            (route = .grace ∧ filingWindow w d = .grace ∧ c.grace = .granted)) := by
  constructor
  · intro h
    cases proc : c.procedure with
    | underReview | unknown => simp [assessProcedure, proc] at h
    | notHandled =>
      cases appr : c.approval <;> cases timing : filingWindow w c.asOf <;>
        cases grant : c.grace <;> simp [assessProcedure, unhandledAfterNormal, proc, appr, timing,
          grant] at h
    | handled d =>
      by_cases vd : d.valid
      · by_cases order : d.key ≤ c.asOf.key
        · cases timing : filingWindow w d with
          | before | after =>
            simp [assessProcedure, proc, vd, Nat.not_lt.mpr order, timing] at h
          | normal =>
            cases appr : c.approval <;>
              simp [assessProcedure, proc, vd, Nat.not_lt.mpr order, timing, decideApproval, appr] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, d, rfl, vd, order, Or.inl ⟨rfl, timing⟩⟩
          | grace =>
            cases grant : c.grace <;> cases appr : c.approval <;>
              simp [assessProcedure, proc, vd, Nat.not_lt.mpr order, timing, grant, decideApproval,
                appr] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            exact ⟨rfl, rfl, rfl, d, rfl, vd, order, Or.inr ⟨rfl, timing, rfl⟩⟩
        · simp [assessProcedure, proc, Nat.lt_of_not_ge order] at h
      · simp [assessProcedure, proc, vd] at h
  · rintro ⟨rfl, rfl, approved, d, handled, valid, order, timely | timely⟩
    · obtain ⟨rfl, normal⟩ := timely
      exact normal_renewal c issued w d handled valid order normal approved
    · obtain ⟨rfl, grace, granted⟩ := timely
      exact grace_renewal c issued w d handled valid order grace granted approved

theorem cancellation_condition_iff (c : Case) (edition : Edition) (w : Windows) :
    assessProcedure c edition w = .cancellationCondition ↔
      c.procedure = .notHandled ∧ c.approval ≠ .approved ∧ c.grace = .granted ∧
        filingWindow w c.asOf = .after := by
  constructor
  · intro h
    cases proc : c.procedure with
    | underReview | unknown => simp [assessProcedure, proc] at h
    | handled d =>
      by_cases valid : d.valid <;> by_cases future : c.asOf.key < d.key <;>
        cases timing : filingWindow w d <;> cases grant : c.grace <;>
        cases approved : c.approval <;>
        simp [assessProcedure, decideApproval, proc, valid, future, timing, grant, approved] at h
    | notHandled =>
      by_cases approved : c.approval = .approved
      · simp [assessProcedure, proc, approved] at h
      · cases timing : filingWindow w c.asOf with
        | before | normal => simp [assessProcedure, proc, approved, timing] at h
        | grace =>
          cases grant : c.grace <;>
            simp [assessProcedure, unhandledAfterNormal, proc, approved, timing, grant] at h
        | after =>
          cases grant : c.grace <;> simp_all [assessProcedure, unhandledAfterNormal]
  · rintro ⟨proc, approved, grant, timing⟩
    simp [assessProcedure, unhandledAfterNormal, proc, approved, grant, timing]

theorem assess_invalid_input (calendar : Date → Workday) (n : Nat) (c : Case)
    (invalid : c.previousLast.valid = false ∨ c.asOf.valid = false) :
    assess calendar n c = .inconsistentFacts := by
  rcases invalid with h | h <;> simp [assess, h]

theorem assess_edition_review (calendar : Date → Workday) (n : Nat) (c : Case)
    (prevValid : c.previousLast.valid = true) (asOfValid : c.asOf.valid = true)
    (missing : caseEdition c.firstRelevant c.asOf c.verifiedTransition = none) :
    assess calendar n c = .editionReview := by simp [assess, prevValid, asOfValid, missing]

theorem assess_calendar_review (calendar : Date → Workday) (n : Nat) (c : Case) (edition : Edition)
    (prevValid : c.previousLast.valid = true) (asOfValid : c.asOf.valid = true)
    (resolved : caseEdition c.firstRelevant c.asOf c.verifiedTransition = some edition)
    (missing : (edition = .revised2026 ∧ c.revisedCalendarConfirmed = false) ∨
      windowsForCase calendar n c = none) :
    assess calendar n c = .calendarReview := by
  rcases missing with h | h
  · simp [assess, prevValid, asOfValid, resolved, h.1, h.2]
  · simp [assess, prevValid, asOfValid, resolved, h]

theorem assess_renewal_iff (calendar : Date → Workday) (n : Nat) (c : Case)
    (edition : Edition) (route : Route) (t : Term) :
    assess calendar n c = .renewed edition route t ↔
      c.previousLast.valid = true ∧ c.asOf.valid = true ∧
        caseEdition c.firstRelevant c.asOf c.verifiedTransition = some edition ∧
        (edition = .revised2026 → c.revisedCalendarConfirmed = true) ∧
        ∃ w, windowsForCase calendar n c = some w ∧
          assessProcedure c edition w = .renewed edition route t := by
  constructor
  · intro h
    have previousValid : c.previousLast.valid = true := by
      by_cases vd : c.previousLast.valid
      · exact vd
      · simp [assess, vd] at h
    have observationValid : c.asOf.valid = true := by
      by_cases vd : c.asOf.valid
      · exact vd
      · simp [assess, vd] at h
    cases selected : caseEdition c.firstRelevant c.asOf c.verifiedTransition with
    | none => simp [assess, previousValid, observationValid, selected] at h
    | some resolved =>
      by_cases blocked : resolved = .revised2026 ∧ c.revisedCalendarConfirmed = false
      · simp [assess, previousValid, observationValid, selected, blocked] at h
      · cases hw : windowsForCase calendar n c with
        | none => simp [assess, previousValid, observationValid, selected, blocked, hw] at h
        | some w =>
          simp [assess, previousValid, observationValid, selected, blocked, hw] at h
          have sameEdition := ((procedure_renewed_iff c resolved edition w route t).mp h).1
          subst edition
          refine ⟨previousValid, observationValid, rfl, ?_, w, rfl, h⟩
          intro revised
          cases confirmed : c.revisedCalendarConfirmed
          · exact False.elim (blocked ⟨revised, confirmed⟩)
          · rfl
  · rintro ⟨previousValid, observationValid, selected, confirmed, w, hw, renewed⟩
    have unblocked : ¬ (edition = .revised2026 ∧ c.revisedCalendarConfirmed = false) := by
      rintro ⟨revised, missing⟩
      simp [missing] at confirmed
      exact confirmed revised
    simp [assess, previousValid, observationValid, selected, unblocked, hw, renewed]

theorem renewed_terms_always_contiguous (calendar : Date → Workday) (n : Nat) (c : Case)
    (edition : Edition) (route : Route) (t : Term)
    (renewed : assess calendar n c = .renewed edition route t) :
    t.first = c.previousLast.next ∧ t.last = validityLast c.previousLast.next := by
  obtain ⟨_, _, _, _, w, _, h⟩ := (assess_renewal_iff calendar n c edition route t).mp renewed
  have exactTerm := ((procedure_renewed_iff c edition edition w route t).mp h).2.1
  simp [exactTerm, nextTerm]

private def examplePreviousLast : Date := ⟨2030, 6, 30⟩

/-- Hypothetical calendar for future rule checks. -/
private def exampleCalendar (d : Date) : Workday :=
  if d = examplePreviousLast then .holiday else .working

private def exampleCase (handled : Date) : Case where
  previousLast := examplePreviousLast
  asOf := ⟨2031, 1, 2⟩
  grace := .granted
  procedure := .handled handled
  approval := .approved
  revisedCalendarConfirmed := true

example :
    renewalWindows exampleCalendar 1 examplePreviousLast =
      some ⟨⟨2029, 7, 1⟩, ⟨2030, 7, 1⟩, ⟨2030, 12, 30⟩⟩ := by decide

example :
    assess exampleCalendar 1 (exampleCase ⟨2029, 7, 1⟩) =
      .renewed .revised2026 .normal ⟨⟨2030, 7, 1⟩, ⟨2040, 6, 30⟩⟩ := by decide

example :
    assess exampleCalendar 1 (exampleCase ⟨2030, 12, 30⟩) =
      .renewed .revised2026 .grace ⟨⟨2030, 7, 1⟩, ⟨2040, 6, 30⟩⟩ := by decide

example : assess exampleCalendar 1 (exampleCase ⟨2029, 6, 30⟩) = .beforeWindow := by decide

example : assess exampleCalendar 1 (exampleCase ⟨2030, 12, 31⟩) = .outsideWindow := by decide

example :
    assess exampleCalendar 1 { exampleCase ⟨2030, 12, 30⟩ with grace := .unverified } =
      .graceReview := by decide

example :
    assess exampleCalendar 1 { exampleCase ⟨2030, 12, 30⟩ with grace := .denied } =
      .graceDenied := by decide

example :
    assess exampleCalendar 1 { exampleCase ⟨2030, 12, 30⟩ with approval := .pending } =
      .approvalPending := by decide

example :
    assess exampleCalendar 1 { exampleCase ⟨2030, 12, 30⟩ with procedure := .underReview } =
      .procedureReview := by decide

example :
    assess exampleCalendar 1
      { exampleCase ⟨2030, 12, 30⟩ with
        approval := .unknown, procedure := .notHandled, asOf := ⟨2030, 12, 30⟩ } =
      .noHandlingYet := rfl

example :
    assess exampleCalendar 1
      { exampleCase ⟨2030, 12, 30⟩ with
        approval := .unknown, procedure := .notHandled, asOf := ⟨2030, 12, 31⟩ } =
      .cancellationCondition := rfl

example :
    assess exampleCalendar 1
      { exampleCase ⟨2027, 1, 1⟩ with previousLast := ⟨2027, 6, 30⟩, asOf := ⟨2027, 7, 1⟩ } =
      .editionReview := by decide

example :
    assess exampleCalendar 1 { exampleCase ⟨2030, 12, 30⟩ with revisedCalendarConfirmed := false } =
      .calendarReview := by decide

example :
    assess (fun _ => .unknown) 1 (exampleCase ⟨2030, 12, 30⟩) = .calendarReview := by decide

example :
    assess exampleCalendar 1 (exampleCase ⟨2030, 2, 29⟩) = .inconsistentFacts := by decide

example : nominalFilingDeadline ⟨2030, 8, 31⟩ 6 = ⟨2031, 2, 28⟩ := by decide

example : validityLast ⟨2028, 2, 29⟩ = ⟨2038, 2, 28⟩ := by decide

example : validityLast ⟨2028, 3, 1⟩ = ⟨2038, 2, 28⟩ := by decide

example : textEdition ⟨2026, 12, 31⟩ = some .amended2019 := by decide

example : textEdition revisionStart = some .revised2026 := by decide

example : assess (fun _ => .unknown) 0 (exampleCase ⟨2030, 6, 28⟩) =
    .renewed .revised2026 .normal ⟨⟨2030, 7, 1⟩, ⟨2040, 6, 30⟩⟩ := by decide

example : assess (fun d => if d.month = 12 then .unknown else exampleCalendar d) 1
    (exampleCase ⟨2030, 7, 1⟩) =
    .renewed .revised2026 .normal ⟨⟨2030, 7, 1⟩, ⟨2040, 6, 30⟩⟩ := by decide

end CnLaw.Semantics.TrademarkRenewal
