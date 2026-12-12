import Std.Time.Date.PlainDate
import CnLaw.Semantics.CivilCommercial.GeneralProvisions.CivilTimeLimits

/-! Enterprise Bankruptcy Law art. 40 and SPC Bankruptcy Interpretation II arts. 41–43, 46.
Dates use Gregorian calendar days. Proceedings assume mutual obligations and the filed
case's jurisdiction; an unproved fact or outstanding objection can remain unresolved. -/
namespace CnLaw.Semantics.InsolvencySetoff
open Std.Time

abbrev Day := Int

inductive Eligibility where | admissible | barred | needsEvidence
  deriving DecidableEq, Repr

inductive Acquisition where | burdensDebt | acquiresClaim
  deriving DecidableEq, Repr

/-- Evidence at the time of one transaction under Art. 40(2) or (3). -/
structure KnowledgeFacts where
  aware : Option Bool
  statutoryCause : Option Bool
  cause : Option Day
  atAnniversary : Option Bool := none
  deriving Repr

/-- Both Art. 40(2) and (3) use the petition date for the older cause.
`aware` means knowing of inability to pay due debts or of a petition at the time the debt was
incurred / the claim acquired. The legal characterisation of a cause exactly on the anniversary is supplied if established. -/
def knowledgeBar (_side : Acquisition) (petition : PlainDate) (aware statutory : Option Bool)
    (cause : Option Day) (atAnniversary : Option Bool) : Eligibility := Id.run do
  if aware == some false || statutory == some true then return .admissible
  let cut := (petition.subYearsClip 1).toEpochDay.val
  if let some d := cause then
    if d < cut || (d == cut && atAnniversary == some true) then return .admissible
    if d == cut && atAnniversary.isNone then return .needsEvidence
    if aware == some true && statutory == some false then return .barred
  return .needsEvidence

/-- Whether a fact preceded acceptance may require the order within the same day. -/
inductive Sequence where | before | after | unknown
  deriving DecidableEq, Repr

structure ClaimFacts where
  petition : PlainDate
  owesAtAcceptance : Sequence
  acquiredThirdPartyClaimAfterAcceptance : Option Bool
  onIncurring : KnowledgeFacts
  onAcquisition : KnowledgeFacts

/-- An established bar in either transaction controls the ordinary route. -/
def combineKnowledge (onIncurring onAcquisition : Eligibility) : Eligibility :=
  match onIncurring, onAcquisition with
  | .barred, _ | _, .barred => .barred
  | .admissible, .admissible => .admissible
  | _, _ => .needsEvidence

def eligible (facts : ClaimFacts) : Eligibility :=
  let assess := fun side (k : KnowledgeFacts) =>
    knowledgeBar side facts.petition k.aware k.statutoryCause k.cause k.atAnniversary
  let knowledge := combineKnowledge (assess .burdensDebt facts.onIncurring) (assess .acquiresClaim facts.onAcquisition)
  match facts.owesAtAcceptance, facts.acquiredThirdPartyClaimAfterAcceptance, knowledge with
  | .after, _, _ | _, some true, _ | _, _, .barred => .barred
  | .before, some false, .admissible => .admissible
  | _, _, _ => .needsEvidence

inductive Actor where | creditor | administrator
  deriving DecidableEq, Repr

def initiation (actor : Actor) (benefit : Option Bool) : Eligibility :=
  match actor, benefit with
  | .creditor, _ | .administrator, some true => .admissible
  | .administrator, some false => .barred
  | .administrator, none => .needsEvidence

inductive Ground where
  | debtorDebtNotDue | creditorDebtNotDue | unlikePerformance
  | unpaidCapital | withdrawnCapital | abusiveShareholderDebt | other
  deriving DecidableEq, Repr

/-- Effect of this particular objection; independent prohibitions are still checked. -/
def objectionSupported : Ground → Option Bool
  | .debtorDebtNotDue | .creditorDebtNotDue | .unlikePerformance => some false
  | .unpaidCapital | .withdrawnCapital | .abusiveShareholderDebt => some true
  | .other => none

inductive Term where | agreed (last : Day) | statutory | unknown
  deriving DecidableEq, Repr

/-- A known holiday adjustment is in days beyond the corresponding calendar date.
The agreed date is the established last day after applicable adjustments. -/
def filingLimit (notice : PlainDate) (term : Term) (holidayExtension : Option Nat) : Option Day :=
  match term with
  | .agreed last => if notice.toEpochDay.val ≤ last then some last else none
  | .statutory => holidayExtension.map (fun n => (notice.addMonthsClip 3).toEpochDay.val + n)
  | .unknown => none

inductive Objection where
  | noneAfterReview | unreviewed
  | noSuitAfterCheck (ground : Option Ground) | filingUnverified (ground : Option Ground)
  | filed (filing : Day) (afterClosing excuse : Option Bool) (ground : Option Ground)
  deriving DecidableEq, Repr

inductive Judgment where | dismissed (day : Day) | upheld (day : Day)
  deriving DecidableEq, Repr

inductive Effect where
  | effective (day : Day) | prematureNotice | timeBarredObjection
  | objectionWithoutSuit (groundSupported : Option Bool) | judicialReview (groundSupported : Option Bool)
  | invalid | unresolved
  deriving DecidableEq, Repr

/-- Dates concern court acceptance and administrator receipt, separately from
incurring the debt. Only same-day events need independent evidence of their order. -/
structure NoticeReceipt where
  acceptance : Option Day
  received : Option Day
  sameDayOrder : Sequence := .unknown
  deriving Repr

def receiptOrder (record : NoticeReceipt) : Sequence :=
  match record.acceptance, record.received with
  | some a, some d => if d < a then .before else if a < d then .after else record.sameDayOrder
  | _, _ => .unknown

/-- Convert signed epoch days to offsets only after checking chronology.
Receipt maps to 1 so an agreed same-day deadline also admits a closing time. -/
private def filingLate (notice last filing : Day) (afterClosing : Option Bool) : Option Bool :=
  if filing < notice ∨ last < notice then none else
  CivilTimeLimits.afterCutoff 0 ((last - notice).toNat + 1) ((filing - notice).toNat + 1) afterClosing

private def reviewObjection (notice : Day) (limit : Option Day) : Objection → Effect
  | .noneAfterReview => .effective notice
  | .noSuitAfterCheck ground => .objectionWithoutSuit (ground.bind objectionSupported)
  | .filed day clock excuse ground =>
    match limit.bind (fun last => filingLate notice last day clock) with
    | some false => .judicialReview (ground.bind objectionSupported)
    | some true => match excuse with
      | some true => .judicialReview (ground.bind objectionSupported)
      | some false => .timeBarredObjection
      | none => .unresolved
    | none => .unresolved
  | .filingUnverified _ => .unresolved
  | .unreviewed => .unresolved

/-- A separately established final judgment determines the result. Check it
against the receipt, any verified filing date and evidence that no suit existed. -/
private def judgmentEffect (notice : Day) (objection : Objection) (judgment : Judgment) : Effect :=
  let (day, outcome) := match judgment with
    | .dismissed j => (j, Effect.effective notice)
    | .upheld j => (j, Effect.invalid)
  if day < notice then .unresolved else
  match objection with
  | .noneAfterReview | .noSuitAfterCheck _ => .unresolved
  | .filed filed _ _ _ => if filed < notice ∨ day < filed then .unresolved else outcome
  | .unreviewed | .filingUnverified _ => outcome

/-- Art. 42 applies to a creditor's notice received by the administrator after
acceptance. A premature notice establishes no effective date on this route. -/
def effectiveness (receipt : NoticeReceipt) (limit : Option Day) (objection : Objection)
    (judgment : Option Judgment := none) : Effect :=
  match receiptOrder receipt, receipt.received with
  | .before, _ => .prematureNotice
  | .after, some day => match judgment with
    | some decision => judgmentEffect day objection decision
    | none => reviewObjection day limit objection
  | _, _ => .unresolved

def examine (claim : ClaimFacts) (actor : Actor) (benefit : Option Bool)
    (receipt : NoticeReceipt) (limit : Option Day) (objection : Objection)
    (judgment : Option Judgment := none) : Effect :=
  match eligible claim, initiation actor benefit, actor with
  | .barred, _, _ | _, .barred, _ => .invalid
  | .admissible, .admissible, .creditor =>
    if receipt.acceptance.any (· < claim.petition.toEpochDay.val) then .unresolved
    else effectiveness receipt limit objection judgment
  | _, _, _ => .unresolved

theorem after_acceptance_bars (facts : ClaimFacts) :
    eligible { facts with acquiredThirdPartyClaimAfterAcceptance := some true } = .barred := by
  cases facts with | mk p s third inc acq => cases s <;> rfl

theorem statutory_cause_exception (side : Acquisition) (petition : PlainDate)
    (aware anniversary : Option Bool) (cause : Option Day) :
    knowledgeBar side petition aware (some true) cause anniversary = .admissible := by
  simp [knowledgeBar]

theorem older_cause_exception (side : Acquisition) (petition : PlainDate) (d : Day)
    (h : d < (petition.subYearsClip 1).toEpochDay.val) :
    knowledgeBar side petition (some true) (some false) (some d) none = .admissible := by
  simp [knowledgeBar, h]

private def ordinaryClaim : ClaimFacts :=
  let noKnowledge : KnowledgeFacts := ⟨some false, none, none, none⟩
  ⟨PlainDate.ofYearMonthDayClip 1970 1 1, .before, some false, noKnowledge, noKnowledge⟩

theorem timing_changes_eligibility :
    eligible ordinaryClaim = .admissible ∧
    eligible { ordinaryClaim with acquiredThirdPartyClaimAfterAcceptance := some true } = .barred ∧
    eligible { ordinaryClaim with owesAtAcceptance := .unknown } = .needsEvidence := by decide

theorem known_recent_cause_example :
    let cause := fun (m : Month.Ordinal) (d : Std.Time.Day.Ordinal) =>
      (PlainDate.ofYearMonthDayClip 2024 m d).toEpochDay.val
    let recent : KnowledgeFacts := ⟨some true, some false, some (cause 6 2), none⟩
    let older : KnowledgeFacts := ⟨some true, some false, some (cause 5 31), none⟩
    let boundary : KnowledgeFacts := ⟨some true, some false, some (cause 6 1), none⟩
    let check := fun inc acq => eligible { ordinaryClaim with
      petition := PlainDate.ofYearMonthDayClip 2025 6 1, onIncurring := inc, onAcquisition := acq }
    check recent older = .barred ∧ check older recent = .barred ∧
    check recent boundary = .barred ∧ check boundary recent = .barred ∧
    check older boundary = .needsEvidence ∧ check boundary older = .needsEvidence ∧
    check older older = .admissible := by decide

theorem initiator_benefit (b : Option Bool) :
    initiation .creditor b = .admissible ∧ initiation .administrator none = .needsEvidence := by
  constructor <;> rfl

theorem no_ordinary_ground :
    objectionSupported .unlikePerformance = some false ∧
    objectionSupported .creditorDebtNotDue = some false ∧
    objectionSupported .debtorDebtNotDue = some false ∧
    objectionSupported .unpaidCapital = some true ∧
    objectionSupported .withdrawnCapital = some true ∧
    objectionSupported .abusiveShareholderDebt = some true := by decide

theorem dismissal_dates_back (a d j : Day) (last : Option Day) (received : a < d) (judged : d ≤ j) :
    effectiveness ⟨some a, some d, .unknown⟩ last .unreviewed (some (.dismissed j)) = .effective d := by
  simp [effectiveness, receiptOrder, judgmentEffect, received, Int.not_lt_of_ge (Int.le_of_lt received),
    Int.not_lt_of_ge judged]

theorem barred_claim_cannot_take_effect (facts : ClaimFacts) (h : eligible facts = .barred)
    (actor : Actor) (benefit : Option Bool) (r : NoticeReceipt) (last : Option Day)
    (o : Objection) (j : Option Judgment) : examine facts actor benefit r last o j = .invalid := by
  simp [examine, h]

theorem administrator_has_separate_procedure (facts : ClaimFacts) (h : eligible facts = .admissible)
    (r : NoticeReceipt) (last : Option Day) (o : Objection) (j : Option Judgment) :
    examine facts .administrator (some true) r last o j = .unresolved := by simp [examine, h, initiation]

theorem filing_boundary (d last : Day) (h : d ≤ last) (clock : Option Bool) :
    filingLate d last last clock = clock ∧ filingLate d last (last + 1) clock = some true := by
  have next : d ≤ last + 1 := Int.le_add_one h
  have positive : 0 < last + 1 - d := Int.sub_pos_of_lt (Int.lt_add_one_of_le h)
  have later : (last - d).toNat < (last + 1 - d).toNat :=
    (Int.toNat_lt_toNat positive).2 (by omega)
  simp [filingLate, CivilTimeLimits.afterCutoff, Int.not_lt_of_ge h, Int.not_lt_of_ge next,
    Nat.ne_of_gt later, later]

theorem before_acceptance_cannot_activate (a d : Day) (h : d < a) (limit : Option Day)
    (order : Sequence) (objection : Objection) (judgment : Option Judgment) :
    effectiveness ⟨some a, some d, order⟩ limit objection judgment = .prematureNotice := by
  simp [effectiveness, receiptOrder, h]

theorem notice_acceptance_example :
    let check := fun a d order => examine ordinaryClaim .creditor none ⟨a, d, order⟩ none .noneAfterReview
    check (some 10) (some 9) .unknown = .prematureNotice ∧
    check (some 10) (some 10) .before = .prematureNotice ∧
    check (some 10) (some 10) .unknown = .unresolved ∧
    check (some 10) (some 10) .after = .effective 10 ∧
    check (some 10) (some 11) .unknown = .effective 11 ∧
    check none (some 11) .unknown = .unresolved ∧ check (some 10) none .unknown = .unresolved ∧
    check (some (-1)) (some 11) .unknown = .unresolved := by decide

theorem objection_record_and_judgment :
    let check := fun o j => examine ordinaryClaim .creditor none ⟨some 10, some 11, .unknown⟩ (some 30) o j
    check .noneAfterReview none = .effective 11 ∧
    check (.noSuitAfterCheck (some .withdrawnCapital)) none = .objectionWithoutSuit (some true) ∧
    check (.filingUnverified (some .withdrawnCapital)) none = .unresolved ∧
    check .unreviewed none = .unresolved ∧
    check (.filed 20 none none (some .debtorDebtNotDue)) none = .judicialReview (some false) ∧
    check (.filed 20 none none (some .unpaidCapital)) none = .judicialReview (some true) ∧
    check (.filed 20 none none none) none = .judicialReview none ∧
    check (.filed 20 none none none) (some (.dismissed 25)) = .effective 11 ∧
    check (.filed 20 none none none) (some (.upheld 25)) = .invalid ∧
    check (.filed 20 none none none) (some (.dismissed 19)) = .unresolved ∧
    check (.noSuitAfterCheck none) (some (.dismissed 25)) = .unresolved := by decide

theorem filing_time_and_excuse :
    let check := fun day clock excuse => examine ordinaryClaim .creditor none
      ⟨some 10, some 11, .unknown⟩ (some 30) (.filed day clock excuse none)
    check 30 (CivilTimeLimits.afterClosing 1079 1080) none = .judicialReview none ∧
    check 30 (CivilTimeLimits.afterClosing 1080 1080) none = .judicialReview none ∧
    check 30 none (some false) = .unresolved ∧
    check 30 (CivilTimeLimits.afterClosing 1081 1080) (some false) = .timeBarredObjection ∧
    check 31 none (some true) = .judicialReview none ∧ check 31 none none = .unresolved ∧
    check 9 none (some true) = .unresolved := by decide

/-- 31 January to 30 April in 2025, with the agreed and statutory clocks distinguished. -/
theorem month_end_example :
    let receipt := PlainDate.ofYearMonthDayClip 2025 1 31
    let april := (PlainDate.ofYearMonthDayClip 2025 4 30).toEpochDay.val
    filingLimit receipt .statutory (some 0) = some april ∧
    filingLimit receipt (.agreed (april - 5)) none = some (april - 5) ∧
    filingLimit receipt .statutory none = none := by decide

end CnLaw.Semantics.InsolvencySetoff
