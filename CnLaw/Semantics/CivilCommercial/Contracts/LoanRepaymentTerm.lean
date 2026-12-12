import Std

/-!
# Civil Code Article 675: repayment term and the two indefinite-term paths

《中华人民共和国民法典》，2020 年 5 月 28 日通过，2021 年 1 月 1 日起施行。
Official source (checked 2026-12-12):
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html
Verbatim corpus: `corpus/civil_code_contracts.md`, Articles 510 and 675.

第六百七十五条 借款人应当按照约定的期限返还借款。对借款期限没有约定或者约定不明确，
依据本法第五百一十条的规定仍不能确定的，借款人可以随时返还；贷款人可以催告借款人在合理期限内返还。

第五百一十条 合同生效后，当事人就质量、价款或者报酬、履行地点等内容没有约定或者约定不明确的，
可以协议补充；不能达成补充协议的，按照合同相关条款或者交易习惯确定。

Scope: an independently established, effective loan obligation to which this version
applies. Formation, validity, limitation, acceleration, extension, interest under
Arts. 674/676/677/680, and the legal effect of an actual payment are outside this model.
The three term sources are fallback sources, not competing amendments of a fixed term.
`known none` means the relevant inquiry is complete and no term can be determined;
`missing` never supplies that finding. Related terms and trade usage are assessed together.

Days are chronological ordinals; zero is a valid origin. `lastDay` is the externally
verified last included performance day, accounting for the applicable calendar and
Arts. 200–204. `onLastDay` is not after expiry. Intraday cutoffs need separate review.
Reasonableness is an external assessment, not a statutory number of grace days.
A same-day endpoint is not rejected solely for having zero whole-day distance.
`made` describes a legally effective call already made by the observation day.
An impossible chronology is a factual conflict; missing evidence and pending legal
assessment are distinct. The borrower path never depends on call evidence.

The principal ledger is a separate, optional arithmetic projection of externally
allocated principal payments, in integer fen. It neither creates liability nor infers
nonpayment, interest, extinguishment or unjust enrichment from the time classification.
This is positive rule verification; no legislative-defect finding is asserted.
-/

namespace CnLaw.Semantics.LoanRepaymentTerm

inductive Finding (α : Type) where
  | missing
  | conflict
  | known (value : α)
  deriving DecidableEq, Repr

inductive Agreement where
  | fixed (lastDay : Nat)
  | absent
  | unclear
  deriving DecidableEq, Repr

inductive Stage where
  | agreement
  | supplementalAgreement
  | relatedTermsOrUsage
  | call
  | reasonableEnd
  | chronology
  deriving DecidableEq, Repr

inductive TermSource where
  | agreement
  | supplementalAgreement
  | relatedTermsOrUsage
  deriving DecidableEq, Repr

structure TermEvidence where
  agreement : Finding Agreement
  supplement : Finding (Option Nat)
  relatedTermsOrUsage : Finding (Option Nat)
  deriving DecidableEq, Repr

inductive TermResolution where
  | fixed (source : TermSource) (lastDay : Nat)
  | indefinite
  | missing (stage : Stage)
  | conflict (stage : Stage)
  deriving DecidableEq, Repr

/-- Art. 510: no supplemental agreement, then related terms or trade usage.
The latter input is consulted only after a completed, unsuccessful supplement inquiry. -/
def resolve510 (supplement related : Finding (Option Nat)) : TermResolution :=
  match supplement with
  | .missing => .missing .supplementalAgreement
  | .conflict => .conflict .supplementalAgreement
  | .known (some last) => .fixed .supplementalAgreement last
  | .known none =>
    match related with
    | .missing => .missing .relatedTermsOrUsage
    | .conflict => .conflict .relatedTermsOrUsage
    | .known (some last) => .fixed .relatedTermsOrUsage last
    | .known none => .indefinite

def resolveTerm (t : TermEvidence) : TermResolution :=
  match t.agreement with
  | .missing => .missing .agreement
  | .conflict => .conflict .agreement
  | .known (.fixed last) => .fixed .agreement last
  | .known .absent | .known .unclear => resolve510 t.supplement t.relatedTermsOrUsage

inductive DayPhase where
  | beforeLastDay
  | onLastDay
  | afterLastDay
  deriving DecidableEq, Repr

def dayPhase (now last : Nat) : DayPhase :=
  if now < last then .beforeLastDay
  else if now = last then .onLastDay else .afterLastDay

inductive ReasonableEnd where
  | evidenceMissing
  | awaitingAssessment
  | conflict
  | rejected
  | assessed (lastDay : Nat)
  deriving DecidableEq, Repr

inductive CallEvidence where
  | missing
  | conflict
  | noneEstablished
  | made (effectiveDay : Nat) (reasonableEnd : ReasonableEnd)
  deriving DecidableEq, Repr

inductive CallTiming where
  | noCallEstablished
  | missing (stage : Stage)
  | conflict (stage : Stage)
  | needsReasonablenessAssessment
  | proposedEndRejected
  | dated (lastDay : Nat) (phase : DayPhase)
  deriving DecidableEq, Repr

/-- An assessed endpoint is supplied, never calculated by adding a fixed interval. -/
def assessCall (now : Nat) (call : CallEvidence) : CallTiming :=
  match call with
  | .missing => .missing .call
  | .conflict => .conflict .call
  | .noneEstablished => .noCallEstablished
  | .made effective ending =>
    if effective ≤ now then
      match ending with
      | .evidenceMissing => .missing .reasonableEnd
      | .awaitingAssessment => .needsReasonablenessAssessment
      | .conflict => .conflict .reasonableEnd
      | .rejected => .proposedEndRejected
      | .assessed last =>
        if effective ≤ last then .dated last (dayPhase now last)
        else .conflict .chronology
    else .conflict .chronology

inductive BorrowerRule where
  | mayRepayAnytime
  /-- Only the indefinite-term fallback is unavailable; this does not prohibit
  early repayment under other applicable rules, including Art. 677. -/
  | fixedTerm (source : TermSource) (lastDay : Nat)
  | missing (stage : Stage)
  | conflict (stage : Stage)
  deriving DecidableEq, Repr

def borrowerRule (t : TermEvidence) : BorrowerRule :=
  match resolveTerm t with
  | .indefinite => .mayRepayAnytime
  | .fixed source last => .fixedTerm source last
  | .missing stage => .missing stage
  | .conflict stage => .conflict stage

inductive LenderRule where
  | fixedTerm (source : TermSource) (lastDay : Nat) (phase : DayPhase)
  /-- Right to call is established independently of whether a particular call
  and its reasonable endpoint have been established. -/
  | mayCall (timing : CallTiming)
  | missing (stage : Stage)
  | conflict (stage : Stage)
  deriving DecidableEq, Repr

def lenderRule (t : TermEvidence) (call : CallEvidence) (now : Nat) : LenderRule :=
  match resolveTerm t with
  | .fixed source last => .fixedTerm source last (dayPhase now last)
  | .indefinite => .mayCall (assessCall now call)
  | .missing stage => .missing stage
  | .conflict stage => .conflict stage

structure PrincipalAccount where
  principalFen : Nat
  returnedPrincipalFen : Nat
  deriving DecidableEq, Repr

/-- Only amounts already allocated to principal belong in this account. An
over-allocation is a conflicting account, not a silently truncated zero balance. -/
def principalRemaining (account : Finding PrincipalAccount) : Finding Nat :=
  match account with
  | .missing => .missing
  | .conflict => .conflict
  | .known a =>
    if a.returnedPrincipalFen ≤ a.principalFen then
      .known (a.principalFen - a.returnedPrincipalFen)
    else .conflict

theorem art510_supplement_priority (last : Nat) (related : Finding (Option Nat)) :
    resolve510 (.known (some last)) related = .fixed .supplementalAgreement last := rfl

theorem art510_related_or_usage (last : Nat) :
    resolve510 (.known none) (.known (some last)) = .fixed .relatedTermsOrUsage last := rfl

theorem art510_indefinite_iff (supplement related : Finding (Option Nat)) :
    resolve510 supplement related = .indefinite ↔
      supplement = .known none ∧ related = .known none := by
  cases supplement with
  | missing => simp [resolve510]
  | conflict => simp [resolve510]
  | known value =>
    cases value with
    | some last => simp [resolve510]
    | none => cases related with
      | missing => simp [resolve510]
      | conflict => simp [resolve510]
      | known value => cases value <;> simp [resolve510]

theorem art675_agreement_priority (last : Nat) (supplement related : Finding (Option Nat)) :
    resolveTerm ⟨.known (.fixed last), supplement, related⟩ = .fixed .agreement last := rfl

theorem art675_absent_and_unclear (supplement related : Finding (Option Nat)) :
    resolveTerm ⟨.known .absent, supplement, related⟩ = resolve510 supplement related ∧
    resolveTerm ⟨.known .unclear, supplement, related⟩ = resolve510 supplement related := ⟨rfl, rfl⟩

theorem art675_indefinite_iff (t : TermEvidence) :
    resolveTerm t = .indefinite ↔
      (t.agreement = .known .absent ∨ t.agreement = .known .unclear) ∧
      t.supplement = .known none ∧ t.relatedTermsOrUsage = .known none := by
  cases t with
  | mk agreement supplement related =>
    cases agreement with
    | missing => simp [resolveTerm]
    | conflict => simp [resolveTerm]
    | known agreement => cases agreement <;> simp [resolveTerm, art510_indefinite_iff]

theorem art675_agreement_missing_conflict (supplement related : Finding (Option Nat)) :
    resolveTerm ⟨.missing, supplement, related⟩ = .missing .agreement ∧
    resolveTerm ⟨.conflict, supplement, related⟩ = .conflict .agreement := ⟨rfl, rfl⟩

theorem art510_missing_conflict (related : Finding (Option Nat)) :
    resolve510 .missing related = .missing .supplementalAgreement ∧
    resolve510 .conflict related = .conflict .supplementalAgreement ∧
    resolve510 (.known none) .missing = .missing .relatedTermsOrUsage ∧
    resolve510 (.known none) .conflict = .conflict .relatedTermsOrUsage :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem day_phase_iff (now last : Nat) :
    (dayPhase now last = .beforeLastDay ↔ now < last) ∧
    (dayPhase now last = .onLastDay ↔ now = last) ∧
    (dayPhase now last = .afterLastDay ↔ last < now) := by
  by_cases before : now < last <;> by_cases equal : now = last <;>
    simp [dayPhase, before, equal] <;> omega

theorem day_exact_boundary (last : Nat) :
    dayPhase last last = .onLastDay ∧ dayPhase (last + 1) last = .afterLastDay ∧
    (0 < last → dayPhase (last - 1) last = .beforeLastDay) := by
  simp [dayPhase]
  omega

theorem call_missing_conflict_absent (now : Nat) :
    assessCall now .missing = .missing .call ∧
    assessCall now .conflict = .conflict .call ∧
    assessCall now .noneEstablished = .noCallEstablished := ⟨rfl, rfl, rfl⟩

theorem call_unassessed_end (effective now : Nat) (h : effective ≤ now) :
    assessCall now (.made effective .evidenceMissing) = .missing .reasonableEnd ∧
    assessCall now (.made effective .awaitingAssessment) = .needsReasonablenessAssessment ∧
    assessCall now (.made effective .conflict) = .conflict .reasonableEnd ∧
    assessCall now (.made effective .rejected) = .proposedEndRejected := by
  simp [assessCall, h]

theorem call_assessed_end (effective now last : Nat)
    (observed : effective ≤ now) (chronology : effective ≤ last) :
    assessCall now (.made effective (.assessed last)) = .dated last (dayPhase now last) := by
  simp [assessCall, observed, chronology]

theorem call_future_conflict (effective now : Nat) (ending : ReasonableEnd)
    (h : now < effective) :
    assessCall now (.made effective ending) = .conflict .chronology := by
  simp [assessCall, show ¬ effective ≤ now by omega]

theorem call_reversed_end_conflict (effective now last : Nat) (h : last < effective) :
    assessCall now (.made effective (.assessed last)) = .conflict .chronology := by
  by_cases observed : effective ≤ now <;>
    simp [assessCall, observed, show ¬ effective ≤ last by omega]

theorem call_dated_iff (now last : Nat) (call : CallEvidence) (phase : DayPhase) :
    assessCall now call = .dated last phase ↔
      ∃ effective, call = .made effective (.assessed last) ∧
        effective ≤ now ∧ effective ≤ last ∧ dayPhase now last = phase := by
  cases call with
  | missing => simp [assessCall]
  | conflict => simp [assessCall]
  | noneEstablished => simp [assessCall]
  | made effective ending =>
    by_cases observed : effective ≤ now
    · cases ending with
      | evidenceMissing => simp [assessCall, observed]
      | awaitingAssessment => simp [assessCall, observed]
      | conflict => simp [assessCall, observed]
      | rejected => simp [assessCall, observed]
      | assessed endpoint =>
        by_cases equal : endpoint = last
        · subst endpoint
          by_cases chronology : effective ≤ last <;> simp [assessCall, observed, chronology]
        · by_cases chronology : effective ≤ endpoint <;>
            simp [assessCall, observed, chronology, equal]
    · cases ending <;> simp [assessCall, observed]

theorem art675_borrower_anytime_iff (t : TermEvidence) :
    borrowerRule t = .mayRepayAnytime ↔ resolveTerm t = .indefinite := by
  cases h : resolveTerm t <;> simp [borrowerRule, h]

theorem art675_two_paths (t : TermEvidence) (h : resolveTerm t = .indefinite)
    (call : CallEvidence) (now : Nat) :
    borrowerRule t = .mayRepayAnytime ∧
    lenderRule t call now = .mayCall (assessCall now call) := by
  simp [borrowerRule, lenderRule, h]

theorem art675_lender_call_iff (t : TermEvidence) (call : CallEvidence) (now : Nat) :
    (∃ timing, lenderRule t call now = .mayCall timing) ↔ resolveTerm t = .indefinite := by
  cases h : resolveTerm t <;> simp [lenderRule, h]

theorem art675_fixed_term_controls (t : TermEvidence) (source : TermSource) (last now : Nat)
    (h : resolveTerm t = .fixed source last) (call : CallEvidence) :
    borrowerRule t = .fixedTerm source last ∧
    lenderRule t call now = .fixedTerm source last (dayPhase now last) := by
  simp [borrowerRule, lenderRule, h]

theorem art675_unresolved_propagates (t : TermEvidence) (stage : Stage)
    (call : CallEvidence) (now : Nat) :
    (resolveTerm t = .missing stage →
      borrowerRule t = .missing stage ∧ lenderRule t call now = .missing stage) ∧
    (resolveTerm t = .conflict stage →
      borrowerRule t = .conflict stage ∧ lenderRule t call now = .conflict stage) := by
  constructor <;> intro h <;> simp [borrowerRule, lenderRule, h]

/-- A witness exists, and both routes are then specified for every observation
day and every call record, including missing and contradictory records. -/
theorem art675_nonempty_universal_paths :
    ∃ t : TermEvidence, resolveTerm t = .indefinite ∧
      ∀ now call, borrowerRule t = .mayRepayAnytime ∧
        lenderRule t call now = .mayCall (assessCall now call) := by
  refine ⟨⟨.known .absent, .known none, .known none⟩, rfl, ?_⟩
  intro now call
  exact ⟨rfl, rfl⟩

/-- Every externally assessed non-reversed endpoint is accepted; no constant
number of days is imposed, including when both dates share a day ordinal. -/
theorem art675_no_fixed_grace_days (effective distance : Nat) :
    assessCall (effective + distance) (.made effective (.assessed (effective + distance))) =
      .dated (effective + distance) .onLastDay := by
  simp [assessCall, dayPhase, Nat.le_add_right]

theorem principal_missing_conflict :
    principalRemaining .missing = .missing ∧ principalRemaining .conflict = .conflict := ⟨rfl, rfl⟩

theorem principal_exact_iff (a : PrincipalAccount) (remaining : Nat) :
    principalRemaining (.known a) = .known remaining ↔
      a.returnedPrincipalFen ≤ a.principalFen ∧
      a.returnedPrincipalFen + remaining = a.principalFen := by
  cases a with
  | mk principal paid =>
    by_cases valid : paid ≤ principal <;> simp [principalRemaining, valid] <;> omega

theorem principal_conflict_iff (a : PrincipalAccount) :
    principalRemaining (.known a) = .conflict ↔ a.principalFen < a.returnedPrincipalFen := by
  cases a with
  | mk principal paid =>
    by_cases valid : paid ≤ principal <;> simp [principalRemaining, valid] <;> omega

theorem principal_zero_and_one_fen (paid : Nat) :
    principalRemaining (.known ⟨paid, paid⟩) = .known 0 ∧
    principalRemaining (.known ⟨paid + 1, paid⟩) = .known 1 := by
  simp [principalRemaining]

/-- Acceptance input: not a rule that ten days is always reasonable. -/
def indefiniteExample : TermEvidence := ⟨.known .absent, .known none, .known none⟩

theorem art675_days_19_20_21 :
    let t := indefiniteExample
    let call := CallEvidence.made 10 (.assessed 20)
    borrowerRule t = .mayRepayAnytime ∧
    lenderRule t call 19 = .mayCall (.dated 20 .beforeLastDay) ∧
    lenderRule t call 20 = .mayCall (.dated 20 .onLastDay) ∧
    lenderRule t call 21 = .mayCall (.dated 20 .afterLastDay) := by decide

example : borrowerRule indefiniteExample = .mayRepayAnytime ∧
    lenderRule indefiniteExample .noneEstablished 19 = .mayCall .noCallEstablished ∧
    lenderRule indefiniteExample .missing 19 = .mayCall (.missing .call) ∧
    lenderRule indefiniteExample .conflict 19 = .mayCall (.conflict .call) ∧
    lenderRule indefiniteExample (.made 10 .awaitingAssessment) 21 =
      .mayCall .needsReasonablenessAssessment := by decide

example :
    lenderRule ⟨.known (.fixed 30), .known (some 25), .known (some 24)⟩
      (.made 10 (.assessed 20)) 21 = .fixedTerm .agreement 30 .beforeLastDay ∧
    lenderRule ⟨.known .unclear, .known (some 25), .known (some 24)⟩
      (.made 10 (.assessed 20)) 21 = .fixedTerm .supplementalAgreement 25 .beforeLastDay ∧
    lenderRule ⟨.known .absent, .known none, .known (some 24)⟩
      (.made 10 (.assessed 20)) 21 = .fixedTerm .relatedTermsOrUsage 24 .beforeLastDay := by decide

example :
    borrowerRule ⟨.missing, .known none, .known none⟩ = .missing .agreement ∧
    borrowerRule ⟨.known .absent, .missing, .known none⟩ = .missing .supplementalAgreement ∧
    borrowerRule ⟨.known .unclear, .known none, .conflict⟩ = .conflict .relatedTermsOrUsage ∧
    borrowerRule ⟨.known .unclear, .known none, .known none⟩ = .mayRepayAnytime := by decide

example : assessCall 19 (.made 20 (.assessed 25)) = .conflict .chronology ∧
    assessCall 19 (.made 10 (.assessed 9)) = .conflict .chronology ∧
    assessCall 10 (.made 10 (.assessed 10)) = .dated 10 .onLastDay ∧
    assessCall 0 (.made 0 (.assessed 0)) = .dated 0 .onLastDay ∧
    principalRemaining (.known ⟨1000001, 1000000⟩) = .known 1 ∧
    principalRemaining (.known ⟨1000000, 1000001⟩) = .conflict := by decide

def demoOutput : IO Unit := do
  IO.println "民法典第675条 / Civil Code Art. 675: 第10日催告，外部核定第20日为最后履行日"
  IO.println s!"借款人 / Borrower: {repr (borrowerRule indefiniteExample)}"
  for now in [19, 20, 21] do
    IO.println s!"第{now}日 / Day {now}: {repr (lenderRule indefiniteExample (.made 10 (.assessed 20)) now)}"
  IO.println s!"合理性待核定 / Assessment pending: {repr (lenderRule indefiniteExample (.made 10 .awaitingAssessment) 21)}"
  IO.println s!"本金10000.01元，已归还本金10000.00元 / Principal balance in fen: {repr (principalRemaining (.known ⟨1000001, 1000000⟩))}"

end CnLaw.Semantics.LoanRepaymentTerm
