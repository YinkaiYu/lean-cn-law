import Init

/-!
《保障中小企业款项支付条例》（国务院令第802号，2025年6月1日起施行）第2、3条及第16条第2款。
参见 https://www.mee.gov.cn/zcwj/gwywj/202503/t20250325_1104643.shtml 。

第2、3条：输入限外部已核定适用本版条例的境内普通采购。买方为机关、事业单位或大型企业，
供应商为境内依法设立的中小企业，企业规模依合同订立时确定。军队采购及另有特别规定的情形在范围之外。
第16条第2款：中小企业以应收账款融资并提出确权请求后，按对应债权债务关系的确认日期核验30日期限。

Regulations on Ensuring Payments to Small and Medium-Sized Enterprises, State Council Order No. 802,
effective 1 June 2025, arts. 2, 3 and 16(2). Arts. 2 and 3 supply the externally established scope:
ordinary domestic procurement from a legally established SME by a government organ, public institution
or large enterprise, using enterprise size at contract formation. Military procurement and matters
subject to special rules are outside scope. Art. 16(2) supplies the 30-day deadline, triggered by an SME's
request to confirm the corresponding creditor–debtor relationship for accounts receivable financing.
-/

namespace CnLaw.SmeFinancing

/-- Evidence uses normalized identifiers. The full key identifies one request for one receivable. -/
structure RequestKey where
  contractId : Nat
  receivableId : Nat
  requestId : Nat
  deriving DecidableEq, Repr

structure FinancingCase where
  key : RequestKey
  /-- Established day the SME made this request, on a consecutive civil-day index. -/
  requestedOn : Option Nat
  /-- End of the day through which the evidence is assessed, on the same day index. -/
  assessedThrough : Nat
  /-- The evidence covers this request's confirmation history through `assessedThrough`. -/
  historyComplete : Bool

/-- An externally established match to a qualifying confirmation. Unresolved linkage must
be reflected in the affected case's `historyComplete` input. `confirmedOn` may still be unknown. -/
structure Confirmation where
  key : RequestKey
  confirmedOn : Option Nat
  deriving DecidableEq, Repr

/-- Given the nominal last day, obtain the externally verified final day after any extension.
`none` means the calendar or extension is undetermined. -/
abbrev VerifiedCalendar := Nat → Option Nat

structure Period where
  requestedOn : Nat
  dueOn : Nat
  assessedThrough : Nat
  deriving DecidableEq, Repr

/-- Only use next-day counting. Other conventions require separate review. The verified due date is inclusive. -/
def confirmationPeriod (c : FinancingCase) (calendar : VerifiedCalendar) : Option Period := do
  let start ← c.requestedOn
  let due ← calendar (start + 30)
  if start ≤ c.assessedThrough ∧ start + 30 ≤ due then
    some ⟨start, due, c.assessedThrough⟩
  else
    none

theorem confirmationPeriod_iff (c : FinancingCase) (calendar : VerifiedCalendar) (p : Period) :
    confirmationPeriod c calendar = some p ↔
      c.requestedOn = some p.requestedOn ∧
      calendar (p.requestedOn + 30) = some p.dueOn ∧
      p.assessedThrough = c.assessedThrough ∧
      p.requestedOn ≤ p.assessedThrough ∧ p.requestedOn + 30 ≤ p.dueOn := by
  cases p
  cases hStart : c.requestedOn <;> simp [confirmationPeriod, hStart]
  rename_i request
  cases hDue : calendar (request + 30) <;> grind

/-- Confirmation records adjudicated as corresponding to this request. -/
def matchingRecords (key : RequestKey) (records : List Confirmation) : List Confirmation :=
  records.filter (fun record => decide (record.key = key))

theorem mem_matchingRecords_iff (key : RequestKey) (records : List Confirmation)
    (record : Confirmation) :
    record ∈ matchingRecords key records ↔ record ∈ records ∧ record.key = key := by
  simp [matchingRecords]

/-- A qualifying confirmation by the chosen cutoff may occur on the requesting day. -/
def DatedWithin (p : Period) (record : Confirmation) : Prop :=
  match record.confirmedOn with
  | none => False
  | some day => p.requestedOn ≤ day ∧ day ≤ p.assessedThrough

instance (p : Period) (record : Confirmation) : Decidable (DatedWithin p record) := by
  unfold DatedWithin
  split <;> infer_instance

def ByDeadline (p : Period) (record : Confirmation) : Prop :=
  match record.confirmedOn with
  | none => False
  | some day => day ≤ p.dueOn

instance (p : Period) (record : Confirmation) : Decidable (ByDeadline p record) := by
  unfold ByDeadline
  split <;> infer_instance

inductive Outcome where
  | insufficientEvidence
  | confirmedInTime
  | confirmedLate
  | awaitingConfirmation
  | overdueUnconfirmed
  deriving DecidableEq, Repr

/-- Evidence and period must be established before stating whether confirmation was timely.
A matching record without a date or dated outside the assessed interval calls for further review.
With several valid records, any confirmation by the deadline establishes timeliness. -/
def assess (c : FinancingCase) (calendar : VerifiedCalendar)
    (records : List Confirmation) : Outcome :=
  match confirmationPeriod c calendar with
  | none => .insufficientEvidence
  | some p =>
    let matching := matchingRecords c.key records
    if c.historyComplete = true ∧ (∀ record ∈ matching, DatedWithin p record) then
      if ∃ record ∈ matching, ByDeadline p record then .confirmedInTime
      else if matching = [] then
        if p.assessedThrough ≤ p.dueOn then .awaitingConfirmation else .overdueUnconfirmed
      else .confirmedLate
    else
      .insufficientEvidence

/-- The full set of circumstances in which the evidence supports an assessment. -/
def Assessable (c : FinancingCase) (calendar : VerifiedCalendar)
    (records : List Confirmation) (p : Period) : Prop :=
  confirmationPeriod c calendar = some p ∧ c.historyComplete = true ∧
    ∀ record ∈ matchingRecords c.key records, DatedWithin p record

/-- Each outcome is characterized by the date and evidence conditions that establish it. -/
theorem assess_iff (c : FinancingCase) (calendar : VerifiedCalendar)
    (records : List Confirmation) (outcome : Outcome) :
    assess c calendar records = outcome ↔
      match outcome with
      | .insufficientEvidence => ¬ ∃ p, Assessable c calendar records p
      | .confirmedInTime =>
        ∃ p, Assessable c calendar records p ∧
          ∃ record ∈ matchingRecords c.key records, ByDeadline p record
      | .confirmedLate =>
        ∃ p, Assessable c calendar records p ∧ matchingRecords c.key records ≠ [] ∧
          ∀ record ∈ matchingRecords c.key records, ¬ ByDeadline p record
      | .awaitingConfirmation =>
        ∃ p, Assessable c calendar records p ∧ matchingRecords c.key records = [] ∧
          p.assessedThrough ≤ p.dueOn
      | .overdueUnconfirmed =>
        ∃ p, Assessable c calendar records p ∧ matchingRecords c.key records = [] ∧
          p.dueOn < p.assessedThrough := by
  cases h : confirmationPeriod c calendar with
  | none => cases outcome <;> simp [assess, Assessable, h]
  | some p =>
    cases outcome <;>
      simp only [assess, Assessable, h, Option.some.injEq, and_assoc, exists_eq_left']
    all_goals
      split
      · split
        · grind
        · split
          · split <;> grind
          · grind
      · grind

theorem assess_perm (c : FinancingCase) (calendar : VerifiedCalendar)
    {left right : List Confirmation} (permutation : left.Perm right) :
    assess c calendar left = assess c calendar right := by
  have matching : (matchingRecords c.key left).Perm (matchingRecords c.key right) :=
    permutation.filter _
  have membership (record : Confirmation) :
      record ∈ matchingRecords c.key left ↔ record ∈ matchingRecords c.key right :=
    matching.mem_iff
  have empty : matchingRecords c.key left = [] ↔ matchingRecords c.key right = [] := by
    simp only [List.eq_nil_iff_forall_not_mem, membership]
  simp only [assess, membership, empty]

theorem unrelated_records (c : FinancingCase) (calendar : VerifiedCalendar)
    (records unrelated : List Confirmation)
    (other : ∀ record ∈ unrelated, record.key ≠ c.key) :
    assess c calendar (records ++ unrelated) = assess c calendar records := by
  have empty : matchingRecords c.key unrelated = [] := by
    simpa [matchingRecords] using other
  have matching : matchingRecords c.key (records ++ unrelated) = matchingRecords c.key records := by
    change List.filter _ (records ++ unrelated) = _
    rw [List.filter_append]
    change matchingRecords c.key records ++ matchingRecords c.key unrelated = _
    simp [empty]
  simp only [assess, matching]

/-- With complete, consistent evidence, a matching confirmation on the final day is timely. -/
theorem confirmed_on_due_day (c : FinancingCase) (calendar : VerifiedCalendar)
    (records : List Confirmation) (p : Period) (record : Confirmation)
    (ready : Assessable c calendar records p)
    (recorded : record ∈ records) (linked : record.key = c.key)
    (day : record.confirmedOn = some p.dueOn) :
    assess c calendar records = .confirmedInTime := by
  apply (assess_iff c calendar records .confirmedInTime).2
  exact ⟨p, ready, record, (mem_matchingRecords_iff ..).2 ⟨recorded, linked⟩,
    by simp [ByDeadline, day]⟩

theorem unknown_request (c : FinancingCase) (calendar : VerifiedCalendar)
    (records : List Confirmation) (missing : c.requestedOn = none) :
    assess c calendar records = .insufficientEvidence := by
  simp [assess, confirmationPeriod, missing]

private def noExtension : VerifiedCalendar := some
private def alpha : FinancingCase := ⟨⟨1, 1, 1⟩, some 100, 131, true⟩
private def beta : FinancingCase := ⟨⟨2, 1, 1⟩, some 100, 131, true⟩
private def alphaConfirmed : Confirmation := ⟨alpha.key, some 130⟩
private def betaConfirmed : Confirmation := ⟨beta.key, some 131⟩

example :
    assess alpha noExtension [alphaConfirmed, betaConfirmed] = .confirmedInTime ∧
    assess beta noExtension [alphaConfirmed, betaConfirmed] = .confirmedLate ∧
    assess alpha noExtension [betaConfirmed, alphaConfirmed] = .confirmedInTime ∧
    assess beta noExtension [betaConfirmed, alphaConfirmed] = .confirmedLate := by decide

example :
    assess { alpha with requestedOn := none } noExtension [alphaConfirmed] = .insufficientEvidence ∧
    assess alpha (fun _ => none) [alphaConfirmed] = .insufficientEvidence ∧
    assess alpha (fun _ => some 129) [alphaConfirmed] = .insufficientEvidence ∧
    assess alpha noExtension [⟨alpha.key, none⟩] = .insufficientEvidence ∧
    assess alpha noExtension [⟨alpha.key, some 99⟩] = .insufficientEvidence ∧
    assess { alpha with assessedThrough := 99 } noExtension [] = .insufficientEvidence ∧
    assess alpha noExtension [⟨alpha.key, some 132⟩] = .insufficientEvidence := by decide

example :
    assess { alpha with assessedThrough := 130 } noExtension [] = .awaitingConfirmation ∧
    assess alpha noExtension [betaConfirmed, ⟨⟨1, 2, 1⟩, none⟩, ⟨⟨1, 1, 2⟩, none⟩] =
      .overdueUnconfirmed ∧
    assess { alpha with historyComplete := false } noExtension [] = .insufficientEvidence ∧
    assess beta (fun nominal => some (nominal + 1)) [betaConfirmed] = .confirmedInTime := by decide

end CnLaw.SmeFinancing
