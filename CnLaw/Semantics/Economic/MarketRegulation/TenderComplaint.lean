import Init

/-! Tendering and Bidding Law Implementation Regulations (2019), Arts. 22,
44(3), 54(2), 60. Only objection and time gates, assuming a competent authority,
a proper complainant, a specific request and supporting evidence. -/
namespace CnLaw.Semantics.TenderComplaint

inductive Matter where
  | prequalificationDocuments
  | tenderDocuments
  | opening
  | evaluationResult (mandatoryTender : Option Bool)
  | other
  deriving Repr, DecidableEq

def needsObjection : Matter → Option Bool
  | .prequalificationDocuments | .tenderDocuments | .opening => some true
  | .evaluationResult mandatory => mandatory
  | .other => some false

theorem objection_scope (mandatory : Option Bool) :
    needsObjection .prequalificationDocuments = some true ∧
    needsObjection .tenderDocuments = some true ∧ needsObjection .opening = some true ∧
    needsObjection (.evaluationResult mandatory) = mandatory ∧
    needsObjection .other = some false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Only confirmed deductible reply dates. Half-open, with zero length harmless.
The caller settles endpoints, including any disputed non-response cases. -/
structure ReplyPeriod where
  first : Nat
  length : Nat
  deriving Repr, DecidableEq

def covered (periods : List ReplyPeriod) (day : Nat) : Bool :=
  periods.any fun p => decide (p.first ≤ day ∧ day < p.first + p.length)

/-- Calendar day numbers. Exclude the verified knowledge day, include filing day.
Use only where this next-day convention is verified. No other extension. Each date is visited once, regardless of overlapping periods. -/
def elapsed (known filed : Nat) (periods : List ReplyPeriod) : Nat :=
  ((List.range (filed - known)).filter fun i => !covered periods (known + 1 + i)).length

theorem covered_iff (ps : List ReplyPeriod) (day : Nat) :
    covered ps day = true ↔ ∃ p ∈ ps, p.first ≤ day ∧ day < p.first + p.length := by
  simp [covered]

theorem same_coverage (known filed : Nat) (xs ys : List ReplyPeriod)
    (h : ∀ day, known < day → day ≤ filed → covered xs day = covered ys day) :
    elapsed known filed xs = elapsed known filed ys := by
  unfold elapsed
  congr 1
  apply List.filter_congr
  intro i hi
  have lt := List.mem_range.mp hi
  rw [h _ (by omega) (by omega)]

theorem duplicate_period (known filed : Nat) (p : ReplyPeriod) (ps : List ReplyPeriod) :
    elapsed known filed (p :: p :: ps) = elapsed known filed (p :: ps) := by
  apply same_coverage
  intro day _ _
  simp [covered]

theorem split_period (known filed first a b : Nat) (ps : List ReplyPeriod) :
    elapsed known filed (⟨first, a + b⟩ :: ps) =
      elapsed known filed (⟨first, a⟩ :: ⟨first + a, b⟩ :: ps) := by
  apply same_coverage
  intro day _ _
  apply Bool.eq_iff_iff.mpr
  simp only [covered, List.any_cons, Bool.or_eq_true, decide_eq_true_eq]
  rw [← or_assoc]
  exact or_congr (by omega) Iff.rfl

theorem no_deduction (known filed : Nat) : elapsed known filed [] = filed - known := by
  unfold elapsed
  rw [List.filter_eq_self.mpr (by simp [covered]), List.length_range]

inductive Result where
  | pending
  | inconsistentDates
  | objectionPrerequisiteUnmet
  | inTime (days : Nat)
  | late (days : Nat)
  deriving Repr, DecidableEq

def checkDays (known filed : Nat) (ps : List ReplyPeriod) : Result :=
  if filed < known then .inconsistentDates
  else
    let n := elapsed known filed ps
    if n ≤ 10 then .inTime n else .late n

/-- Lawfulness includes the proper subject, timing and prior submission to the
tenderer. An unknown period list differs from a confirmed empty list. -/
def assess (matter : Matter) (lawful : Option Bool) (knowledge : Option Nat)
    (filed : Nat) (periods : Option (List ReplyPeriod)) : Result :=
  match needsObjection matter, lawful, knowledge, periods with
  | some true, some false, _, _ => .objectionPrerequisiteUnmet
  | some true, some true, some k, some ps => checkDays k filed ps
  | some false, _, some k, _ => checkDays k filed []
  | _, _, _, _ => .pending

theorem required_gate (m : Matter) (h : needsObjection m = some true)
    (k : Option Nat) (filed : Nat) (ps : Option (List ReplyPeriod)) :
    assess m (some false) k filed ps = .objectionPrerequisiteUnmet ∧
    assess m none k filed ps = .pending ∧
    assess m (some true) none filed ps = .pending ∧
    assess m (some true) k filed none = .pending := by
  cases k <;> simp [assess, h]

theorem required_dates (m : Matter) (h : needsObjection m = some true)
    (k filed : Nat) (ps : List ReplyPeriod) :
    assess m (some true) (some k) filed (some ps) = checkDays k filed ps := by
  simp [assess, h]

theorem direct_complaint (m : Matter) (h : needsObjection m = some false)
    (lawful : Option Bool) (k filed : Nat) (ps : Option (List ReplyPeriod)) :
    assess m lawful (some k) filed ps = checkDays k filed [] ∧
    assess m lawful none filed ps = .pending := by
  simp [assess, h]

theorem mandatory_pending (lawful : Option Bool) (k : Option Nat) (filed : Nat)
    (ps : Option (List ReplyPeriod)) :
    assess (.evaluationResult none) lawful k filed ps = .pending := rfl

theorem timing_iff (k filed n : Nat) (ps : List ReplyPeriod) :
    (checkDays k filed ps = .inconsistentDates ↔ filed < k) ∧
    (checkDays k filed ps = .inTime n ↔ k ≤ filed ∧ elapsed k filed ps = n ∧ n ≤ 10) ∧
    (checkDays k filed ps = .late n ↔ k ≤ filed ∧ elapsed k filed ps = n ∧ 10 < n) := by
  unfold checkDays
  by_cases h : filed < k
  · simp [h, Nat.not_le.mpr h]
  · by_cases t : elapsed k filed ps ≤ 10 <;> simp [h, t] <;> omega

theorem direct_boundary (k : Nat) :
    checkDays k k [] = .inTime 0 ∧ checkDays k (k + 10) [] = .inTime 10 ∧
    checkDays k (k + 11) [] = .late 11 := by
  simp [checkDays, no_deduction]

theorem complaint_examples :
    assess .tenderDocuments (some true) (some 0) 13 (some [⟨5, 3⟩]) = .inTime 10 ∧
    assess .tenderDocuments (some true) (some 0) 14 (some [⟨5, 3⟩]) = .late 11 ∧
    assess .opening (some false) (some 0) 2 (some []) = .objectionPrerequisiteUnmet ∧
    assess (.evaluationResult (some true)) (some false) (some 0) 2 none = .objectionPrerequisiteUnmet ∧
    assess (.evaluationResult (some false)) none (some 0) 11 (some [⟨5, 3⟩]) = .late 11 ∧
    assess .prequalificationDocuments (some true) (some 3) 9
      (some [⟨2, 4⟩, ⟨5, 2⟩, ⟨9, 5⟩]) = .inTime 2 := by decide

def demoOutput : IO Unit := do
  for day in [13, 14] do
    let result := assess .tenderDocuments (some true) (some 0) day (some [⟨5, 3⟩])
    IO.println s!"实施条例第60条 扣除第5至7日，第{day}日投诉：{repr result}"

end CnLaw.Semantics.TenderComplaint
