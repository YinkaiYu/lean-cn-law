import Init.Omega

/-!
《公证法》（2017 年修正）第 27–31 条与《公证程序规则》（2020 年修正）
第 24、25、35、48–51 条。限定已受理的一般公证，区分出证期限、不予办理与终止。
规则第 64 条的复查不在本模型内。详见双语映射 notarization-issuance。
-/

namespace CnLaw.Semantics.NotarizationIssuance

/-- One row per elapsed working day since acceptance. Each flag represents
    necessary time already established for that day. Overlaps share one row. -/
structure Workday where
  forceMajeure : Bool
  supplement : Bool
  verification : Bool
  deriving DecidableEq, Repr

def excluded (d : Workday) : Bool := d.forceMajeure || d.supplement || d.verification

def elapsed (days : List Workday) : Nat := (days.filter (fun d => !excluded d)).length

theorem excluded_iff (d : Workday) :
    excluded d = true ↔
    d.forceMajeure = true ∨ d.supplement = true ∨ d.verification = true := by
  simp [excluded, or_assoc]

theorem ledger_partition (days : List Workday) :
    elapsed days + (days.filter excluded).length = days.length := by
  induction days with
  | nil => rfl
  | cons d ds ih =>
    unfold elapsed at *
    cases h : excluded d <;> simp [List.filter, h] <;> omega

theorem elapsed_append (xs ys : List Workday) :
    elapsed (xs ++ ys) = elapsed xs + elapsed ys := by
  simp [elapsed]

theorem ordinary_count (n : Nat) : elapsed (List.replicate n ⟨false, false, false⟩) = n := by
  simp [elapsed, excluded]

/-- Any block of duly excluded days leaves the count unchanged, even with
    overlapping reasons. No conclusion here about the justification for a delay. -/
theorem excluded_block (xs ys : List Workday) (d : Workday) (n : Nat) (h : excluded d = true) :
    elapsed (xs ++ List.replicate n d ++ ys) = elapsed (xs ++ ys) := by
  simp [elapsed, h]

/-- Evidence at the review point. A request still being assessed is not
    itself a finding of insufficiency. Refusal to supplement has its own branch. -/
inductive Evidence where
  | pending | sufficient | insufficientRemediable | insufficientIrremediable | refusedSupplement
  deriving DecidableEq, Repr

/-- Grounds other than item 6, common to Law Art. 31 and Rules Art. 48. -/
inductive Bar where
  | guardianMissing | noInterest | technicalAssessment | disputed | deceptive
  | falseOrUnlawfulMatter | againstMorals | feeRefused
  deriving DecidableEq, Repr

/-- Rules Art. 50. The six-month test includes causation by the party. -/
inductive Stop where
  | partyCausedSixMonthFailure | withdrawnBeforeIssue | deathOrDissolutionBlocksOrDefeatsPurpose
  | obstruction | otherEstablishedGround
  deriving DecidableEq, Repr

structure Review where
  evidence : Evidence
  otherBars : List Bar
  stops : List Stop
  verificationByRule : Bool
  doubt : Bool
  verificationCompleted : Bool
  /-- Remaining checks affirmatively satisfied, including authenticity and
      lawfulness, capacity, rights, documents and applicable subject-specific rules. -/
  remainingChecksPassed : Bool
  deriving DecidableEq, Repr

def lawBar (r : Review) : Bool :=
  !r.otherBars.isEmpty || match r.evidence with
    | .insufficientRemediable | .insufficientIrremediable | .refusedSupplement => true
    | _ => false

def rulesBar (r : Review) : Bool :=
  !r.otherBars.isEmpty || match r.evidence with
    | .insufficientIrremediable | .refusedSupplement => true
    | _ => false

theorem rules_imply_law (r : Review) (h : rulesBar r = true) : lawBar r = true := by
  cases he : r.evidence <;> simp [lawBar, rulesBar, he] at * <;> assumption

/-- Compare the two textual tests without deciding the treatment of a pending cure. -/
theorem difference_iff (r : Review) :
    lawBar r ≠ rulesBar r ↔ r.otherBars = [] ∧ r.evidence = .insufficientRemediable := by
  cases h : r.evidence <;> cases hb : r.otherBars <;> simp [lawBar, rulesBar, h, hb]

def verificationOutstanding (r : Review) : Bool :=
  (r.verificationByRule || r.doubt) && !r.verificationCompleted

theorem verification_iff (r : Review) :
    verificationOutstanding r = true ↔
    (r.verificationByRule = true ∨ r.doubt = true) ∧ r.verificationCompleted = false := by
  simp [verificationOutstanding]

inductive Result where
  | concurrentGrounds
  | terminate
  | refuse
  | checkSupplement
  | incomplete
  /-- Compare the count at the supplied cutoff with the ordinary issuance limit. -/
  | issuance (withinLimit : Bool)
  deriving DecidableEq, Repr

/-- No priority is assigned when both negative routes are indicated.
    Only the issuance branch compares working days to fifteen. -/
def assess (r : Review) (days : List Workday) : Result :=
  if !r.stops.isEmpty then
    if lawBar r then .concurrentGrounds else .terminate
  else if rulesBar r then .refuse
  else if lawBar r then .checkSupplement
  else if r.evidence == .sufficient && !verificationOutstanding r && r.remainingChecksPassed then
    .issuance (decide (elapsed days ≤ 15))
  else .incomplete

theorem concurrent_iff (r : Review) (ds : List Workday) :
    assess r ds = .concurrentGrounds ↔ r.stops ≠ [] ∧ lawBar r = true := by
  cases hs : r.stops <;> cases ht : lawBar r <;> cases hb : rulesBar r <;>
    simp [assess, hs, ht, hb] <;> split <;> simp

theorem termination_iff (r : Review) (ds : List Workday) :
    assess r ds = .terminate ↔ r.stops ≠ [] ∧ lawBar r = false := by
  cases hs : r.stops <;> cases ht : lawBar r <;> cases hb : rulesBar r <;>
    simp [assess, hs, ht, hb] <;> split <;> simp

theorem refusal_iff (r : Review) (ds : List Workday) :
    assess r ds = .refuse ↔ r.stops = [] ∧ rulesBar r = true := by
  cases hs : r.stops <;> cases ht : lawBar r <;> cases hb : rulesBar r <;>
    simp [assess, hs, ht, hb] <;> split <;> simp

theorem supplement_iff (r : Review) (ds : List Workday) :
    assess r ds = .checkSupplement ↔
    r.stops = [] ∧ r.otherBars = [] ∧ r.evidence = .insufficientRemediable := by
  rw [← difference_iff]
  have hi := rules_imply_law r
  cases hs : r.stops <;> cases ht : lawBar r <;> cases hb : rulesBar r <;>
    simp_all [assess] <;> split <;> simp

theorem issuance_iff (r : Review) (ds : List Workday) (ok : Bool) :
    assess r ds = .issuance ok ↔
    r.stops = [] ∧ r.otherBars = [] ∧ r.evidence = .sufficient ∧
    verificationOutstanding r = false ∧ r.remainingChecksPassed = true ∧
    decide (elapsed ds ≤ 15) = ok := by
  cases he : r.evidence <;> cases hb : r.otherBars <;> cases hs : r.stops <;>
    simp [assess, he, hb, hs, lawBar, rulesBar]
  split <;> simp_all [← and_assoc]

theorem incomplete_iff (r : Review) (ds : List Workday) :
    assess r ds = .incomplete ↔ r.stops = [] ∧ r.otherBars = [] ∧
    (r.evidence = .pending ∨ (r.evidence = .sufficient ∧
      (verificationOutstanding r = true ∨ r.remainingChecksPassed = false))) := by
  cases he : r.evidence <;> cases hb : r.otherBars <;> cases hs : r.stops <;>
    simp [assess, he, hb, hs, lawBar, rulesBar]
  cases v : verificationOutstanding r <;> cases a : r.remainingChecksPassed <;> decide

theorem pending_is_unresolved (r : Review) (ds : List Workday)
    (hs : r.stops = []) (hb : r.otherBars = []) (he : r.evidence = .pending) :
    assess r ds = .incomplete := by
  simp [assess, hs, hb, he, lawBar, rulesBar]

theorem overdue_persists (r : Review) (xs ys : List Workday) (h : assess r xs = .issuance false) :
    assess r (xs ++ ys) = .issuance false := by
  simp only [issuance_iff, decide_eq_false_iff_not, elapsed_append] at *
  obtain ⟨s, b, e, v, a, ht⟩ := h
  exact ⟨s, b, e, v, a, by omega⟩

theorem fifteen_then_sixteen (r : Review) (ds : List Workday)
    (h : assess r ds = .issuance true) (ht : elapsed ds = 15) :
    assess r (ds ++ [⟨false, false, false⟩]) = .issuance false := by
  rw [issuance_iff] at h ⊢
  obtain ⟨s, b, e, v, a, _⟩ := h
  exact ⟨s, b, e, v, a, by rw [elapsed_append, ht]; decide⟩

private def passed : Review := ⟨.sufficient, [], [], true, false, true, true⟩
private def days15 := List.replicate 15 (Workday.mk false false false)

/-- Logical stress test of the count alone. Whether a verification lasting n
    working days was necessary must be assessed separately in each case. -/
theorem arbitrarily_long_ledger (n : Nat) (r : Review) (hr : assess r [] = .issuance true) :
    ∃ ds : List Workday, ds.length = 15 + n ∧ elapsed ds = 15 ∧
      assess r ds = .issuance true := by
  let v := Workday.mk false false true
  refine ⟨days15 ++ List.replicate n v, by simp [days15]; omega, ?_⟩
  have hv : elapsed (List.replicate n v) = 0 := by simp [elapsed, excluded, v]
  have h : elapsed (days15 ++ List.replicate n v) = 15 := by
    rw [elapsed_append, hv, Nat.add_zero]
    exact ordinary_count 15
  rw [issuance_iff] at hr
  obtain ⟨s, b, e, a, c, _⟩ := hr
  exact ⟨h, (issuance_iff ..).mpr ⟨s, b, e, a, c, by rw [h]; decide⟩⟩

example : assess passed [] = .issuance true := by decide
example : assess passed (days15 ++ [⟨true, true, true⟩]) = .issuance true := by decide
example : assess passed (days15 ++ [⟨false, false, false⟩]) = .issuance false := by decide
example : assess {passed with verificationCompleted := false} days15 = .incomplete := by decide
example : assess {passed with evidence := .pending} [] = .incomplete := by decide
example : assess {passed with evidence := .insufficientRemediable} [] = .checkSupplement := by decide
example : assess {passed with evidence := .insufficientIrremediable} [] = .refuse := by decide
example : assess {passed with evidence := .refusedSupplement} days15 = .refuse := by decide
example : assess {passed with stops := [.partyCausedSixMonthFailure]} [] = .terminate := by decide
example : assess {passed with stops := [.withdrawnBeforeIssue], otherBars := [.disputed]} [] =
    .concurrentGrounds := by decide

end CnLaw.Semantics.NotarizationIssuance
