import Init

/-! Ministry of Finance Order No. 94, Art. 16, effective 2018-03-01.
Findings concern a supplier challenge answered by the purchaser or its agent.
An absent input means the relevant fact has not yet been established. -/
namespace CnLaw.Semantics.ProcurementChallenge

inductive Remedy where
  | continueProcurement
  | clarifyOrAmendThenContinue
  | amendThenRestart
  | determineAnotherSupplier
  | restartProcurement
  deriving DecidableEq, Repr

inductive Impact where
  | none | affects | mayAffect
  deriving DecidableEq, Repr

inductive Subject where
  | documents (canLegallyContinueAfterClarificationOrAmendment : Option Bool)
  | process (enoughQualifiedSuppliers canLegallyChooseFromQualifiedCandidates : Option Bool)
  | result (enoughQualifiedSuppliers canLegallyChooseFromQualifiedCandidates : Option Bool)
  deriving Repr

private def processOrResult (enough canChoose : Option Bool) : Option Remedy :=
  match enough, canChoose with
  | some true, some true => some .determineAnotherSupplier
  | some false, _ | _, some false => some .restartProcurement
  | _, _ => none

def assess (upheld : Option Bool) (impact : Option Impact) (subject : Subject) : Option Remedy :=
  match upheld, impact with
  | some false, _ | some true, some .none => some .continueProcurement
  | some true, some .affects | some true, some .mayAffect =>
    match subject with
    | .documents canContinue =>
      canContinue.map (fun v => if v then .clarifyOrAmendThenContinue else .amendThenRestart)
    | .process enough canChoose | .result enough canChoose => processOrResult enough canChoose
  | _, _ => none

inductive ReportingDuty where
  | requiredInWritingToSameLevelFinanceDepartment | noDutyUnderArt16 | changePending
  deriving DecidableEq, Repr

/-- The reporting trigger is an actual change caused by the answer. -/
def reportingDuty (answerChangedResult : Option Bool) : ReportingDuty :=
  match answerChangedResult with
  | some true => .requiredInWritingToSameLevelFinanceDepartment
  | some false => .noDutyUnderArt16
  | none => .changePending

theorem continue_iff (upheld : Option Bool) (impact : Option Impact) (subject : Subject) :
    assess upheld impact subject = some .continueProcurement ↔
      upheld = some false ∨ (upheld = some true ∧ impact = some .none) := by
  have noContinue (a b : Option Bool) : processOrResult a b ≠ some .continueProcurement := by
    unfold processOrResult
    split <;> simp
  have docs (can : Option Bool) :
      can.map (fun v => if v then Remedy.clarifyOrAmendThenContinue else .amendThenRestart) ≠
        some .continueProcurement := by
    cases can with | none => decide | some b => cases b <;> decide
  cases upheld with
  | none => simp [assess]
  | some yes =>
    cases yes <;> cases impact with
    | none => simp [assess]
    | some effect =>
      cases effect <;> cases subject <;> simp only [assess, docs, noContinue] <;> simp

theorem pending_findings (subject : Subject) (impact : Option Impact) :
    assess none impact subject = none ∧ assess (some true) none subject = none :=
  ⟨by cases impact <;> rfl, rfl⟩

theorem possible_impact_same_remedy (subject : Subject) :
    assess (some true) (some .mayAffect) subject = assess (some true) (some .affects) subject := rfl

theorem documents_remedy (canContinue : Option Bool) :
    assess (some true) (some .affects) (.documents canContinue) =
      match canContinue with
      | some true => some .clarifyOrAmendThenContinue
      | some false => some .amendThenRestart
      | none => none := by
  cases canContinue with
  | none => rfl
  | some b => cases b <;> rfl

theorem process_result_same_remedy (enough canChoose : Option Bool) :
    assess (some true) (some .affects) (.process enough canChoose) =
      assess (some true) (some .affects) (.result enough canChoose) := rfl

theorem determine_another_iff (enough canChoose : Option Bool) :
    assess (some true) (some .affects) (.result enough canChoose) = some .determineAnotherSupplier ↔
      enough = some true ∧ canChoose = some true := by
  cases enough with
  | none => cases canChoose with | none => decide | some b => cases b <;> decide
  | some a =>
    cases a <;> cases canChoose with | none => decide | some b => cases b <;> decide

theorem restart_iff (enough canChoose : Option Bool) :
    assess (some true) (some .affects) (.result enough canChoose) = some .restartProcurement ↔
      enough = some false ∨ canChoose = some false := by
  cases enough with
  | none => cases canChoose with | none => decide | some b => cases b <;> decide
  | some a =>
    cases a <;> cases canChoose with | none => decide | some b => cases b <;> decide

theorem pending_reselection_iff (enough canChoose : Option Bool) :
    assess (some true) (some .affects) (.result enough canChoose) = none ↔
      enough ≠ some false ∧ canChoose ≠ some false ∧ (enough = none ∨ canChoose = none) := by
  cases enough with
  | none => cases canChoose with | none => decide | some b => cases b <;> decide
  | some a =>
    cases a <;> cases canChoose with | none => decide | some b => cases b <;> decide

theorem reporting_cases (changed : Option Bool) :
    (reportingDuty changed = .requiredInWritingToSameLevelFinanceDepartment ↔ changed = some true) ∧
    (reportingDuty changed = .noDutyUnderArt16 ↔ changed = some false) ∧
    (reportingDuty changed = .changePending ↔ changed = none) := by
  cases changed with | none => decide | some b => cases b <;> decide

theorem challenge_examples :
    assess (some true) (some .mayAffect) (.documents (some true)) = some .clarifyOrAmendThenContinue ∧
    assess (some true) (some .mayAffect) (.result (some true) (some true)) =
      some .determineAnotherSupplier ∧
    assess (some true) (some .mayAffect) (.result (some false) (some true)) = some .restartProcurement ∧
    assess (some false) (some .mayAffect) (.documents (some true)) = some .continueProcurement ∧
    assess (some true) (some .none) (.documents none) = some .continueProcurement ∧
    assess (some true) none (.documents (some true)) = none ∧
    assess (some true) (some .affects) (.documents (some false)) = some .amendThenRestart ∧
    reportingDuty (some true) = .requiredInWritingToSameLevelFinanceDepartment := by decide

def demoOutput : IO Unit := do
  let response := fun enough =>
    assess (some true) (some .mayAffect) (.result (some enough) (some true))
  IO.println s!"财政部令第94号第16条，结果质疑成立且可能影响结果：人数达标且可另选 {repr (response true)}，人数不足 {repr (response false)}"

end CnLaw.Semantics.ProcurementChallenge
