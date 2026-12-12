import Init

namespace CnLaw.Semantics.CommissionSettlement

inductive Completion where
  | none
  | partDone
  | full
  deriving DecidableEq, Repr

inductive Outcome where
  | notTriggered
  | statutoryDefault
  | reviewAgreement
  deriving DecidableEq, Repr

/-- All inputs are established facts, not defaults for missing evidence.
The two agreement flags concern their respective statutory rules only. -/
structure Facts where
  thirdPartyContract : Bool
  thirdPartyNonperformance : Bool
  principalDamage : Bool
  causalLink : Bool
  compensationAgreement : Bool
  completion : Completion
  remunerationOverdue : Bool
  remunerationUnpaid : Bool
  commissionedProperty : Bool
  lienAgreement : Bool
  deriving Repr

/-- Article 958(1): the commission agent's own direct contractual rights. -/
def directRights (f : Facts) : Bool := f.thirdPartyContract

/-- Article 958(1): the commission agent's own direct contractual duties. -/
def directDuties (f : Facts) : Bool := f.thirdPartyContract

/-- Article 958(2): nonperformance causing damage to the principal. -/
def compensationBasis (f : Facts) : Bool :=
  f.thirdPartyContract && (f.thirdPartyNonperformance &&
    (f.principalDamage && f.causalLink))

def compensation (f : Facts) : Outcome :=
  if compensationBasis f then
    if f.compensationAgreement then .reviewAgreement else .statutoryDefault
  else .notTriggered

/-- Article 959, first sentence: corresponding remuneration, not a quantified amount. -/
def remunerationDuty (f : Facts) : Bool :=
  match f.completion with
  | .none => false
  | .partDone | .full => true

/-- Article 959, second sentence: special conditions only, not a complete lien test.
Overdue and unpaid remuneration must be independently established. -/
def lienBasis (f : Facts) : Bool :=
  f.remunerationOverdue && (f.remunerationUnpaid && f.commissionedProperty)

def specialLien (f : Facts) : Outcome :=
  if lienBasis f then
    if f.lienAgreement then .reviewAgreement else .statutoryDefault
  else .notTriggered

theorem direct_rights_and_duties_iff (f : Facts) :
    (directRights f = true ↔ f.thirdPartyContract = true) ∧
    (directDuties f = true ↔ f.thirdPartyContract = true) := by
  exact ⟨Iff.rfl, Iff.rfl⟩

theorem compensation_basis_iff (f : Facts) :
    compensationBasis f = true ↔
      f.thirdPartyContract = true ∧ f.thirdPartyNonperformance = true ∧
      f.principalDamage = true ∧ f.causalLink = true := by
  simp [compensationBasis]

theorem compensation_default_iff (f : Facts) :
    compensation f = .statutoryDefault ↔
      compensationBasis f = true ∧ f.compensationAgreement = false := by
  cases h : compensationBasis f <;> cases a : f.compensationAgreement <;>
    simp [compensation, h, a]

theorem compensation_review_iff (f : Facts) :
    compensation f = .reviewAgreement ↔
      compensationBasis f = true ∧ f.compensationAgreement = true := by
  cases h : compensationBasis f <;> cases a : f.compensationAgreement <;>
    simp [compensation, h, a]

theorem compensation_not_triggered_iff (f : Facts) :
    compensation f = .notTriggered ↔ compensationBasis f = false := by
  cases h : compensationBasis f <;> cases a : f.compensationAgreement <;>
    simp [compensation, h, a]

theorem no_damage_no_compensation (f : Facts) (h : f.principalDamage = false) :
    compensation f = .notTriggered := by
  apply (compensation_not_triggered_iff f).2
  simp [compensationBasis, h]

theorem no_causation_no_compensation (f : Facts) (h : f.causalLink = false) :
    compensation f = .notTriggered := by
  apply (compensation_not_triggered_iff f).2
  simp [compensationBasis, h]

theorem remuneration_duty_iff (f : Facts) :
    remunerationDuty f = true ↔
      f.completion = .partDone ∨ f.completion = .full := by
  cases h : f.completion <;> simp [remunerationDuty, h]

theorem no_completion_no_remuneration (f : Facts) (h : f.completion = .none) :
    remunerationDuty f = false := by
  simp [remunerationDuty, h]

theorem lien_basis_iff (f : Facts) :
    lienBasis f = true ↔ f.remunerationOverdue = true ∧
      f.remunerationUnpaid = true ∧ f.commissionedProperty = true := by
  simp [lienBasis]

theorem lien_default_iff (f : Facts) :
    specialLien f = .statutoryDefault ↔
      lienBasis f = true ∧ f.lienAgreement = false := by
  cases h : lienBasis f <;> cases a : f.lienAgreement <;>
    simp [specialLien, h, a]

theorem lien_review_iff (f : Facts) :
    specialLien f = .reviewAgreement ↔
      lienBasis f = true ∧ f.lienAgreement = true := by
  cases h : lienBasis f <;> cases a : f.lienAgreement <;>
    simp [specialLien, h, a]

theorem lien_not_triggered_iff (f : Facts) :
    specialLien f = .notTriggered ↔ lienBasis f = false := by
  cases h : lienBasis f <;> cases a : f.lienAgreement <;>
    simp [specialLien, h, a]

theorem not_overdue_no_special_lien (f : Facts) (h : f.remunerationOverdue = false) :
    specialLien f = .notTriggered := by
  apply (lien_not_triggered_iff f).2
  simp [lienBasis, h]

theorem paid_no_special_lien (f : Facts) (h : f.remunerationUnpaid = false) :
    specialLien f = .notTriggered := by
  apply (lien_not_triggered_iff f).2
  simp [lienBasis, h]

theorem other_property_no_special_lien (f : Facts) (h : f.commissionedProperty = false) :
    specialLien f = .notTriggered := by
  apply (lien_not_triggered_iff f).2
  simp [lienBasis, h]

/-- Changing only the Article 958 agreement cannot change the Article 959
outputs or the direct rights and duties under Article 958(1). -/
theorem compensation_agreement_independent (f : Facts) (a : Bool) :
    directRights { f with compensationAgreement := a } = directRights f ∧
    directDuties { f with compensationAgreement := a } = directDuties f ∧
    remunerationDuty { f with compensationAgreement := a } = remunerationDuty f ∧
    specialLien { f with compensationAgreement := a } = specialLien f := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Changing only the agreement under Article 959, second sentence cannot change the Article 958
outputs or the remuneration rule under Article 959, first sentence. -/
theorem lien_agreement_independent (f : Facts) (a : Bool) :
    directRights { f with lienAgreement := a } = directRights f ∧
    directDuties { f with lienAgreement := a } = directDuties f ∧
    compensation { f with lienAgreement := a } = compensation f ∧
    remunerationDuty { f with lienAgreement := a } = remunerationDuty f := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- A concrete non-vacuous fixture, with no monetary values inferred. -/
def witness : Facts where
  thirdPartyContract := true
  thirdPartyNonperformance := true
  principalDamage := true
  causalLink := true
  compensationAgreement := false
  completion := .partDone
  remunerationOverdue := true
  remunerationUnpaid := true
  commissionedProperty := true
  lienAgreement := false

theorem positive_witness :
    directRights witness = true ∧ directDuties witness = true ∧
    compensation witness = .statutoryDefault ∧
    remunerationDuty witness = true ∧ specialLien witness = .statutoryDefault := by
  decide

theorem agreement_witness :
    compensation { witness with compensationAgreement := true } = .reviewAgreement ∧
    specialLien { witness with compensationAgreement := true } = .statutoryDefault ∧
    compensation { witness with lienAgreement := true } = .statutoryDefault ∧
    specialLien { witness with lienAgreement := true } = .reviewAgreement ∧
    compensation { witness with compensationAgreement := true, lienAgreement := true } =
      .reviewAgreement ∧
    specialLien { witness with compensationAgreement := true, lienAgreement := true } =
      .reviewAgreement := by
  decide

theorem negative_witness :
    directRights { witness with thirdPartyContract := false } = false ∧
    directDuties { witness with thirdPartyContract := false } = false ∧
    compensation { witness with thirdPartyContract := false } = .notTriggered ∧
    compensation { witness with thirdPartyNonperformance := false } = .notTriggered ∧
    compensation { witness with principalDamage := false } = .notTriggered ∧
    compensation { witness with causalLink := false } = .notTriggered ∧
    remunerationDuty { witness with completion := .none } = false ∧
    remunerationDuty { witness with completion := .full } = true ∧
    specialLien { witness with remunerationOverdue := false } = .notTriggered ∧
    specialLien { witness with remunerationUnpaid := false } = .notTriggered ∧
    specialLien { witness with commissionedProperty := false } = .notTriggered := by
  decide

end CnLaw.Semantics.CommissionSettlement
