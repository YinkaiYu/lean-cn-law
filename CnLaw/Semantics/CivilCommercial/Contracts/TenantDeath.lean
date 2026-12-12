import Std

/-!
# Civil Code Article 732: eligibility after a tenant's death

Official text (effective 2021-01-01), checked against
`corpus/civil_code_contracts.md`, Article 732:
第七百三十二条 承租人在房屋租赁期限内死亡的，与其生前共同居住的人或者共同经营人可以按照原租赁合同租赁该房屋。

Source: https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

The original contract and the legal assessment of its period are external inputs.
`housing` means a lease of a building/premises, including business premises; it
does not impose a residential-use restriction. Both relationship facts concern
the deceased tenant before death. No kinship, minimum cohabitation duration or
additional landlord-consent condition is inserted.

The result is permission to lease on the original contract, not an actual change
of tenant. Contract terms are an opaque payload, returned unchanged. There is no
automatic succession, new term, renewal, allocation or priority between people.
Any monetary field in a supplied payload must use exact integer fen.

Evidence policy: an independently established alternative suffices; a refuted
necessary condition defeats this Article's eligibility. Otherwise conflicts take
precedence over missing evidence. All missing/conflicting relevant facts remain
visible in separate diagnostic lists, even when another fact settles eligibility.
This is an evidence-routing policy, not a judicial rule for resolving conflicts.
-/
namespace CnLaw.Semantics.TenantDeath

/-- `refuted` requires affirmative negative findings; absence of proof is `missing`.
`conflicting` records unresolved incompatible evidence, not a logical assumption. -/
inductive Evidence where
  | established
  | refuted
  | missing
  | conflicting
  deriving DecidableEq, Repr

structure Facts where
  housing : Evidence
  /-- The original tenant died within this original lease's legally determined
  period. Missing death/period information is not silently treated as outside. -/
  deathDuringTerm : Evidence
  livedTogetherBeforeDeath : Evidence
  operatedTogetherBeforeDeath : Evidence
  /-- Retained only to demonstrate that family status neither grants nor bars
  eligibility. It does not enter the Article 732 evidence diagnostics. -/
  kinship : Evidence
  deriving DecidableEq, Repr

inductive FactField where
  | housing
  | deathDuringTerm
  | livedTogetherBeforeDeath
  | operatedTogetherBeforeDeath
  deriving DecidableEq, Repr

def factAt (f : Facts) : FactField → Evidence
  | .housing => f.housing
  | .deathDuringTerm => f.deathDuringTerm
  | .livedTogetherBeforeDeath => f.livedTogetherBeforeDeath
  | .operatedTogetherBeforeDeath => f.operatedTogetherBeforeDeath

/-- Independent alternative routes; an unresolved other route is not an extra
condition. Its evidence issue is still retained by `assess`. -/
def eitherEvidence (a b : Evidence) : Evidence :=
  if a = .established ∨ b = .established then .established
  else if a = .conflicting ∨ b = .conflicting then .conflicting
  else if a = .missing ∨ b = .missing then .missing
  else .refuted

def bothEvidence (a b : Evidence) : Evidence :=
  if a = .refuted ∨ b = .refuted then .refuted
  else if a = .conflicting ∨ b = .conflicting then .conflicting
  else if a = .missing ∨ b = .missing then .missing
  else .established

def eligibility (f : Facts) : Evidence :=
  bothEvidence f.housing (bothEvidence f.deathDuringTerm
    (eitherEvidence f.livedTogetherBeforeDeath f.operatedTogetherBeforeDeath))

inductive Decision (Terms : Type) where
  | mayLeaseOnOriginalContract (terms : Terms)
  /-- Only the Article 732 ground is refuted; other legal grounds are unassessed. -/
  | noEligibilityUnder732
  | needsEvidence
  | conflictingEvidence
  deriving DecidableEq, Repr

def decideEligibility (terms : Terms) (f : Facts) : Decision Terms :=
  match eligibility f with
  | .established => .mayLeaseOnOriginalContract terms
  | .refuted => .noEligibilityUnder732
  | .missing => .needsEvidence
  | .conflicting => .conflictingEvidence

def fieldsWith (state : Evidence) (f : Facts) : List FactField :=
  [.housing, .deathDuringTerm, .livedTogetherBeforeDeath, .operatedTogetherBeforeDeath].filter
    (fun field => decide (factAt f field = state))

structure Assessment (Terms : Type) where
  decision : Decision Terms
  missingFacts : List FactField
  conflictingFacts : List FactField
  deriving DecidableEq, Repr

def assess (terms : Terms) (f : Facts) : Assessment Terms :=
  ⟨decideEligibility terms f, fieldsWith .missing f, fieldsWith .conflicting f⟩

/-- Assess each identified person independently; output order only follows input
order and is not a legal priority. No candidate is selected as the sole tenant. -/
def assessPeople (terms : Terms) (people : List (Nat × Facts)) : List (Nat × Assessment Terms) :=
  people.map fun (id, f) => (id, assess terms f)

theorem either_established_iff (a b : Evidence) :
    eitherEvidence a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem either_refuted_iff (a b : Evidence) :
    eitherEvidence a b = .refuted ↔ a = .refuted ∧ b = .refuted := by
  cases a <;> cases b <;> decide

theorem either_missing_iff (a b : Evidence) :
    eitherEvidence a b = .missing ↔
      a ≠ .established ∧ b ≠ .established ∧ a ≠ .conflicting ∧ b ≠ .conflicting ∧
        (a = .missing ∨ b = .missing) := by
  cases a <;> cases b <;> decide

theorem either_conflicting_iff (a b : Evidence) :
    eitherEvidence a b = .conflicting ↔
      a ≠ .established ∧ b ≠ .established ∧ (a = .conflicting ∨ b = .conflicting) := by
  cases a <;> cases b <;> decide

theorem both_established_iff (a b : Evidence) :
    bothEvidence a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem both_refuted_iff (a b : Evidence) :
    bothEvidence a b = .refuted ↔ a = .refuted ∨ b = .refuted := by
  cases a <;> cases b <;> decide

theorem both_missing_iff (a b : Evidence) :
    bothEvidence a b = .missing ↔
      a ≠ .refuted ∧ b ≠ .refuted ∧ a ≠ .conflicting ∧ b ≠ .conflicting ∧
        (a = .missing ∨ b = .missing) := by
  cases a <;> cases b <;> decide

theorem both_conflicting_iff (a b : Evidence) :
    bothEvidence a b = .conflicting ↔
      a ≠ .refuted ∧ b ≠ .refuted ∧ (a = .conflicting ∨ b = .conflicting) := by
  cases a <;> cases b <;> decide

/-- The two statutory routes are disjunctive and have the same prerequisites. -/
theorem eligibility_established_iff (f : Facts) :
    eligibility f = .established ↔
      f.housing = .established ∧ f.deathDuringTerm = .established ∧
        (f.livedTogetherBeforeDeath = .established ∨
          f.operatedTogetherBeforeDeath = .established) := by
  simp only [eligibility, both_established_iff, either_established_iff]

/-- Failure of either route alone is insufficient to refute their disjunction. -/
theorem eligibility_refuted_iff (f : Facts) :
    eligibility f = .refuted ↔
      f.housing = .refuted ∨ f.deathDuringTerm = .refuted ∨
        (f.livedTogetherBeforeDeath = .refuted ∧
          f.operatedTogetherBeforeDeath = .refuted) := by
  simp only [eligibility, both_refuted_iff, either_refuted_iff]

theorem permission_iff (terms returned : Terms) (f : Facts) :
    decideEligibility terms f = .mayLeaseOnOriginalContract returned ↔
      eligibility f = .established ∧ terms = returned := by
  cases h : eligibility f <;> simp [decideEligibility, h]

theorem permission_requires_statutory_facts (terms returned : Terms) (f : Facts)
    (h : decideEligibility terms f = .mayLeaseOnOriginalContract returned) :
    f.housing = .established ∧ f.deathDuringTerm = .established ∧
      (f.livedTogetherBeforeDeath = .established ∨
        f.operatedTogetherBeforeDeath = .established) := by
  exact (eligibility_established_iff f).1 ((permission_iff terms returned f).1 h).1

theorem unresolved_time_blocks_permission (terms returned : Terms) (f : Facts)
    (h : f.deathDuringTerm = .missing ∨ f.deathDuringTerm = .conflicting) :
    decideEligibility terms f ≠ .mayLeaseOnOriginalContract returned := by
  intro permission
  have known := (permission_requires_statutory_facts terms returned f permission).2.1
  cases h with
  | inl missing => simp [missing] at known
  | inr conflicting => simp [conflicting] at known

theorem unresolved_relationships_block_permission (terms returned : Terms) (f : Facts)
    (residence : f.livedTogetherBeforeDeath ≠ .established)
    (business : f.operatedTogetherBeforeDeath ≠ .established) :
    decideEligibility terms f ≠ .mayLeaseOnOriginalContract returned := by
  intro permission
  exact (permission_requires_statutory_facts terms returned f permission).2.2.elim residence business

theorem no_eligibility_iff (terms : Terms) (f : Facts) :
    decideEligibility terms f = .noEligibilityUnder732 ↔ eligibility f = .refuted := by
  cases h : eligibility f <;> simp [decideEligibility, h]

theorem needs_evidence_iff (terms : Terms) (f : Facts) :
    decideEligibility terms f = .needsEvidence ↔ eligibility f = .missing := by
  cases h : eligibility f <;> simp [decideEligibility, h]

theorem conflicting_evidence_iff (terms : Terms) (f : Facts) :
    decideEligibility terms f = .conflictingEvidence ↔ eligibility f = .conflicting := by
  cases h : eligibility f <;> simp [decideEligibility, h]

/-- Every field, not just the first missing/conflicting field, is retained. -/
theorem diagnostic_membership_iff (f : Facts) (state : Evidence) (field : FactField) :
    field ∈ fieldsWith state f ↔ factAt f field = state := by
  cases field <;> simp [fieldsWith]

theorem co_resident_qualifies (terms : Terms) (f : Facts)
    (house : f.housing = .established) (time : f.deathDuringTerm = .established)
    (relation : f.livedTogetherBeforeDeath = .established) :
    decideEligibility terms f = .mayLeaseOnOriginalContract terms := by
  apply (permission_iff terms terms f).2
  exact ⟨(eligibility_established_iff f).2 ⟨house, time, Or.inl relation⟩, rfl⟩

theorem co_operator_qualifies (terms : Terms) (f : Facts)
    (house : f.housing = .established) (time : f.deathDuringTerm = .established)
    (relation : f.operatedTogetherBeforeDeath = .established) :
    decideEligibility terms f = .mayLeaseOnOriginalContract terms := by
  apply (permission_iff terms terms f).2
  exact ⟨(eligibility_established_iff f).2 ⟨house, time, Or.inr relation⟩, rfl⟩

theorem neither_relationship_refutes (terms : Terms) (f : Facts)
    (residence : f.livedTogetherBeforeDeath = .refuted)
    (business : f.operatedTogetherBeforeDeath = .refuted) :
    decideEligibility terms f = .noEligibilityUnder732 := by
  apply (no_eligibility_iff terms f).2
  exact (eligibility_refuted_iff f).2 (Or.inr (Or.inr ⟨residence, business⟩))

theorem death_outside_term_refutes (terms : Terms) (f : Facts)
    (time : f.deathDuringTerm = .refuted) :
    decideEligibility terms f = .noEligibilityUnder732 := by
  exact (no_eligibility_iff terms f).2 ((eligibility_refuted_iff f).2 (Or.inr (Or.inl time)))

theorem non_housing_refutes (terms : Terms) (f : Facts) (house : f.housing = .refuted) :
    decideEligibility terms f = .noEligibilityUnder732 := by
  exact (no_eligibility_iff terms f).2 ((eligibility_refuted_iff f).2 (Or.inl house))

theorem kinship_irrelevant (terms : Terms) (f : Facts) (a b : Evidence) :
    assess terms { f with kinship := a } = assess terms { f with kinship := b } := by
  rfl

/-- Every part of the original contract, including any original end or exact rent,
is preserved in every affirmative result; no replacement contract is generated. -/
theorem original_contract_preserved (terms returned : Terms) (f : Facts)
    (h : (assess terms f).decision = .mayLeaseOnOriginalContract returned) :
    returned = terms := by
  exact ((permission_iff terms returned f).1 h).2.symm

theorem contract_projection_preserved (terms returned : Terms) (f : Facts)
    (project : Terms → Value)
    (h : (assess terms f).decision = .mayLeaseOnOriginalContract returned) :
    project returned = project terms := by
  rw [original_contract_preserved terms returned f h]

theorem people_assessed_independently (terms : Terms) (xs ys : List (Nat × Facts)) :
    assessPeople terms (xs ++ ys) = assessPeople terms xs ++ assessPeople terms ys := by
  simp [assessPeople]

/-- Shared nonempty acceptance fixture. The two relationships are separately
recorded; a person need not be a relative or meet both relationship routes. -/
def coResident : Facts := ⟨.established, .established, .established, .refuted, .refuted⟩

def coOperator : Facts := ⟨.established, .established, .refuted, .established, .refuted⟩

def relativeOnly : Facts := ⟨.established, .established, .refuted, .refuted, .established⟩

/-- For every supplied original contract all four outcome branches are inhabited.
These witnesses prevent the universal rule statements from being merely vacuous. -/
theorem outcome_witnesses (terms : Terms) :
    decideEligibility terms coResident = .mayLeaseOnOriginalContract terms ∧
    decideEligibility terms coOperator = .mayLeaseOnOriginalContract terms ∧
    decideEligibility terms relativeOnly = .noEligibilityUnder732 ∧
    decideEligibility terms { coResident with deathDuringTerm := .missing } = .needsEvidence ∧
    decideEligibility terms { coResident with deathDuringTerm := .conflicting } = .conflictingEvidence := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem time_and_relationship_missing_separately (terms : Terms) :
    (assess terms { coResident with deathDuringTerm := .missing }).missingFacts =
      [.deathDuringTerm] ∧
    (assess terms { relativeOnly with livedTogetherBeforeDeath := .missing }).decision =
      .needsEvidence ∧
    (assess terms { relativeOnly with livedTogetherBeforeDeath := .missing }).missingFacts =
      [.livedTogetherBeforeDeath] := by
  exact ⟨rfl, rfl, rfl⟩

theorem independent_route_retains_conflict (terms : Terms) :
    let f := { coResident with operatedTogetherBeforeDeath := .conflicting }
    (assess terms f).decision = .mayLeaseOnOriginalContract terms ∧
    (assess terms f).conflictingFacts = [.operatedTogetherBeforeDeath] := by
  exact ⟨rfl, rfl⟩

theorem multiple_people_no_selection (terms : Terms) :
    assessPeople terms [(1, coResident), (2, coOperator)] =
      [(1, assess terms coResident), (2, assess terms coOperator)] ∧
    assessPeople terms [(2, coOperator), (1, coResident)] =
      [(2, assess terms coOperator), (1, assess terms coResident)] := by
  exact ⟨rfl, rfl⟩

-- Additional executable boundaries: a refuted route is not a missing route;
-- both routes may hold; missing time cannot create permission; decisive negatives
-- never erase other evidence issues. Terms here are (original last day, rent in fen).
example :
    decideEligibility (300, 12345) { coResident with deathDuringTerm := .refuted } =
      .noEligibilityUnder732 ∧
    decideEligibility (300, 12345) { coResident with housing := .refuted } =
      .noEligibilityUnder732 ∧
    decideEligibility (300, 12345) { coResident with operatedTogetherBeforeDeath := .established } =
      .mayLeaseOnOriginalContract (300, 12345) ∧
    decideEligibility (300, 12345) { coResident with operatedTogetherBeforeDeath := .missing } =
      .mayLeaseOnOriginalContract (300, 12345) ∧
    decideEligibility (300, 12345) { coOperator with livedTogetherBeforeDeath := .missing } =
      .mayLeaseOnOriginalContract (300, 12345) ∧
    decideEligibility (300, 12345) { relativeOnly with
      livedTogetherBeforeDeath := .missing, operatedTogetherBeforeDeath := .missing } =
      .needsEvidence ∧
    decideEligibility (300, 12345) { relativeOnly with livedTogetherBeforeDeath := .conflicting } =
      .conflictingEvidence ∧
    (assess (300, 12345) { coResident with
      deathDuringTerm := .refuted, operatedTogetherBeforeDeath := .conflicting }).conflictingFacts =
      [.operatedTogetherBeforeDeath] := by decide

def demoOutput : IO Unit := do
  let terms : Nat × Nat := (300, 12345)
  IO.println "民法典第732条：仅核验按原合同租赁房屋的资格（不产生自动承租、顺位或延期）"
  for (label, facts) in [
      ("生前共同居住、非亲属", coResident),
      ("生前共同经营、非亲属", coOperator),
      ("仅有亲属身份、两种共同关系均否", relativeOnly),
      ("租期外死亡", { coResident with deathDuringTerm := .refuted }),
      ("死亡与租期关系缺证", { coResident with deathDuringTerm := .missing }),
      ("共同关系缺证", { relativeOnly with livedTogetherBeforeDeath := .missing }),
      ("死亡与租期关系冲突", { coResident with deathDuringTerm := .conflicting }),
      ("共同关系冲突", { relativeOnly with livedTogetherBeforeDeath := .conflicting })] do
    IO.println s!"  {label}: {repr (assess terms facts)}"
  IO.println "  原合同样例载荷：(末日300，租金12345分)，所有资格成立结果原样保留。"

end CnLaw.Semantics.TenantDeath
