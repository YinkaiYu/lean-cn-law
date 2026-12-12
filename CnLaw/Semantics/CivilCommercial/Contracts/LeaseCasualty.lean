import Init

/-!
《民法典》第七百二十九条（2021-01-01 起施行），见 corpus/civil_code_contracts.md。
只在已确认适用的租赁关系内筛查两项救济。第二句未重复第一句的归责用语，
对归责有争议或可归责于承租人的情形保留法律复核，不作否定推论。
-/

namespace CnLaw.Semantics.LeaseCasualty

inductive Event where
  | intact | partialDamage | totalDamage | partialLoss | totalLoss
  deriving DecidableEq, Repr

inductive Cause where
  | notAttributable | attributable | disputed
  deriving DecidableEq, Repr

/-- None denotes missing evidence. The last field records causal frustration
of the contract purpose by this event, not just inability to use one part. -/
structure Facts where
  event : Option Event
  cause : Option Cause
  defeatsPurpose : Option Bool

inductive Finding where
  | eligible | conditionAbsent | review
  deriving DecidableEq, Repr

structure Result where
  rentRequest : Finding
  termination : Finding
  deriving DecidableEq, Repr

/-- The caller establishes the lease and judicially relevant facts.
No calculation of rent, automatic termination or allocation of liability. -/
def assess (f : Facts) : Result :=
  match f.event with
  | none => ⟨.review, .review⟩
  | some .intact => ⟨.conditionAbsent, .conditionAbsent⟩
  | some _ =>
    let rent := match f.cause with
      | some .notAttributable => Finding.eligible
      | some .attributable => .conditionAbsent
      | _ => .review
    let cancel := match f.defeatsPurpose, f.cause with
      | some false, _ => Finding.conditionAbsent
      | some true, some .notAttributable => .eligible
      | _, _ => .review
    ⟨rent, cancel⟩

def casualty (f : Facts) : Prop :=
  ∃ e, f.event = some e ∧ e ≠ Event.intact

theorem missing_event (c p) :
    assess ⟨none, c, p⟩ = ⟨.review, .review⟩ := rfl

theorem intact_excludes_both (c p) :
    assess ⟨some .intact, c, p⟩ = ⟨.conditionAbsent, .conditionAbsent⟩ := rfl

theorem rent_iff (f : Facts) :
    (assess f).rentRequest = .eligible ↔
      casualty f ∧ f.cause = some .notAttributable := by
  obtain ⟨e,c,p⟩ := f
  cases e with
  | none => simp [assess, casualty]
  | some e =>
    cases e <;> cases c with
    | none => simp [assess, casualty]
    | some c => cases c <;> simp [assess, casualty]

/-- Characterizes a positive screen within the undisputed model scope. -/
theorem termination_iff (f : Facts) :
    (assess f).termination = .eligible ↔
      (assess f).rentRequest = .eligible ∧ f.defeatsPurpose = some true := by
  obtain ⟨e,c,p⟩ := f
  cases e with
  | none => simp [assess]
  | some e =>
    cases e <;> cases c with
    | none => cases p <;> simp [assess] <;> rename_i b <;> cases b <;> decide
    | some c =>
      cases c <;> cases p with
      | none => decide
      | some b => cases b <;> decide

theorem rent_independent_of_purpose (e c p q) :
    (assess ⟨e,c,p⟩).rentRequest = (assess ⟨e,c,q⟩).rentRequest := by
  cases e with
  | none => rfl
  | some e => cases e <;> rfl

theorem missing_purpose (e : Event) (h : e ≠ .intact) (c) :
    (assess ⟨some e,c,none⟩).termination = .review := by
  cases e <;> first | contradiction | rfl

theorem purpose_preserved (e : Event) (c) :
    (assess ⟨some e,c,some false⟩).termination = .conditionAbsent := by
  cases e <;> rfl

theorem unresolved_cause (e : Event) (h : e ≠ .intact) (c : Option Cause)
    (u : c = none ∨ c = some .disputed) (p) :
    assess ⟨some e,c,p⟩ =
      ⟨.review, if p = some false then .conditionAbsent else .review⟩ := by
  rcases u with rfl | rfl <;> cases e <;> try contradiction
  all_goals cases p with
    | none => rfl
    | some b => cases b <;> rfl

theorem attributable_review (e : Event) (h : e ≠ .intact) :
    assess ⟨some e,some .attributable,some true⟩ = ⟨.conditionAbsent,.review⟩ := by
  cases e <;> first | contradiction | rfl

theorem purpose_switch (e : Event) (h : e ≠ .intact) :
    assess ⟨some e,some .notAttributable,some false⟩ = ⟨.eligible,.conditionAbsent⟩ ∧
    assess ⟨some e,some .notAttributable,some true⟩ = ⟨.eligible,.eligible⟩ := by
  cases e <;> first | contradiction | exact ⟨rfl,rfl⟩

theorem partial_and_total_examples :
    assess ⟨some .partialDamage,some .notAttributable,some false⟩ = ⟨.eligible,.conditionAbsent⟩ ∧
    assess ⟨some .partialDamage,some .notAttributable,some true⟩ = ⟨.eligible,.eligible⟩ ∧
    assess ⟨some .totalLoss,some .notAttributable,some true⟩ = ⟨.eligible,.eligible⟩ := by
  decide

def demoOutput : IO Unit := do
  IO.println "《民法典》第729条：租金请求与解除条件"
  for f in [Facts.mk (some .partialDamage) (some .notAttributable) (some false),
            Facts.mk (some .partialDamage) (some .notAttributable) (some true),
            Facts.mk (some .totalLoss) (some .notAttributable) (some true),
            Facts.mk (some .partialLoss) (some .disputed) (some true)] do
    IO.println s!"    {repr f.event} / {repr f.cause} / {repr f.defeatsPurpose} → {repr (assess f)}"

end CnLaw.Semantics.LeaseCasualty
