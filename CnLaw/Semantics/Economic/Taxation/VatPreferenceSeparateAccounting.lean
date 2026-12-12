import Std

/-!
VAT Law arts. 26, 38 (effective 2026-01-01):
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
Only the separate-sales-accounting condition for one identified preference
project in concurrent operations. Not art. 12 rate separation or input allocation.
-/
namespace CnLaw.Semantics.VatPreferenceSeparateAccounting

/-- Positive opaque IDs, externally resolved in one namespace. The period ID
identifies the exact covered period within the applicable year, not a month number. -/
structure Key where
  taxpayer : Nat
  year : Nat
  period : Nat
  project : Nat
  deriving DecidableEq, Repr

structure Request where
  key : Key
  applicableVersion : Option Bool
  concurrentOperations : Option Bool
  /-- Identified as a VAT preference project for review, not final entitlement. -/
  preferenceProject : Option Bool
  deriving DecidableEq, Repr

/-- Final findings about separate accounting of project sales only. An
allocation or reconciliation without independent verification proves neither
compliance nor failure. Unknown includes unresolved or partial records. -/
inductive Evidence
  | separatelyAccounted
  | confirmedNotSeparate
  | allocationOnly
  | unknown
  deriving DecidableEq, Repr

structure Record where
  key : Key
  evidence : Evidence
  deriving DecidableEq, Repr

inductive Result
  | conditionMet
  | preferenceBarred
  deriving DecidableEq, Repr

def InScope (q : Request) : Prop :=
  2026 ≤ q.key.year ∧ 0 < q.key.taxpayer ∧ 0 < q.key.period ∧ 0 < q.key.project ∧
  q.applicableVersion = some true ∧ q.concurrentOperations = some true ∧
  q.preferenceProject = some true

instance (q : Request) : Decidable (InScope q) := by unfold InScope; infer_instance

/-- Review findings, not individual ledger lines. Duplicate matches require
resolution even if they agree. Unrelated projects never supply evidence. -/
def matching (q : Request) (rs : List Record) : List Evidence :=
  (rs.filter fun r => decide (r.key = q.key)).map Record.evidence

def assess (q : Request) (rs : List Record) : Option Result :=
  if InScope q then
    match matching q rs with
    | [.separatelyAccounted] => some .conditionMet
    | [.confirmedNotSeparate] => some .preferenceBarred
    | _ => none
  else none

theorem met_iff (q : Request) (rs : List Record) :
    assess q rs = some .conditionMet ↔
      InScope q ∧ matching q rs = [.separatelyAccounted] := by
  unfold assess
  split <;> simp_all
  split <;> simp_all

theorem barred_iff (q : Request) (rs : List Record) :
    assess q rs = some .preferenceBarred ↔
      InScope q ∧ matching q rs = [.confirmedNotSeparate] := by
  unfold assess
  split <;> simp_all
  split <;> simp_all

theorem none_iff (q : Request) (rs : List Record) :
    assess q rs = none ↔ ¬ InScope q ∨
      (matching q rs ≠ [.separatelyAccounted] ∧ matching q rs ≠ [.confirmedNotSeparate]) := by
  by_cases h : InScope q
  · have a := met_iff q rs
    have b := barred_iff q rs
    simp only [h, true_and] at a b
    simp only [ne_eq, ← a, ← b]
    cases assess q rs with
    | none => simp
    | some r => cases r <;> simp [h]
  · simp [assess, h]

theorem other_key (q : Request) (r : Record) (rs : List Record) (h : r.key ≠ q.key) :
    assess q (r :: rs) = assess q rs := by
  simp [assess, matching, h]

theorem unrelated_batch (q : Request) (extra rs : List Record)
    (h : ∀ r ∈ extra, r.key ≠ q.key) : assess q (extra ++ rs) = assess q rs := by
  induction extra with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.cons_append, other_key q r _ (h r (by simp))]
    exact ih (fun t ht => h t (by simp [ht]))

theorem insert_other (q : Request) (r : Record) (xs ys : List Record) (h : r.key ≠ q.key) :
    assess q (xs ++ r :: ys) = assess q (xs ++ ys) := by
  simp [assess, matching, List.filter_append, h]

theorem duplicate (q : Request) (a b : Evidence) (rs : List Record) :
    assess q (⟨q.key, a⟩ :: ⟨q.key, b⟩ :: rs) = none := by
  simp [assess, matching]

theorem allocation_insufficient (q : Request) :
    assess q [⟨q.key, .allocationOnly⟩] = none := by
  simp [assess, matching]

private def projectA : Request := ⟨⟨1, 2026, 5, 11⟩, some true, some true, some true⟩
private def projectB : Request := { projectA with key.project := 12 }
private def a : Record := ⟨projectA.key, .separatelyAccounted⟩
private def b : Record := ⟨projectB.key, .confirmedNotSeparate⟩

example : assess projectA [a, b] = some .conditionMet := by decide
example : assess projectB [a, b] = some .preferenceBarred := by decide
example : assess projectA [b] = none := by decide
example : assess projectB [a] = none := by decide
example : assess projectA [] = none := by decide
example : assess projectA [a, b, a] = none := by decide
example : assess projectA [a, { a with evidence := .confirmedNotSeparate }] = none := by decide
example : assess projectA [{ a with evidence := .unknown }] = none := by decide
example : assess projectA [{ a with evidence := .allocationOnly }] = none := by decide
example : assess projectA [{ a with key.taxpayer := 2 }] = none := by decide
example : assess projectA [{ a with key.year := 2027 }] = none := by decide
example : assess projectA [{ a with key.period := 6 }] = none := by decide
example : assess { projectA with key.year := 2025 } [{ a with key.year := 2025 }] = none := by decide
example : assess { projectA with concurrentOperations := none } [a] = none := by decide
example : assess { projectB with concurrentOperations := some false } [b] = none := by decide
example : assess { projectA with applicableVersion := none } [a] = none := by decide
example : assess { projectA with preferenceProject := some false } [a] = none := by decide
example : assess { projectA with key.project := 0 } [{ a with key.project := 0 }] = none := by decide

end CnLaw.Semantics.VatPreferenceSeparateAccounting
