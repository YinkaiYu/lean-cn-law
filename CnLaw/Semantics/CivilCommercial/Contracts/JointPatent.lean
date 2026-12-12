import Init

/-!
《民法典》第 860 条（2021-01-01 起），corpus/civil_code_contracts.md。
限定已核实的合作开发发明创造、完整去重名册。每人一项意思表示。
另约按本次核验的具体事项分别输入，反对申请不按放弃处理。
-/
namespace CnLaw.Semantics.JointPatent

inductive Position where
  | join | waive | object | conflict | missing
  deriving Repr, DecidableEq

inductive Filing where
  | shared | soleRemaining | jointRemaining (count : Nat)
  | barred | applyTerms | inconsistent | review
  deriving Repr, DecidableEq

/-- An established objection by any party controls the filing screen.
A conflicting record for a single party is not an established objection.
The default waiver branch models exactly one waiver. -/
def file (votes : List Position) (otherTerms : Option Bool) : Filing :=
  if votes.length < 2 then .review
  else if .object ∈ votes then .barred
  else if .conflict ∈ votes then .inconsistent
  else if .missing ∈ votes then .review
  else match otherTerms with
  | none => .review
  | some true => .applyTerms
  | some false =>
    match votes.count .waive with
    | 0 => .shared
    | 1 => if votes.length = 2 then .soleRemaining else .jointRemaining (votes.length - 1)
    | _ => .review

/-- A separate historic fact: the other applicants obtained this patent
on the waiver route. No grant follows merely from eligibility to file. -/
def freeUse (declaredWaiver grantOnThisRoute : Option Bool) : Option Bool :=
  if declaredWaiver = some false ∨ grantOnThisRoute = some false then some false
  else if declaredWaiver = some true ∧ grantOnThisRoute = some true then some true
  else none

inductive Priority where
  | equalTermsRight | noTrigger | applyTerms | review
  deriving Repr, DecidableEq

/-- A transfer of a co-owned application right to be assessed for another
co-developer. This is separate from filing and from transfer of a patent. -/
def priority (otherTerms transfer equal : Option Bool) : Priority :=
  match otherTerms, transfer, equal with
  | some true, _, _ => .applyTerms
  | some false, some true, some true => .equalTermsRight
  | some false, some false, _ | some false, _, some false => .noTrigger
  | _, _, _ => .review

theorem bad_roster (vs t) (h : List.length vs < 2) : file vs t = .review := by
  simp [file,h]

theorem objection_blocks (vs : List Position) (t) (h : 2 ≤ vs.length)
    (o : .object ∈ vs) : file vs t = .barred := by
  simp [file, Nat.not_lt.mpr h, o]

theorem conflict_separate (vs : List Position) (t) (h : 2 ≤ vs.length)
    (o : .object ∉ vs) (c : .conflict ∈ vs) : file vs t = .inconsistent := by
  simp [file, Nat.not_lt.mpr h, o,c]

theorem missing_position (vs : List Position) (t) (h : 2 ≤ vs.length)
    (o : .object ∉ vs) (c : .conflict ∉ vs) (m : .missing ∈ vs) :
    file vs t = .review := by
  simp [file, Nat.not_lt.mpr h,o,c,m]

theorem single_waiver (vs : List Position) (h : 2 ≤ vs.length)
    (o : .object ∉ vs) (c : .conflict ∉ vs) (m : .missing ∉ vs)
    (w : vs.count .waive = 1) :
    file vs (some false) =
      (if vs.length = 2 then .soleRemaining else .jointRemaining (vs.length - 1)) := by
  simp [file, Nat.not_lt.mpr h,o,c,m,w]

theorem free_use_iff (w g) : freeUse w g = some true ↔ w = some true ∧ g = some true := by
  simp [freeUse]
  grind

theorem grant_missing : freeUse (some true) none = none := rfl

theorem priority_iff (t x e) : priority t x e = .equalTermsRight ↔
    t = some false ∧ x = some true ∧ e = some true := by
  unfold priority
  split <;> simp_all <;> grind

theorem three_party_example :
    file [.join,.join,.join] (some false) = .shared ∧
    file [.join,.waive,.join] (some false) = .jointRemaining 2 ∧
    file [.join,.object,.join] (some false) = .barred ∧
    file [.waive,.join,.object] (some true) = .barred ∧
    file [.join,.waive,.join] (some true) = .applyTerms ∧
    file [.join,.waive] (some false) = .soleRemaining ∧
    freeUse (some true) (some true) = some true ∧
    freeUse (some true) (some false) = some false ∧
    priority (some false) (some true) (some true) = .equalTermsRight ∧
    priority (some false) (some true) (some false) = .noTrigger := by decide

def demoOutput : IO Unit := do
  IO.println s!"第860条 三方一人放弃：{repr (file [.join,.waive,.join] (some false))}"
  IO.println s!"第860条 三方一人反对：{repr (file [.join,.object,.join] (some false))}"

end CnLaw.Semantics.JointPatent
