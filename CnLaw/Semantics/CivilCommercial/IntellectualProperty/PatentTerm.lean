import Std

/-! 专利法第 28、39、40、42 条第一款与实施细则第 12 条。
普通国内申请。仅核验法定基础期限和生效起点，不作存续结论。 -/
namespace CnLaw.Semantics.PatentTerm

inductive Kind where
  | invention | utility | design
  deriving DecidableEq, Repr

def years : Kind → Nat
  | .invention => 20
  | .utility => 10
  | .design => 15

/-- 公历序日（0001-01-01 为 1）。由外部核定指定申请日、年数的期满终止日，
即基础期限的右开端点，遇节假日不顺延。 -/
abbrev Calendar := Nat → Nat → Option Nat

structure Record where
  kind : Kind
  filed : Nat
  priority : Option Nat
  announced : Option Nat

inductive Term where
  | priorLaw | missingCalendar | inconsistent
  | ends (day : Nat)
  deriving DecidableEq, Repr

/-- 559 号公告第 1 条的专利法分界。优先权证据不影响期限本身。 -/
def base (cal : Calendar) (r : Record) : Term :=
  if r.filed < 737942 then .priorLaw
  else match cal r.filed (years r.kind) with
    | none => .missingCalendar
    | some d => if r.filed < d then .ends d else .inconsistent

inductive Onset where
  | outside | noEvidence | inverted | before | reached
  deriving DecidableEq, Repr

/-- 只回答公告起点是否已到。即使为 reached，也不能推出查询日仍在保护期内。 -/
def onset (r : Record) (asOf : Nat) : Onset :=
  if r.filed < 737942 then .outside
  else if r.priority.any (· > r.filed) then .inverted
  else match r.announced with
    | none => .noEvidence
    | some g =>
      if g < r.filed then .inverted
      else if asOf < g then .before else .reached

theorem previous_law (cal : Calendar) (r : Record) (t : Nat) :
    (base cal r = .priorLaw ↔ r.filed < 737942) ∧
    (onset r t = .outside ↔ r.filed < 737942) := by
  unfold base onset
  grind

theorem term_iff (cal : Calendar) (r : Record) (d : Nat) :
    base cal r = .ends d ↔ 737942 ≤ r.filed ∧
      cal r.filed (years r.kind) = some d ∧ r.filed < d := by
  unfold base
  cases cal r.filed (years r.kind) <;> simp <;> grind

theorem unchanged (cal : Calendar) (r : Record) (p g : Option Nat) :
    base cal { r with priority := p, announced := g } = base cal r := rfl

theorem incomplete (cal : Calendar) (r : Record) (h : 737942 ≤ r.filed) :
    (base cal r = .missingCalendar ↔ cal r.filed (years r.kind) = none) ∧
    (base cal r = .inconsistent ↔
      ∃ d, cal r.filed (years r.kind) = some d ∧ d ≤ r.filed) := by
  unfold base
  rw [ite_eq_right (by omega)]
  cases cal r.filed (years r.kind) <;> simp
  split <;> simp_all

theorem reached_iff (r : Record) (t : Nat) :
    onset r t = .reached ↔ 737942 ≤ r.filed ∧ r.priority.any (· > r.filed) = false ∧
      ∃ g, r.announced = some g ∧ r.filed ≤ g ∧ g ≤ t := by
  unfold onset
  cases r.announced <;> simp <;> grind

theorem before_announcement (r : Record) (t g : Nat) (hg : r.announced = some g)
    (ht : t < g) : onset r t ≠ .reached := by
  rw [Ne, reached_iff]
  grind

theorem missing (r : Record) (t : Nat) :
    onset r t = .noEvidence ↔ 737942 ≤ r.filed ∧
      r.priority.any (· > r.filed) = false ∧ r.announced = none := by
  unfold onset
  cases r.announced <;> simp <;> grind

theorem inverted (r : Record) (t : Nat) :
    onset r t = .inverted ↔ 737942 ≤ r.filed ∧
      (r.priority.any (· > r.filed) = true ∨ r.announced.any (· < r.filed) = true) := by
  unfold onset
  cases r.announced <;> simp <;> grind

-- 2024-06-01 同一申请日的三个周年端点。
private def sample : Calendar
  | 739038, 20 => some 746343
  | 739038, 10 => some 742690
  | 739038, 15 => some 744516
  | _, _ => none

private def record (k : Kind) : Record := ⟨k, 739038, some 739000, some 739500⟩

example : base sample (record .invention) = .ends 746343 ∧
    base sample (record .utility) = .ends 742690 ∧
    base sample (record .design) = .ends 744516 := by decide
example : base sample { record .design with priority := none, announced := some 740000 } =
    base sample (record .design) := by decide
example : onset { record .design with priority := some 739039 } 739500 = .inverted := by decide
example : onset (record .design) 739499 = .before ∧
    onset (record .design) 739500 = .reached := by decide
example : onset { record .utility with announced := none } 739500 = .noEvidence ∧
    onset { record .utility with announced := some 739037 } 739500 = .inverted := by decide
example : base sample { record .design with filed := 737941 } = .priorLaw ∧
    base sample { record .design with filed := 737942 } = .missingCalendar := by decide
example : base (fun d _ => some d) (record .design) = .inconsistent := by decide

end CnLaw.Semantics.PatentTerm
