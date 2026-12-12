import CnLaw.Kernel.Basic

/-!
# 女职工劳动保护中的按人罚款与固定区间

《女职工劳动保护特别规定》（国务院令第 619 号，2012 年 4 月 28 日施行）
第 13 条及其引用条款，见 corpus/women_workers_protection.md。
限一项已核实的用人单位违法行为。部门名称沿用原文，均为县级以上人民政府的部门。
受侵害女职工人数和情节严重与否由外部核实。金额采用整数分。
-/

namespace CnLaw.Semantics.WomenWorkerPenalty

/-- 第 6、7、9 条及附录。第 7 条含生育和流产两款。 -/
inductive Violation where
  | art6p1 | art6p2 | art6p3
  | art7
  | art9p1 | art9p2
  | appendixI | appendixII | appendixIII | appendixIV
  deriving DecidableEq, Repr

inductive Route where
  | hrCorrection      -- 人力资源社会保障行政部门责令限期改正，按人罚款
  | safetyCorrection  -- 安全生产监督管理部门责令限期改正，按人罚款
  | safetyTreatment   -- 安全生产监督管理部门责令限期治理，固定罚款区间
  | unlisted          -- 第 13 条没有列举这一款
  deriving DecidableEq, Repr

def route : Violation → Route
  | .art6p2 | .art7 | .art9p1 => .hrCorrection
  | .appendixI | .appendixII => .safetyCorrection
  | .appendixIII | .appendixIV => .safetyTreatment
  | .art6p1 | .art6p3 | .art9p2 => .unlisted

theorem reference_iff (v : Violation) :
    (route v = .hrCorrection ↔ v = .art6p2 ∨ v = .art7 ∨ v = .art9p1) ∧
    (route v = .safetyCorrection ↔ v = .appendixI ∨ v = .appendixII) ∧
    (route v = .safetyTreatment ↔ v = .appendixIII ∨ v = .appendixIV) ∧
    (route v = .unlisted ↔ v = .art6p1 ∨ v = .art6p3 ∨ v = .art9p2) := by
  cases v <;> decide

inductive Further where
  | noTrigger
  | review
  | stopWorkOrRequestClosure
  deriving DecidableEq, Repr

/-- 第 13 条第 2 款末句。责令停止有关作业，或者提请有关人民政府
按国务院规定的权限责令关闭。模型不作选择，也不直接作关闭决定。 -/
def further (v : Violation) (serious : Option Bool) : Further :=
  if route v = .safetyTreatment then
    match serious with
    | some true => .stopWorkOrRequestClosure
    | some false => .noTrigger
    | none => .review
  else .noTrigger

theorem further_iff (v : Violation) (s : Option Bool) :
    (further v s = .stopWorkOrRequestClosure ↔
      (v = .appendixIII ∨ v = .appendixIV) ∧ s = some true) ∧
    (further v s = .review ↔ (v = .appendixIII ∨ v = .appendixIV) ∧ s = none) := by
  have h := (reference_iff v).2.2.1
  unfold further
  split <;> grind

/-- 纯算术见证。按人标准逐人相加，不假定行政机关实际逐笔选择罚款数额。
零人只用于归纳起点，不能据此输出零元罚款。 -/
inductive PerPersonTotal : Nat → Nat → Prop where
  | empty : PerPersonTotal 0 0
  | add {n total x : Nat} (prev : PerPersonTotal n total)
      (lower : 100000 ≤ x) (upper : x ≤ 500000) : PerPersonTotal (n + 1) (total + x)

theorem sum_bounds {n total : Nat} (h : PerPersonTotal n total) :
    n * 100000 ≤ total ∧ total ≤ n * 500000 := by
  induction h with
  | empty => decide
  | add _ lower upper ih =>
    rw [Nat.succ_mul, Nat.succ_mul]
    exact ⟨Nat.add_le_add ih.1 lower, Nat.add_le_add ih.2 upper⟩

/-- 一次拆分，同时保留前面各人的总区间与末人的区间。 -/
theorem split_amount (lo hi total : Nat) (ordered : lo ≤ hi)
    (h : lo + 100000 ≤ total ∧ total ≤ hi + 500000) :
    ∃ rest last, lo ≤ rest ∧ rest ≤ hi ∧
      100000 ≤ last ∧ last ≤ 500000 ∧ total = rest + last := by
  let last := min 500000 (total - lo)
  refine ⟨total - last, last, ?_⟩
  unfold last
  omega

/-- 区间内每一个整数分总额都能分解。先为前 n 人保留下限，再给末人至多 5000 元。 -/
theorem sum_iff (n total : Nat) :
    PerPersonTotal n total ↔ n * 100000 ≤ total ∧ total ≤ n * 500000 := by
  refine ⟨sum_bounds, ?_⟩
  induction n generalizing total with
  | zero =>
    intro h
    have hz : total = 0 := by omega
    rw [hz]
    exact .empty
  | succ n ih =>
    intro h
    simp only [Nat.succ_mul] at h
    obtain ⟨rest, last, hl, hu, lower, upper, eq⟩ :=
      split_amount _ _ total (Nat.mul_le_mul_left n (by decide : 100000 ≤ 500000)) h
    rw [eq]
    exact .add (ih rest ⟨hl, hu⟩) lower upper

inductive Band where
  | unlisted
  | missingCount
  | invalidCount
  | range (lowerFen upperFen : Nat)
  deriving DecidableEq, Repr

def byPerson (v : Violation) : Prop :=
  route v = .hrCorrection ∨ route v = .safetyCorrection

/-- 人数只供按人计额使用，固定区间不读取人数。 -/
def band (v : Violation) (count : Option Nat) : Band :=
  match route v with
  | .unlisted => .unlisted
  | .safetyTreatment => .range 5000000 30000000
  | .hrCorrection | .safetyCorrection =>
    match count with
    | none => .missingCount
    | some 0 => .invalidCount
    | some (n + 1) => .range ((n + 1) * 100000) ((n + 1) * 500000)

theorem count_errors_iff (v : Violation) (c : Option Nat) :
    (band v c = .missingCount ↔ byPerson v ∧ c = none) ∧
    (band v c = .invalidCount ↔ byPerson v ∧ c = some 0) ∧
    (band v c = .unlisted ↔ route v = .unlisted) := by
  unfold band byPerson
  split <;> grind

theorem fixed_band (v : Violation) (c : Option Nat) (h : route v = .safetyTreatment) :
    band v c = .range 5000000 30000000 := by
  simp [band, h]

theorem per_person_band (v : Violation) (n : Nat) (h : byPerson v) (hn : 0 < n) :
    band v (some n) = .range (n * 100000) (n * 500000) := by
  cases n with
  | zero => omega
  | succ n => rcases h with h | h <;> simp [band, h]

/-- 只查询已给区间是否包含金额。无区间时返回 false，调用方仍须读取 band 的原因。 -/
def contains (b : Band) (fen : Nat) : Bool :=
  match b with
  | .range lo hi => decide (lo ≤ fen ∧ fen ≤ hi)
  | _ => false

theorem no_amount_without_count (v : Violation) (h : byPerson v) (x : Nat) :
    contains (band v none) x = false ∧ contains (band v (some 0)) x = false := by
  rw [(count_errors_iff v none).1.mpr ⟨h, rfl⟩,
      (count_errors_iff v (some 0)).2.1.mpr ⟨h, rfl⟩]
  exact ⟨rfl, rfl⟩

/-- 数值核验与逐人相加等价，并单独排除零人。 -/
theorem amount_iff (v : Violation) (n x : Nat) (h : byPerson v) :
    contains (band v (some n)) x = true ↔ 0 < n ∧ PerPersonTotal n x := by
  by_cases hn : n = 0
  · subst n
    rw [((count_errors_iff v (some 0)).2.1).mpr ⟨h, rfl⟩]
    simp [contains]
  · have hp : 0 < n := Nat.pos_of_ne_zero hn
    rw [per_person_band v n h hp]
    simp [contains, sum_iff, hp]

theorem positive_ordered (v : Violation) (c : Option Nat) (lo hi : Nat)
    (h : band v c = .range lo hi) : 0 < lo ∧ lo ≤ hi := by
  unfold band at h
  split at h <;> try contradiction
  all_goals first | (injection h; omega) | (split at h <;> grind)

theorem exact_edges (v : Violation) (c : Option Nat) (lo hi : Nat)
    (h : band v c = .range lo hi) :
    contains (band v c) 0 = false ∧ contains (band v c) (lo - 1) = false ∧
    contains (band v c) lo = true ∧ contains (band v c) hi = true ∧
    contains (band v c) (hi + 1) = false := by
  have bounds := positive_ordered v c lo hi h
  simp [h, contains]
  omega

example : band .art7 (some 2) = .range 200000 1000000 := rfl
example : band .appendixIII (some 2) = .range 5000000 30000000 := rfl
example : band .art9p2 (some 2) = .unlisted := rfl
example : further .appendixII (some true) = .noTrigger := rfl

def demoOutput : IO Unit := do
  let leave := band .art7 (some 2)
  let pregnancy := band .appendixIII (some 2)
  IO.println s!"女职工劳动保护特别规定第13条，两人产假违规罚款2000至10000元 {leave == .range 200000 1000000}，附录第三条违规仍为5万至30万元 {pregnancy == .range 5000000 30000000}，仅第9条第2款在列 {band .art9p2 (some 2) != .unlisted}"

end CnLaw.Semantics.WomenWorkerPenalty
