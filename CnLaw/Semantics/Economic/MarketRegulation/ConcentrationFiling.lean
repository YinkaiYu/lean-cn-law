import CnLawNational.S.Economic.S041

/-!
# 经营者集中申报筛查

《反垄断法》（2022 年修正）第 25–27 条，《国务院关于经营者集中申报标准的规定》
第 3 条（2018 与 2024 年两版）及 2024 年版第 4 条。旧版只作同一组营业额的数值回测。
限尚未实施、未收到个案申报要求的集中。专门行业口径、控制关系、参与者身份与
范围、去重和上一会计年度营业额均在外部核定。金额为人民币分。
-/

namespace CnLaw.Semantics.ConcentrationFiling
open CnLawNational.S.Economic.S041

theorem source_locations :
    [Loc.mk s_25 "1" (some 0), ⟨s_26, "1", some 0⟩, ⟨s_26, "2", some 1⟩,
     ⟨s_27, "1", some 0⟩].all Loc.inForce = true ∧
    s_25.childPaths = [[1,1], [1,2], [1,3]] ∧ s_27.childPaths = [[1,1], [1,2]] := by
  decide

/-- 每个参与者一行。将全球额拆为境内和其余部分，以免把境内额重复相加。 -/
structure Revenue where
  domestic : Nat
  rest : Nat
  deriving DecidableEq, Repr

def domesticTotal (xs : List Revenue) := (xs.map Revenue.domestic).sum

def worldTotal (xs : List Revenue) := domesticTotal xs + (xs.map Revenue.rest).sum

def above (floor : Nat) (xs : List Revenue) :=
  xs.countP (fun r => decide (floor < r.domestic))

/-- 一亿元折合一百亿分。 -/
def yi : Nat := 10000000000

/-- 两条合计路径共享“至少两个参与者各自在境内严格超过”的条件。 -/
def reaches (world china each : Nat) (xs : List Revenue) : Bool :=
  decide ((world < worldTotal xs ∨ china < domesticTotal xs) ∧ 2 ≤ above each xs)

def previous := reaches (100 * yi) (20 * yi) (4 * yi)
def current := reaches (120 * yi) (40 * yi) (8 * yi)

theorem current_iff (xs : List Revenue) :
    current xs = true ↔
      (120 * yi < worldTotal xs ∧ 2 ≤ above (8 * yi) xs) ∨
      (40 * yi < domesticTotal xs ∧ 2 ≤ above (8 * yi) xs) := by
  simp only [current, reaches, decide_eq_true_eq]
  omega

theorem headcount_veto (xs : List Revenue) (h : above (8 * yi) xs < 2) :
    current xs = false := by
  simp [current, reaches, h]

theorem totals_veto (xs : List Revenue)
    (hg : worldTotal xs ≤ 120 * yi) (hd : domesticTotal xs ≤ 40 * yi) :
    current xs = false := by
  simp [current, reaches, Nat.not_lt.mpr hg, Nat.not_lt.mpr hd]

theorem strict_member (n other : Nat) (xs : List Revenue) :
    above n (⟨n, other⟩ :: xs) = above n xs ∧
    above n (⟨n + 1, other⟩ :: xs) = above n xs + 1 := by
  simp [above]

theorem count_antitone (a b : Nat) (h : a ≤ b) (xs : List Revenue) :
    above b xs ≤ above a xs := by
  induction xs with
  | nil => simp [above]
  | cons r xs ih =>
    simp only [above, List.countP_cons, decide_eq_true_eq] at ih ⊢
    split <;> split <;> omega

/-- 任意长度名单，调高三道门槛只能缩小达到数值标准的交易集合。 -/
theorem current_implies_previous (xs : List Revenue) (h : current xs = true) :
    previous xs = true := by
  have hc := count_antitone (4 * yi) (8 * yi) (by decide) xs
  simp only [current, previous, reaches, decide_eq_true_eq] at h ⊢
  omega

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem roster_order {xs ys : List Revenue} (h : xs.Perm ys) :
    current xs = current ys ∧ previous xs = previous ys := by
  have hc : ∀ n, above n xs = above n ys := fun _ => h.countP_eq _
  simp only [current, previous, reaches, worldTotal, domesticTotal,
    perm_sum (h.map Revenue.domestic), perm_sum (h.map Revenue.rest), hc]
  exact ⟨rfl, rfl⟩

/-- 一个候选持有人对一家目标参与者的持有量与总量，按核定的有表决权股份或资产口径。 -/
structure Holding where
  held : Nat
  total : Nat
  deriving DecidableEq, Repr

def sufficient (x : Holding) : Bool :=
  decide (0 < x.total ∧ x.held ≤ x.total ∧ x.total ≤ 2 * x.held)

/-- 第 27 条。候选必须为同一持有人，逐家一行，不跨主体拼接。
第一项查除持有人外的所有参与者，第二项查所有参与者。 -/
inductive Owner where
  | participant
  | outside
  deriving DecidableEq, Repr

def witness (owner : Owner) (n : Nat) (xs : List Holding) : Bool :=
  decide (2 ≤ n ∧ xs.length + (if owner = .participant then 1 else 0) = n) && xs.all sufficient

theorem witness_iff (o : Owner) (n : Nat) (xs : List Holding) :
    witness o n xs = true ↔
      2 ≤ n ∧ (match o with
      | .participant => xs.length + 1 = n
      | .outside => xs.length = n) ∧
      ∀ x ∈ xs, 0 < x.total ∧ x.held ≤ x.total ∧ x.total ≤ 2 * x.held := by
  cases o <;> simp [witness, sufficient, List.all_eq_true, and_assoc]

theorem half_inclusive (k : Nat) (h : 0 < k) :
    sufficient ⟨k, 2 * k⟩ = true ∧ sufficient ⟨k - 1, 2 * k⟩ = false := by
  simp only [sufficient, decide_eq_true_eq, decide_eq_false_iff_not]
  omega

theorem defective_row (o : Owner) (n : Nat) (xs : List Holding) (x : Holding)
    (hx : x ∈ xs) (h : x.total = 0 ∨ x.total < x.held ∨ 2 * x.held < x.total) :
    witness o n xs = false := by
  apply Bool.eq_false_iff.mpr
  intro hw
  have := (witness_iff o n xs).mp hw |>.2.2 x hx
  omega

/-- excluded 表示已排除第 27 条两项。单一候选失败不构成排除。 -/
inductive ExceptionCheck where
  | excluded
  | candidate (owner : Owner) (rows : List Holding)
  | unknown
  deriving DecidableEq, Repr

inductive Route where
  | priorFiling
  | mayOmit
  | mayRequireFiling
  | noTriggerShown
  deriving DecidableEq, Repr

/-- verified 包含第 25 条集中资格、营业额及候选持有人与各行对应关系的核定。
evidence 表示已认定有证据证明具有或可能具有排除、限制竞争效果。
none 为待核，包括第 27 条与未达标调入条件并存。 -/
def screen (verified : Bool) (xs : List Revenue) (check : ExceptionCheck)
    (evidence : Bool) : Option Route :=
  if verified ∧ 2 ≤ xs.length then
    match check with
    | .unknown => none
    | .excluded =>
      if current xs then some .priorFiling
      else if evidence then some .mayRequireFiling else some .noTriggerShown
    | .candidate o rows =>
      if witness o xs.length rows ∧ (current xs ∨ ¬ evidence) then some .mayOmit
      else none
  else none

theorem invalid_roster (v e : Bool) (xs : List Revenue) (c : ExceptionCheck)
    (h : v = false ∨ xs.length < 2) : screen v xs c e = none := by
  rcases h with hv | hs
  · simp [screen, hv]
  · simp [screen, Nat.not_le.mpr hs]

theorem unknown_review (v e : Bool) (xs : List Revenue) :
    screen v xs .unknown e = none := by
  simp [screen]

theorem candidate_review_iff (v e : Bool) (xs : List Revenue) (o : Owner) (rs : List Holding) :
    screen v xs (.candidate o rs) e = none ↔
      v = false ∨ witness o xs.length rs = false ∨ (current xs = false ∧ e = true) := by
  have hn : witness o xs.length rs = true → 2 ≤ xs.length :=
    fun h => ((witness_iff o xs.length rs).mp h).1
  unfold screen
  split <;> simp_all <;> grind

theorem prior_iff (v e : Bool) (xs : List Revenue) (c : ExceptionCheck) :
    screen v xs c e = some .priorFiling ↔
      v = true ∧ 2 ≤ xs.length ∧ c = .excluded ∧ current xs = true := by
  cases c <;> simp [screen] <;> grind

theorem call_in_iff (v e : Bool) (xs : List Revenue) (c : ExceptionCheck) :
    screen v xs c e = some .mayRequireFiling ↔
      v = true ∧ 2 ≤ xs.length ∧ c = .excluded ∧ current xs = false ∧ e = true := by
  cases c <;> simp [screen] <;> grind

theorem no_trigger_iff (v e : Bool) (xs : List Revenue) (c : ExceptionCheck) :
    screen v xs c e = some .noTriggerShown ↔
      v = true ∧ 2 ≤ xs.length ∧ c = .excluded ∧ current xs = false ∧ e = false := by
  cases c <;> simp [screen] <;> grind

theorem may_omit_iff (v e : Bool) (xs : List Revenue) (o : Owner) (rs : List Holding) :
    screen v xs (.candidate o rs) e = some .mayOmit ↔
      v = true ∧ witness o xs.length rs = true ∧ (current xs = true ∨ e = false) := by
  have hn : witness o xs.length rs = true → 2 ≤ xs.length :=
    fun h => ((witness_iff o xs.length rs).mp h).1
  unfold screen
  split <;> simp_all <;> grind

/- 合计恰好 40 亿、境内多一分，全球恰好 120 亿、境外多一分。 -/
example : previous [⟨20 * yi, 0⟩, ⟨20 * yi, 0⟩] = true ∧
    current [⟨20 * yi, 0⟩, ⟨20 * yi, 0⟩] = false := by decide
example : current [⟨20 * yi, 0⟩, ⟨20 * yi + 1, 0⟩] = true := by decide
example : current [⟨10 * yi, 100 * yi⟩, ⟨10 * yi, 0⟩] = false := by decide
example : current [⟨10 * yi, 100 * yi + 1⟩, ⟨10 * yi, 0⟩] = true := by decide
example : current [⟨8 * yi, 0⟩, ⟨41 * yi, 0⟩] = false := by decide
example : current [⟨8 * yi + 1, 0⟩, ⟨41 * yi, 0⟩] = true := by decide
example : screen true [] .excluded true = none := by decide
example : screen true [⟨0, 0⟩, ⟨0, 0⟩] .excluded true = some .mayRequireFiling := by decide
example : screen true [⟨0, 0⟩, ⟨0, 0⟩] .excluded false = some .noTriggerShown := by decide
example : screen true [⟨25 * yi, 0⟩, ⟨20 * yi, 0⟩] .excluded false = some .priorFiling := by decide
example : screen true [⟨25 * yi, 0⟩, ⟨20 * yi, 0⟩]
    (.candidate .participant [⟨1, 2⟩]) false = some .mayOmit := by decide
example : screen true [⟨25 * yi, 0⟩, ⟨20 * yi, 0⟩]
    (.candidate .outside [⟨1, 2⟩]) false = none := by decide
example : screen true [⟨25 * yi, 0⟩, ⟨20 * yi, 0⟩]
    (.candidate .outside [⟨1, 2⟩, ⟨3, 4⟩]) false = some .mayOmit := by decide
example : screen true [⟨0, 0⟩, ⟨0, 0⟩]
    (.candidate .participant [⟨1, 2⟩]) true = none := by decide

end CnLaw.Semantics.ConcentrationFiling
