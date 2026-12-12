/-!
# 农民专业合作社的两段盈余分配

《中华人民共和国农民专业合作社法》（2017 年修订，2018-07-01 施行）
第 41–44 条，全国法 CivilCommercial.S021，i_65–i_72。
以当年已弥补亏损、提取公积金后的可分配盈余为输入，只核未转为出资的全额分配方案。
每个账户对应一名成员，身份、名册完整性和记账均已经核实。金额以分计，
交易量（额）统一为同一计量单位的整数。金额比例保留到分的精确分数，不自行舍入。
-/

namespace CnLaw.Semantics.CooperativeSurplus

structure Account where
  trade : Nat
  contribution : Nat
  reserveShare : Nat

structure Books where
  members : List Account
  nonmemberTrade : Nat
  /-- 国家财政直接补助及他人捐赠形成、应平均量化到成员的财产合计。 -/
  sharedFund : Nat

/-- 第 41、43 条。分开记账，非成员交易不参与按成员交易量（额）返还。 -/
def tradeWeights (b : Books) : List Nat :=
  b.members.map (·.trade)

/-- 第 44 条第 2 款。将每个剩余分配权重同乘成员数，避免平均量化时先取整。 -/
def balanceWeights (b : Books) : List Nat :=
  b.members.map fun a => (a.contribution + a.reserveShare) * b.members.length + b.sharedFund

/-- 共用正分母。分子按成员账户原顺序排列。 -/
structure Pool where
  numerators : List Nat
  denominator : Nat
  positive : 0 < denominator

/-- 只有正金额才需要正的权重和。零金额按各户 0/1 表示。 -/
def distribute (amount : Nat) (weights : List Nat) : Option Pool :=
  if amount = 0 then some ⟨weights.map fun _ => 0, 1, by decide⟩
  else if h : 0 < weights.sum then some ⟨weights.map (amount * ·), weights.sum, h⟩
  else none

/-- 交易返还总额按整分申报时的最低值。 -/
def minimumReturn (surplus : Nat) : Nat := (3 * surplus + 4) / 5

/-- 只判定本方案能否按两套比例计算。未提供账户、金额越界或正额无权重均返回 none。 -/
def allocate (b : Books) (surplus rebate : Nat) : Option (Pool × Pool) :=
  if b.members.isEmpty || rebate > surplus || rebate < minimumReturn surplus then none
  else do
    let first ← distribute rebate (tradeWeights b)
    let second ← distribute (surplus - rebate) (balanceWeights b)
    return (first, second)

theorem minimumReturn_le_iff (s r : Nat) :
    minimumReturn s ≤ r ↔ 3 * s ≤ 5 * r := by
  unfold minimumReturn
  omega

theorem minimumReturn_bounds (s : Nat) :
    minimumReturn s ≤ s ∧ (0 < minimumReturn s ↔ 0 < s) := by
  unfold minimumReturn
  omega

theorem trade_sum_zero_iff (b : Books) :
    (tradeWeights b).sum = 0 ↔ ∀ a ∈ b.members, a.trade = 0 := by
  unfold tradeWeights
  induction b.members with
  | nil => simp
  | cons a as ih => simp [ih]

/-- 平均量化部分对合计权重的贡献恰为成员数乘以待量化总额。 -/
theorem balance_sum (b : Books) :
    (balanceWeights b).sum =
      ((b.members.map fun a => a.contribution + a.reserveShare).sum + b.sharedFund) *
        b.members.length := by
  have aux (xs : List Account) (n : Nat) :
      (xs.map fun a => (a.contribution + a.reserveShare) * n + b.sharedFund).sum =
        (xs.map fun a => a.contribution + a.reserveShare).sum * n + b.sharedFund * xs.length := by
    induction xs with
    | nil => simp
    | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      simp only [Nat.add_mul, Nat.mul_succ]
      omega
  rw [balanceWeights, aux, Nat.add_mul]

theorem distribute_none_iff (p : Nat) (w : List Nat) :
    distribute p w = none ↔ 0 < p ∧ w.sum = 0 := by
  unfold distribute
  split <;> simp_all <;> omega

/-- 每户恰有一项，按共同分母还原的合计恰为本段金额。 -/
theorem pool_exact (p : Nat) (w : List Nat) (q : Pool) (h : distribute p w = some q) :
    q.numerators.length = w.length ∧ q.numerators.sum = p * q.denominator := by
  have scale : (w.map (p * ·)).sum = p * w.sum := by
    clear h
    induction w with
    | nil => simp
    | cons a as ih => simp [ih, Nat.mul_add]
  unfold distribute at h
  split at h
  · rename_i hp
    cases h
    simp [hp] at scale ⊢
    exact scale
  · split at h
    · cases h
      simp [scale]
    · contradiction

theorem allocate_none_iff (b : Books) (s r : Nat) :
    allocate b s r = none ↔
      b.members = [] ∨ s < r ∨ 5 * r < 3 * s ∨
      (0 < r ∧ (tradeWeights b).sum = 0) ∨
      (r < s ∧ (balanceWeights b).sum = 0) := by
  have ht := distribute_none_iff r (tradeWeights b)
  have hb := distribute_none_iff (s - r) (balanceWeights b)
  have hm := minimumReturn_le_iff s r
  cases t : distribute r (tradeWeights b) <;>
    cases u : distribute (s - r) (balanceWeights b) <;>
    by_cases he : b.members = [] <;> simp [allocate, t, u, he] at * <;> omega

theorem nonmember_irrelevant (b : Books) (s r outside : Nat) :
    allocate { b with nonmemberTrade := outside } s r = allocate b s r := rfl

/-- 固定账册。正盈余下，存在一个可算的整分返还方案，当且仅当成员交易合计为正。
    充分方向取全部返还，此时不需要剩余分配权重。 -/
theorem positive_feasible_iff (b : Books) (s : Nat) (hs : 0 < s) :
    (∃ r, allocate b s r ≠ none) ↔ 0 < (tradeWeights b).sum := by
  constructor
  · rintro ⟨r, h⟩
    rw [Ne, allocate_none_iff] at h
    omega
  · intro ht
    refine ⟨s, ?_⟩
    have hn : b.members ≠ [] := by
      intro he
      simp [tradeWeights, he] at ht
    simp only [Ne, allocate_none_iff, hn, false_or]
    omega

theorem zero_surplus (b : Books) (r : Nat) :
    allocate b 0 r ≠ none ↔ b.members ≠ [] ∧ r = 0 := by
  by_cases he : b.members = [] <;> simp [Ne, allocate_none_iff, he] <;> omega

/-- 正盈余且返还未覆盖全部盈余时，两套分母缺一不可。 -/
theorem partial_return_iff (b : Books) (s r : Nat) (hr : r < s) :
    allocate b s r ≠ none ↔
      b.members ≠ [] ∧ 3 * s ≤ 5 * r ∧
      0 < (tradeWeights b).sum ∧ 0 < (balanceWeights b).sum := by
  by_cases he : b.members = [] <;> simp [Ne, allocate_none_iff, he] <;> omega

theorem allocation_exact (b : Books) (s r : Nat) (x y : Pool)
    (h : allocate b s r = some (x, y)) :
    x.numerators.length = b.members.length ∧ y.numerators.length = b.members.length ∧
    x.numerators.sum = r * x.denominator ∧
    y.numerators.sum = (s - r) * y.denominator ∧ r + (s - r) = s := by
  unfold allocate at h
  split at h
  · contradiction
  · rename_i hv
    simp at hv
    cases t : distribute r (tradeWeights b) <;>
      cases u : distribute (s - r) (balanceWeights b) <;> simp [t, u] at h
    rcases h with ⟨rfl, rfl⟩
    have hx := pool_exact _ _ _ t
    have hy := pool_exact _ _ _ u
    simp only [tradeWeights, balanceWeights, List.length_map] at hx hy
    exact ⟨hx.1, hy.1, hx.2, hy.2, by omega⟩

/- 民商法初筛第 58 项。五名成员交易为零，但存在非成员交易。 -/
private def inactive : Books := ⟨List.replicate 5 ⟨0, 1, 0⟩, 20000000, 0⟩

example : minimumReturn 10000000 = 6000000 := by decide
example : (allocate inactive 10000000 6000000).isNone = true := by decide
example : (allocate inactive 0 0).isSome = true := by decide
example : (allocate ⟨[], 0, 0⟩ 0 0).isNone = true := by decide

/- 五名成员，待平均量化财产为 1 分，不能先整除成每户 0 分。 -/
private def active : Books :=
  ⟨[⟨1, 1, 0⟩, ⟨2, 0, 1⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩, ⟨0, 0, 0⟩], 40, 1⟩

example : minimumReturn 11 = 7 := by decide
example : (allocate active 11 6).isNone = true := by decide
example : (allocate active 11 12).isNone = true := by decide
example : (allocate active 11 7).map (fun (x, y) =>
    (x.numerators, x.denominator, y.numerators, y.denominator)) =
    some ([7, 14, 0, 0, 0], 3, [24, 24, 4, 4, 4], 15) := by decide

private def tradeOnly : Books := ⟨List.replicate 5 ⟨1, 0, 0⟩, 0, 0⟩

example : (allocate tradeOnly 10 6).isNone = true := by decide
example : (allocate tradeOnly 10 10).isSome = true := by decide

end CnLaw.Semantics.CooperativeSurplus
