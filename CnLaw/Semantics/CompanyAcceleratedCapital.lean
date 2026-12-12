import Lean

/-! 《公司法》第54条：公司不能清偿到期债务时，多名已到期债权的债权人按主张先后，
就多名未届出资期限股东各自未缴的认缴额受偿。金额单位为分。 -/

namespace CnLaw.Semantics.CompanyLaw.AcceleratedCapital

/-- 每名股东记为三个数值：未届出资期限的认缴额、目前仍可向其主张的数额、已经缴纳的数额。 -/
structure Holder where
  cap : Nat
  remaining : Nat
  paid : Nat
  deriving DecidableEq, Repr

abbrev Holders := List Holder

/-- 各股东起初的可主张数额等于其未届期认缴额，尚未缴纳任何数额。 -/
def initHolders (caps : List Nat) : Holders :=
  caps.map (fun cap => ⟨cap, cap, 0⟩)

def remainingSum : Holders → Nat
  | [] => 0
  | holder :: rest => holder.remaining + remainingSum rest

def paidSum : Holders → Nat
  | [] => 0
  | holder :: rest => holder.paid + paidSum rest

/-- 一名债权人按股东名单顺序依次主张。返回其本次受偿总额，以及各股东更新后的记录。 -/
def claimRound : Nat → Holders → Nat × Holders
  | _, [] => (0, [])
  | need, holder :: rest =>
    (min need holder.remaining + (claimRound (need - min need holder.remaining) rest).1,
      ⟨holder.cap, holder.remaining - min need holder.remaining,
        holder.paid + min need holder.remaining⟩
        :: (claimRound (need - min need holder.remaining) rest).2)

/-- 各债权人按主张先后依次受偿。返回各自的受偿额，以及最后各股东的记录。 -/
def accelerate : List Nat → Holders → List Nat × Holders
  | [], holders => ([], holders)
  | claim :: rest, holders =>
    ((claimRound claim holders).1 :: (accelerate rest (claimRound claim holders).2).1,
      (accelerate rest (claimRound claim holders).2).2)

/-- 按第54条算出的结果：各债权人的受偿额、各股东缴纳的数额、各股东剩余的可主张数额。 -/
def art54Outcome (claims caps : List Nat) : List Nat × List Nat × List Nat :=
  let final := accelerate claims (initHolders caps)
  (final.1, final.2.map Holder.paid, final.2.map Holder.remaining)

/-- 第54条的入口。`unableToPay` 表示“公司不能清偿到期债务”这一事实已经认定；
未经认定时不给出任何数额。 -/
def art54Recoveries (unableToPay : Bool) (claims caps : List Nat) :
    Option (List Nat × List Nat × List Nat) :=
  match unableToPay with
  | true => some (art54Outcome claims caps)
  | false => none

theorem initHolders_books (caps : List Nat) :
    ∀ holder ∈ initHolders caps, holder.paid + holder.remaining = holder.cap := by
  intro holder hmember
  obtain ⟨cap, _, hdef⟩ := List.mem_map.mp hmember
  subst hdef
  simp

theorem initHolders_paid_zero (caps : List Nat) : paidSum (initHolders caps) = 0 := by
  induction caps with
  | nil => rfl
  | cons cap rest ih =>
    have ih' : paidSum (List.map (fun cap => (⟨cap, cap, 0⟩ : Holder)) rest) = 0 := ih
    simp [initHolders, paidSum, ih']

/-- 一名债权人的受偿额不超过其到期债权额。 -/
theorem claimRound_le_need (need : Nat) (holders : Holders) :
    (claimRound need holders).1 ≤ need := by
  induction holders generalizing need with
  | nil => simp [claimRound]
  | cons holder rest ih =>
    have h1 : min need holder.remaining ≤ need := Nat.min_le_left _ _
    have h2 := ih (need - min need holder.remaining)
    simp only [claimRound]
    omega

/-- 一名债权人的受偿额与各股东剩余可主张数额之和，等于受偿前的可主张数额总和。 -/
theorem claimRound_conservation (need : Nat) (holders : Holders) :
    (claimRound need holders).1 + remainingSum (claimRound need holders).2 = remainingSum holders := by
  induction holders generalizing need with
  | nil => simp [claimRound]
  | cons holder rest ih =>
    simp only [claimRound, remainingSum]
    have h := ih (need - min need holder.remaining)
    omega

/-- 一名债权人受偿后，各股东已缴纳数额的增加量等于该债权人的受偿额。 -/
theorem claimRound_paid_sum (need : Nat) (holders : Holders) :
    paidSum (claimRound need holders).2 = paidSum holders + (claimRound need holders).1 := by
  induction holders generalizing need with
  | nil => simp [claimRound]
  | cons holder rest ih =>
    simp only [claimRound, paidSum]
    have h := ih (need - min need holder.remaining)
    omega

/-- 债权额为零的债权人不获得任何数额，也不改变各股东的记录。 -/
theorem claimRound_zero_claim (holders : Holders) : claimRound 0 holders = (0, holders) := by
  induction holders with
  | nil => rfl
  | cons holder rest ih =>
    have hmin : min 0 holder.remaining = 0 := Nat.min_eq_left (Nat.zero_le _)
    simp [claimRound, hmin, ih]

/-- 只要剩余可主张数额足够，一名债权人可以获得其到期债权额的全额。 -/
theorem claimRound_meets_need (need : Nat) (holders : Holders)
    (henough : need ≤ remainingSum holders) :
    (claimRound need holders).1 = need := by
  induction holders generalizing need with
  | nil =>
    simp only [remainingSum] at henough
    simp only [claimRound]
    omega
  | cons holder rest ih =>
    simp only [claimRound]
    rcases Nat.le_total need holder.remaining with hle | hle
    · rw [Nat.min_eq_left hle, Nat.sub_self, claimRound_zero_claim]
      rfl
    · have hrest : need - holder.remaining ≤ remainingSum rest := by
        simp only [remainingSum] at henough
        omega
      rw [Nat.min_eq_right hle, ih (need - holder.remaining) hrest]
      omega

/-- 把数额 `a` 分给两项：先给 `b` 至多 `a`，余下再给 `c`，合计不超过 `a`。 -/
theorem min_split (a b c : Nat) : min a b + min (a - min a b) c = min a (b + c) := by
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.sub_self, Nat.zero_min,
      Nat.min_eq_left (Nat.le_trans h (Nat.le_add_right b c))]
    rfl
  · have hba := h
    rw [Nat.min_eq_right h]
    rcases Nat.le_total c (a - b) with h2 | h2
    · have h2' := h2
      rw [Nat.min_eq_right h2]
      have hle : b + c ≤ a := by omega
      rw [Nat.min_eq_right hle]
    · have h2' := h2
      rw [Nat.min_eq_left h2]
      have hle : a ≤ b + c := by omega
      rw [Nat.min_eq_left hle]
      omega

/-- 一名债权人的受偿额，等于其到期债权额与剩余可主张数额总和两者中的较小值。 -/
theorem claimRound_total (need : Nat) (holders : Holders) :
    (claimRound need holders).1 = min need (remainingSum holders) := by
  induction holders generalizing need with
  | nil => simp [claimRound, remainingSum]
  | cons holder rest ih =>
    simp only [claimRound, remainingSum]
    rw [ih (need - min need holder.remaining)]
    exact min_split need holder.remaining (remainingSum rest)

/-- 各股东的认缴额不因受偿而改变。 -/
theorem claimRound_caps (need : Nat) (holders : Holders) :
    ((claimRound need holders).2.map Holder.cap) = holders.map Holder.cap := by
  induction holders generalizing need with
  | nil => rfl
  | cons holder rest ih =>
    simp only [claimRound, List.map_cons, ih (need - min need holder.remaining)]

/-- 只要每名股东“已缴纳数额与剩余可主张数额之和等于认缴额”，本次受偿后仍然相等。 -/
theorem claimRound_keeps_books (need : Nat) (holders : Holders)
    (hbooks : ∀ holder ∈ holders, holder.paid + holder.remaining = holder.cap) :
    ∀ holder ∈ (claimRound need holders).2, holder.paid + holder.remaining = holder.cap := by
  induction holders generalizing need with
  | nil => simp [claimRound]
  | cons holder rest ih =>
    have hp := hbooks holder List.mem_cons_self
    intro holder' hmember
    simp only [claimRound] at hmember
    rcases List.mem_cons.mp hmember with rfl | hrest
    · show holder.paid + min need holder.remaining + (holder.remaining - min need holder.remaining) =
        holder.cap
      have : min need holder.remaining ≤ holder.remaining := Nat.min_le_right _ _
      omega
    · exact ih (need - min need holder.remaining)
        (fun h hr => hbooks h (List.mem_cons_of_mem _ hr)) holder' hrest

/-- 可主张数额已经为零的股东，本次不再缴纳任何数额，其可主张数额保持为零。 -/
theorem claimRound_exhausted_keeps_zero (need : Nat) (holders : Holders)
    (hzero : ∀ holder ∈ holders, holder.remaining = 0) :
    (claimRound need holders).1 = 0 ∧
      ∀ holder ∈ (claimRound need holders).2, holder.remaining = 0 := by
  induction holders generalizing need with
  | nil => simp [claimRound]
  | cons holder rest ih =>
    have hp : holder.remaining = 0 := hzero holder List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih (need - min need holder.remaining)
      (fun h hr => hzero h (List.mem_cons_of_mem _ hr))
    rw [hp, Nat.min_zero, Nat.sub_zero] at h1
    constructor
    · simp only [claimRound, hp, Nat.min_zero, Nat.sub_zero, h1]
    · intro holder' hmember
      simp only [claimRound] at hmember
      rcases List.mem_cons.mp hmember with rfl | hrest
      · show holder.remaining - min need holder.remaining = 0
        have : min need holder.remaining ≤ holder.remaining := Nat.min_le_right _ _
        omega
      · exact h2 holder' hrest

theorem sum_map_zero (amounts : List Nat) : (amounts.map (fun _ => (0 : Nat))).sum = 0 := by
  induction amounts with
  | nil => rfl
  | cons amount rest ih => simp [List.sum_cons, ih]

theorem initHolders_caps (caps : List Nat) : (initHolders caps).map Holder.cap = caps := by
  induction caps with
  | nil => rfl
  | cons cap rest ih =>
    simp only [initHolders, List.map_map, Function.comp_def] at ih ⊢
    simp [ih]

/-- 各债权人受偿总额，等于到期债权总额与剩余可主张数额总和两者中的较小值。 -/
theorem accelerate_total (claims : List Nat) (holders : Holders) :
    (accelerate claims holders).1.sum = min claims.sum (remainingSum holders) := by
  induction claims generalizing holders with
  | nil => simp [accelerate]
  | cons claim rest ih =>
    have h1 := claimRound_conservation claim holders
    simp only [accelerate, List.sum_cons]
    rw [ih (claimRound claim holders).2]
    rw [claimRound_total claim holders, Nat.min_comm claim (remainingSum holders)] at h1 ⊢
    have hrest : remainingSum (claimRound claim holders).2 =
        remainingSum holders - min (remainingSum holders) claim := by omega
    rw [hrest,
      Nat.min_comm rest.sum (remainingSum holders - min (remainingSum holders) claim),
      Nat.min_comm (claim + rest.sum) (remainingSum holders)]
    exact min_split (remainingSum holders) claim rest.sum

/-- 每名债权人的受偿额不超过其到期债权额。 -/
theorem accelerate_le_claim (claims : List Nat) (holders : Holders) :
    ((accelerate claims holders).1.zipWith (fun paid claim => decide (paid ≤ claim)) claims).all
      (fun ok => ok = true) := by
  induction claims generalizing holders with
  | nil => simp [accelerate]
  | cons claim rest ih =>
    simp only [accelerate, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, ih (claimRound claim holders).2]
    exact ⟨claimRound_le_need claim holders, trivial⟩

/-- 各股东的认缴额不因受偿而改变。 -/
theorem accelerate_caps (claims : List Nat) (holders : Holders) :
    ((accelerate claims holders).2.map Holder.cap) = holders.map Holder.cap := by
  induction claims generalizing holders with
  | nil => rfl
  | cons claim rest ih =>
    simp only [accelerate, ih (claimRound claim holders).2, claimRound_caps claim holders]

/-- 只要每名股东“已缴纳数额与剩余可主张数额之和等于认缴额”，各债权人受偿后仍然相等。 -/
theorem accelerate_keeps_books (claims : List Nat) (holders : Holders)
    (hbooks : ∀ holder ∈ holders, holder.paid + holder.remaining = holder.cap) :
    ∀ holder ∈ (accelerate claims holders).2, holder.paid + holder.remaining = holder.cap := by
  induction claims generalizing holders with
  | nil => exact hbooks
  | cons claim rest ih =>
    have hbooks' := claimRound_keeps_books claim holders hbooks
    intro holder hmember
    exact ih (claimRound claim holders).2 hbooks' holder hmember

/-- 各股东缴纳数额的增加量，等于各债权人受偿的数额。 -/
theorem accelerate_paid_sum (claims : List Nat) (holders : Holders) :
    paidSum (accelerate claims holders).2 = paidSum holders + (accelerate claims holders).1.sum := by
  induction claims generalizing holders with
  | nil => simp [accelerate]
  | cons claim rest ih =>
    have h1 := claimRound_paid_sum claim holders
    simp only [accelerate, List.sum_cons]
    have h2 := ih (claimRound claim holders).2
    omega

/-- 全部股东的可主张数额都已用尽时，此后主张的债权人不能再获得任何数额，
各股东也不再缴纳任何数额。 -/
theorem accelerate_exhausted (claims : List Nat) (holders : Holders)
    (hzero : ∀ holder ∈ holders, holder.remaining = 0) :
    (accelerate claims holders).1 = claims.map (fun _ => 0) ∧
      (∀ holder ∈ (accelerate claims holders).2, holder.remaining = 0) ∧
      paidSum (accelerate claims holders).2 = paidSum holders := by
  induction claims generalizing holders with
  | nil => exact ⟨rfl, fun _ h => hzero _ h, rfl⟩
  | cons claim rest ih =>
    obtain ⟨h1, h2⟩ := claimRound_exhausted_keeps_zero claim holders hzero
    obtain ⟨i1, i2, i3⟩ := ih (claimRound claim holders).2 h2
    refine ⟨?_, ?_, ?_⟩
    · simp only [accelerate, h1, i1]
      rfl
    · intro holder hmember
      simp only [accelerate] at hmember
      exact i2 holder hmember
    · have hp := accelerate_paid_sum (claim :: rest) holders
      rw [hp]
      simp only [accelerate, h1, i1, List.sum_cons, sum_map_zero, Nat.add_zero]

theorem paidSum_map (holders : Holders) : (holders.map Holder.paid).sum = paidSum holders := by
  induction holders with
  | nil => rfl
  | cons holder rest ih => simp [paidSum, List.sum_cons, ih]

theorem map_paid_le_cap (holders : Holders)
    (hle : ∀ holder ∈ holders, holder.paid ≤ holder.cap) :
    ((holders.map Holder.paid).zipWith (fun paid cap => decide (paid ≤ cap))
      (holders.map Holder.cap)).all (fun ok => ok = true) := by
  induction holders with
  | nil => rfl
  | cons holder rest ih =>
    have hp : holder.paid ≤ holder.cap := hle holder List.mem_cons_self
    simp only [List.map_cons, List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true,
      decide_eq_true_eq, ih (fun h hr => hle h (List.mem_cons_of_mem _ hr))]
    exact ⟨hp, trivial⟩

/-- 入口函数给出结果，当且仅当公司不能清偿到期债务这一事实已经认定，
并且结果就是按上述规则算出的数值。 -/
theorem art54Recoveries_iff (unableToPay : Bool) (claims caps : List Nat)
    (result : List Nat × List Nat × List Nat) :
    art54Recoveries unableToPay claims caps = some result ↔
      unableToPay = true ∧ art54Outcome claims caps = result := by
  cases unableToPay <;> simp [art54Recoveries]

/-- 公司不能清偿到期债务这一事实未经认定时，不给出任何数额。 -/
theorem art54Recoveries_not_unable (claims caps : List Nat) :
    art54Recoveries false claims caps = none := by
  simp [art54Recoveries]

/-- 各债权人受偿的数额合计，等于各股东缴纳的数额合计。 -/
theorem art54Recoveries_paid_equals_recovered (claims caps : List Nat)
    (recovered paid remaining : List Nat)
    (h : art54Recoveries true claims caps = some (recovered, paid, remaining)) :
    paid.sum = recovered.sum := by
  simp only [art54Recoveries, art54Outcome] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rw [paidSum_map, accelerate_paid_sum, initHolders_paid_zero]
  simp

/-- 每名股东缴纳的数额不超过其未届期认缴额。 -/
theorem art54Recoveries_paid_within_cap (claims caps : List Nat)
    (recovered paid remaining : List Nat)
    (h : art54Recoveries true claims caps = some (recovered, paid, remaining)) :
    (paid.zipWith (fun paid cap => decide (paid ≤ cap)) caps).all (fun ok => ok = true) := by
  have hbooks := accelerate_keeps_books claims (initHolders caps) (initHolders_books caps)
  have hle : ∀ holder ∈ (accelerate claims (initHolders caps)).2, holder.paid ≤ holder.cap := by
    intro holder hmember
    have hbook := hbooks holder hmember
    omega
  have hcap := accelerate_caps claims (initHolders caps)
  rw [initHolders_caps] at hcap
  simp only [art54Recoveries, art54Outcome] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  generalize hfinal : (accelerate claims (initHolders caps)).2 = final at *
  rw [← hcap]
  exact map_paid_le_cap final hle

/-- 验收算例一、算例二，金额单位为分。返回值依次为各债权人的受偿额、
各股东缴纳的数额、各股东剩余的可主张数额。 -/
theorem acceptance :
    art54Recoveries true [500_000_000, 300_000_000] [500_000_000, 150_000_000] =
        some ([500_000_000, 150_000_000], [500_000_000, 150_000_000], [0, 0]) ∧
      art54Recoveries true [600_000_000, 100_000_000] [500_000_000, 150_000_000] =
        some ([600_000_000, 50_000_000], [500_000_000, 150_000_000], [0, 0]) ∧
      art54Recoveries false [500_000_000] [500_000_000] = none := by
  decide

/-- 出资额尚未用尽的算例：股东仍有可被此后主张的数额。 -/
theorem acceptance_partial :
    art54Recoveries true [200_000_000, 100_000_000] [500_000_000, 150_000_000] =
      some ([200_000_000, 100_000_000], [300_000_000, 0], [200_000_000, 150_000_000]) := by
  decide

/-- 出资总额不足的算例。固定股东及其顺序，与 acceptance 的第一组对照，仅交换债权人顺序。 -/
theorem priority_follows_claim_order :
    art54Recoveries true [300_000_000, 500_000_000] [500_000_000, 150_000_000] =
      some ([300_000_000, 350_000_000], [500_000_000, 150_000_000], [0, 0]) := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第54条验收算例。
返回值依次为各债权人的受偿额、各股东缴纳的数额、各股东剩余的可主张数额，金额单位为分。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《公司法》第54条多名债权人对多名未届期出资股东按主张先后受偿"
  IO.println s!"    - 算例一(甲500万/乙300万; A认缴500万/B认缴150万): {repr (art54Recoveries true [500_000_000, 300_000_000] [500_000_000, 150_000_000])}"
  IO.println s!"    - 算例二(甲600万/乙100万): {repr (art54Recoveries true [600_000_000, 100_000_000] [500_000_000, 150_000_000])}"
  IO.println s!"    - 出资额未用完(甲200万/乙100万): {repr (art54Recoveries true [200_000_000, 100_000_000] [500_000_000, 150_000_000])}"
  IO.println s!"    - 先主张者优先(与算例一的债权额和出资额相同, 仅交换债权人顺序, 300万先于500万主张): {repr (art54Recoveries true [300_000_000, 500_000_000] [500_000_000, 150_000_000])}"

end CnLaw.Semantics.CompanyLaw.AcceleratedCapital
