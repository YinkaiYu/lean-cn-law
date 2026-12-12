import Init.Omega

/-!
# 法释〔2026〕7号第5、8、11、12、13条：知识产权惩罚性赔偿的金额、倍数与上限

本模块仅核验下列条文中可由整数精确表达的确定性规则：

- 第11条：惩罚性赔偿的倍数在法定范围内确定，可以不是整数；
- 第12条：惩罚性赔偿总额最高为计算基数的五倍，合理开支在该总额之外；
- 第8条：计算基数为实际损失、违法所得或者侵权获利，且不包括合理开支；
- 第5条：侵犯商业秘密以外的不正当竞争行为原则上不支持惩罚性赔偿，法律另有规定的除外；
- 第13条：已执行完毕的罚款或者罚金在确定倍数时应予考虑。

金额统一以「分」为整数。倍数以「十分之一倍」的 `Nat` 精确表示（`10` 表示 1.0 倍，
`15` 表示 1.5 倍，`50` 表示 5.0 倍）。惩罚性赔偿的中间量以「十分之一分」表示，
避免除法与浮点。合理开支以「分」输入，并在外层乘 `10` 换算为同一单位后相加。

**外部法源与精度说明**：本解释第11条本身只规定倍数「在法定范围内确定，可以不是整数」，
并未设定具体的 1.0—5.0 倍区间。该区间来自《著作权法》第54条、《商标法》第63条、
《专利法》第71条、2025年修订《反不正当竞争法》第22条第3款（原第17条）等单行法「一倍以上五倍以下」的规定；
这些单行法尚未收入本仓语料，故本模块把它们作为外部法定区间参数固化。单行法区间变化时，
应调整 `Multiplier.Valid`。十分之一倍是整数化证明的表示选择，法律允许任意非整数倍
（如 1.25 倍）；本模型不能表示非十分之一粒度的倍数。

**总额与增量**：`punitiveTenthFen` 表示第12条「赔偿数额总额」（含第8条计算基数），
不是超出基数的纯惩罚增量。纯惩罚增量为 `punitiveIncrementTenthFen`，其上限为四倍基数。
第5条只排除「侵犯商业秘密以外的不正当竞争行为」，并不正面确认商业秘密一律支持；
商业秘密是否支持及倍数，仍由2025年修订《反不正当竞争法》第22条第3款（原第17条）等单行法认定。

本模块**不**判断：故意与情节严重的认定；三种计算基数的证据、成立及其相互关系；
法定赔偿不得作为基数、许可使用费参照等规则；罚款或者罚金的折抵幅度与公式；
合理开支的范围与合理性；「法律另有规定」的具体情形。本模块只验证规则及其实现边界，
不主张存在立法缺陷，也不提出修法方案。
-/

namespace CnLaw.Semantics.IPPunitiveDamages

/-- 倍数，以十分之一倍为单位：`10` 表示 1.0 倍，`15` 表示 1.5 倍，`50` 表示 5.0 倍。 -/
abbrev Multiplier := Nat

namespace Multiplier

/-- 本模型采用的法定倍数区间：1.0 倍至 5.0 倍（含端点）。该区间来自各知识产权
单行法「一倍以上五倍以下」，不是本解释第11条明文；第11条只要求「在法定范围内确定」。 -/
abbrev Valid (tenths : Nat) : Prop := 10 ≤ tenths ∧ tenths ≤ 50

end Multiplier

/-- 本模型法定区间谓词的直接展开。 -/
theorem multiplier_valid_iff (tenths : Multiplier) :
    Multiplier.Valid tenths ↔ 10 ≤ tenths ∧ tenths ≤ 50 := Iff.rfl

/-- 本模型区间边界：1.0、1.5、5.0 倍合法；0.9、5.1 倍不合法。 -/
theorem multiplier_boundaries :
    Multiplier.Valid 10 ∧ Multiplier.Valid 15 ∧ Multiplier.Valid 50 ∧
    ¬ Multiplier.Valid 9 ∧ ¬ Multiplier.Valid 51 := by
  decide

/-- 第12条「赔偿数额总额」，以十分之一分为单位；`base` 以分计。总额含第8条计算基数，
    不是超出基数的纯惩罚增量。 -/
def punitiveTenthFen (base tenths : Multiplier) : Nat := base * tenths

/-- 第12条总额扣除基数后的纯惩罚增量，以十分之一分为单位。 -/
def punitiveIncrementTenthFen (base tenths : Multiplier) : Nat :=
  (tenths - 10) * base

/-- 第12条上界：倍数不超过 5.0 倍（`tenths ≤ 50`）时，赔偿数额总额不超过基数的五倍。 -/
theorem punitive_le_five_times (base tenths : Multiplier) (h : tenths ≤ 50) :
    punitiveTenthFen base tenths ≤ 50 * base := by
  unfold punitiveTenthFen
  calc base * tenths ≤ base * 50 := Nat.mul_le_mul_left base h
    _ = 50 * base := Nat.mul_comm base 50

/-- 第11、12条：本模型合法倍数下的赔偿数额总额不超过基数的五倍。 -/
theorem valid_punitive_le_five_times (base tenths : Multiplier)
    (h : Multiplier.Valid tenths) :
    punitiveTenthFen base tenths ≤ 50 * base :=
  punitive_le_five_times base tenths h.2

/-- 本模型合法倍数下，纯惩罚增量不超过基数的四倍（五倍总额减去一倍基数）。 -/
theorem punitive_increment_le_four_times (base tenths : Multiplier)
    (h : Multiplier.Valid tenths) :
    punitiveIncrementTenthFen base tenths ≤ 40 * base := by
  unfold punitiveIncrementTenthFen
  have h50 : tenths ≤ 50 := h.2
  have hsub : tenths - 10 ≤ 40 := by
    simpa using Nat.sub_le_sub_right h50 10
  exact Nat.mul_le_mul_right base hsub

/-- 第12条总额拆分：合法倍数下，总额 = 基数 + 纯惩罚增量（均以十分之一分计）。 -/
theorem award_eq_base_add_increment (base tenths : Multiplier)
    (h : 10 ≤ tenths) :
    punitiveTenthFen base tenths =
      10 * base + punitiveIncrementTenthFen base tenths := by
  unfold punitiveTenthFen punitiveIncrementTenthFen
  have ht : tenths = 10 + (tenths - 10) := by
    rw [Nat.add_comm, Nat.sub_add_cancel h]
  have hx : 10 + (tenths - 10) - 10 = tenths - 10 :=
    Nat.add_sub_cancel_left 10 (tenths - 10)
  rw [ht, Nat.mul_add, Nat.mul_comm base 10]
  rw [hx, Nat.mul_comm base (tenths - 10)]

/-- 第12条：倍数恰为 5.0 倍时，惩罚性赔偿恰为基数的五倍。 -/
theorem five_times_attainable (base : Nat) :
    punitiveTenthFen base 50 = 50 * base := by
  unfold punitiveTenthFen
  rw [Nat.mul_comm base 50]

/-- 第12条：5.0 倍再加一档（5.1 倍）即严格超出五倍上限（基数非零时）。 -/
theorem five_times_plus_one_not_attainable (base : Nat) (hbase : 0 < base) :
    50 * base < punitiveTenthFen base 51 := by
  unfold punitiveTenthFen
  rw [Nat.mul_comm base 51]
  exact Nat.mul_lt_mul_of_pos_right (by decide) hbase

/-- 第12条的一般形式：倍数超过 5.0 倍时严格超出五倍上限（基数非零时）。 -/
theorem over_cap_exceeds (base tenths : Multiplier) (h : 50 < tenths) (hbase : 0 < base) :
    50 * base < punitiveTenthFen base tenths := by
  unfold punitiveTenthFen
  rw [Nat.mul_comm base tenths]
  exact Nat.mul_lt_mul_of_pos_right h hbase

/-- 第12条：惩罚性赔偿总额外加合理开支，统一以十分之一分表示。 -/
def totalWithExpenses (base tenths expensesFen : Nat) : Nat :=
  punitiveTenthFen base tenths + 10 * expensesFen

/-- 合理开支只在外层相加：扣除开支后的部分恰为惩罚性赔偿本身。 -/
theorem punitive_part_of_total (base tenths expensesFen : Nat) :
    totalWithExpenses base tenths expensesFen - 10 * expensesFen =
      punitiveTenthFen base tenths := by
  unfold totalWithExpenses
  exact Nat.add_sub_cancel _ _

/-- 第12条：合理开支不占用五倍上限，总额中的惩罚性赔偿部分仍独立受限。 -/
theorem expenses_outside_cap (base tenths expensesFen : Nat)
    (h : Multiplier.Valid tenths) :
    totalWithExpenses base tenths expensesFen ≤ 50 * base + 10 * expensesFen := by
  unfold totalWithExpenses
  exact Nat.add_le_add_right (valid_punitive_le_five_times base tenths h) _

/-- 第12条：开支为正时总额可以超过基数的五倍，正说明开支在五倍上限之外。 -/
theorem expenses_may_push_total_over_cap (base expensesFen : Nat)
    (h : 0 < expensesFen) :
    50 * base < totalWithExpenses base 50 expensesFen := by
  unfold totalWithExpenses
  rw [five_times_attainable]
  omega

/-- 合理开支在总额中可加：合并两笔开支等同于分别相加。 -/
theorem total_expenses_additive (base tenths e1 e2 : Nat) :
    totalWithExpenses base tenths (e1 + e2) =
      totalWithExpenses base tenths e1 + 10 * e2 := by
  unfold totalWithExpenses
  rw [Nat.mul_add]
  omega

/-- 第8条第1款：惩罚性赔偿的三种法定计算基数来源。 -/
inductive BaseSource where
  | actualLoss
  | illegalGains
  | benefits
  deriving DecidableEq, Repr

/-- 由外部事实与法律判断提供的三种候选基数金额（分）；本模块不规定三者之间的大小关系。 -/
def baseAmount : BaseSource → Nat → Nat → Nat → Nat
  | .actualLoss, loss, _, _ => loss
  | .illegalGains, _, gains, _ => gains
  | .benefits, _, _, profit => profit

/-- 三种来源各自取对应输入，不互相替代。 -/
theorem baseAmount_cases (loss gains profit : Nat) :
    baseAmount .actualLoss loss gains profit = loss ∧
    baseAmount .illegalGains loss gains profit = gains ∧
    baseAmount .benefits loss gains profit = profit :=
  ⟨rfl, rfl, rfl⟩

/-- 第8条：总额扣除合理开支后与开支金额无关，故惩罚性部分只依赖基数。
    这是结构性结论：`punitiveTenthFen` 的签名本身不含开支参数。 -/
theorem punitive_part_independent_of_expenses (source : BaseSource)
    (loss gains profit e1 e2 tenths : Nat) :
    totalWithExpenses (baseAmount source loss gains profit) tenths e1 - 10 * e1 =
      totalWithExpenses (baseAmount source loss gains profit) tenths e2 - 10 * e2 := by
  rw [punitive_part_of_total, punitive_part_of_total]

/-- 第8条：在任一法定基数来源下，本模型合法倍数的赔偿数额总额都不超过该基数的五倍。 -/
theorem cap_applies_to_every_source (source : BaseSource)
    (loss gains profit tenths : Nat) (h : Multiplier.Valid tenths) :
    punitiveTenthFen (baseAmount source loss gains profit) tenths
      ≤ 50 * baseAmount source loss gains profit :=
  valid_punitive_le_five_times _ tenths h

/-- 第5条：不正当竞争行为的类型，仅区分侵犯商业秘密与其他情形。 -/
inductive UnfairCompetitionKind where
  | tradeSecret
  | other
  deriving DecidableEq, Repr

/-- 第5条只做「不排除」判断：侵犯商业秘密以外的其他不正当竞争行为原则上被排除，
    但法律另有规定的除外；商业秘密不在第5条排除范围。商业秘密是否支持惩罚性赔偿、
    倍数如何，仍由2025年修订《反不正当竞争法》第22条第3款（原第17条）等单行法认定。`lawProvidesOtherwise`
    由外部规范判断提供。 -/
def notExcludedByArt5 (kind : UnfairCompetitionKind) (lawProvidesOtherwise : Bool) : Bool :=
  match kind with
  | .tradeSecret => true
  | .other => lawProvidesOtherwise

/-- 第5条边界：侵犯商业秘密不在本条排除范围内（不表示必然支持）。 -/
theorem trade_secret_not_excluded (lawProvidesOtherwise : Bool) :
    notExcludedByArt5 .tradeSecret lawProvidesOtherwise = true := rfl

/-- 第5条边界：法律没有另行规定时，其他不正当竞争行为被本条排除。 -/
theorem other_excluded_without_other_law :
    notExcludedByArt5 .other false = false := rfl

/-- 第5条完整条件：不被本条排除，当且仅当属于侵犯商业秘密或法律另有规定。 -/
theorem not_excluded_iff (kind : UnfairCompetitionKind)
    (lawProvidesOtherwise : Bool) :
    notExcludedByArt5 kind lawProvidesOtherwise = true ↔
      kind = .tradeSecret ∨ lawProvidesOtherwise = true := by
  cases kind <;> simp [notExcludedByArt5]

/-- 第13条：同一侵权行为的罚款或者罚金执行状态。以罚款/罚金系针对同一侵权行为为前提；
    不同侵权行为的罚款不应触发本 gate。 -/
inductive FineStatus where
  | none
  | unpaid
  | paid
  deriving DecidableEq, Repr

/-- 第13条：只有在同一侵权行为的罚款或者罚金已执行完毕时，确定倍数才必须体现
    已考虑该因素。本函数不规定折抵数额、比例或者折抵后的具体倍数。 -/
def fineConsiderationGate (status : FineStatus) (creditConsidered : Bool) : Bool :=
  match status with
  | .none => true
  | .unpaid => true
  | .paid => creditConsidered

/-- 第13条：罚款或者罚金已执行完毕时，未体现考虑则不能通过。 -/
theorem paid_fine_requires_consideration (creditConsidered : Bool) :
    fineConsiderationGate .paid creditConsidered = true ↔ creditConsidered = true := by
  simp [fineConsiderationGate]

/-- 第13条：不存在已执行完毕的罚款或者罚金时，不施加额外考虑要求。 -/
theorem no_paid_fine_no_extra_requirement (status : FineStatus)
    (creditConsidered : Bool) (h : status ≠ .paid) :
    fineConsiderationGate status creditConsidered = true := by
  cases status with
  | none => rfl
  | unpaid => rfl
  | paid => exact absurd rfl h

/-- 第13条边界：已执行完毕时未考虑为不通过，考虑为通过；未执行完毕时不作要求。 -/
theorem fine_gate_boundaries :
    fineConsiderationGate .paid false = false ∧
    fineConsiderationGate .paid true = true ∧
    fineConsiderationGate .unpaid false = true := by
  decide

/-- 基数为零时，惩罚性赔偿为零。 -/
theorem punitive_zero_base (tenths : Multiplier) :
    punitiveTenthFen 0 tenths = 0 := by
  simp [punitiveTenthFen]

/-- 固定倍数时，惩罚性赔偿随基数单调不减。 -/
theorem punitive_monotone_base (a b : Nat) (tenths : Multiplier) (h : a ≤ b) :
    punitiveTenthFen a tenths ≤ punitiveTenthFen b tenths := by
  unfold punitiveTenthFen
  exact Nat.mul_le_mul_right tenths h

/-- 固定基数时，惩罚性赔偿随倍数单调不减。 -/
theorem punitive_monotone_multiplier (base : Nat) (s t : Multiplier) (h : s ≤ t) :
    punitiveTenthFen base s ≤ punitiveTenthFen base t := by
  unfold punitiveTenthFen
  exact Nat.mul_le_mul_left base h

/-- 防御性设计：仅当倍数落入第11条法定范围时才计算惩罚性赔偿，否则返回 `none`。 -/
def punitiveIfValid (base tenths : Multiplier) : Option Nat :=
  if Multiplier.Valid tenths then some (punitiveTenthFen base tenths) else none

/-- 合法倍数返回具体金额。 -/
theorem punitiveIfValid_some (base tenths : Multiplier)
    (h : Multiplier.Valid tenths) :
    punitiveIfValid base tenths = some (punitiveTenthFen base tenths) := by
  simp [punitiveIfValid, h]

/-- 非法倍数被明确拒绝，返回 `none`。 -/
theorem punitiveIfValid_none (base tenths : Multiplier)
    (h : ¬ Multiplier.Valid tenths) :
    punitiveIfValid base tenths = none := by
  simp [punitiveIfValid, h]

/-- 返回 `none` 当且仅当倍数超出第11条法定范围。 -/
theorem punitiveIfValid_none_iff (base tenths : Multiplier) :
    punitiveIfValid base tenths = none ↔ ¬ Multiplier.Valid tenths := by
  unfold punitiveIfValid
  by_cases h : Multiplier.Valid tenths <;> simp [h]

/-- 合法倍数下返回的金额必定满足第12条五倍上限。 -/
theorem punitiveIfValid_respects_cap (base tenths : Multiplier)
    (h : Multiplier.Valid tenths) :
    ∃ amount, punitiveIfValid base tenths = some amount ∧ amount ≤ 50 * base :=
  ⟨_, punitiveIfValid_some base tenths h, valid_punitive_le_five_times base tenths h⟩

/-- 算例（值为十分之一分）：基数 10000 分时，1.0、1.5、5.0 倍分别为 100000、150000、500000。 -/
theorem multiplier_examples :
    punitiveTenthFen 10_000 10 = 100_000 ∧
    punitiveTenthFen 10_000 15 = 150_000 ∧
    punitiveTenthFen 10_000 50 = 500_000 := by
  decide

/-- 算例（值为十分之一分）：基数 10000 分、5.0 倍、开支 1000 分，总额为 510000。 -/
theorem total_example :
    totalWithExpenses 10_000 50 1_000 = 510_000 := by
  decide

end CnLaw.Semantics.IPPunitiveDamages
