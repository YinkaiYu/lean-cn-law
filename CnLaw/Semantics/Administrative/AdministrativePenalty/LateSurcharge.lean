import Init

/-!
# CnLaw.Semantics.AdministrativePenaltyLateSurcharge — 《行政处罚法》第72条第一款第（一）项每日3%加处罚款与封顶核验

本模块基于仓库已收录的 `corpus/administrative_penalty_law/第072条.md`，对《中华人民共和国行政处罚法》
（2021 年修订，2021-07-15 施行）第72条第一款第（一）项进行 Lean 4 正面核验（现行规则核验）：

> “（一）到期不缴纳罚款的，每日按罚款数额的百分之三加处罚款，加处罚款的数额不得超出罚款的数额；”
> （`corpus/administrative_penalty_law/第072条.md:5`，逐字引文）

同条上下文（第3行）：“当事人逾期不履行行政处罚决定的，作出行政处罚决定的行政机关可以采取下列措施：”
本模块仅核验第一款第（一）项的加处罚款数额规则，不核验其余措施。

## 计量口径

- 货币在事实层以分（fen）为单位（`Nat`）：`fineFen` 为罚款数额（分）。
- 为避免虚构舍入规则，采用缩放表示：`surcharge100 days fineFen = min (3 * days * fineFen) (100 * fineFen)`，
  即 `surcharge100` 为“以分计加处罚款的100倍”（加处罚款以有理数计为分时的100倍）；
  以分计的加处罚款在可整除时恰为 `surcharge100 / 100`。本模块不引入任何未见于条文的进位/舍入规则。
- `daysOverdue` 为已计数的逾期日数：第1日为第一个逾期日，对应3%（`3 * 1 * fineFen`）；
  起算日计数惯例（当日是否计入等）不建模，作为既定输入——第33/34日封顶边界不受该惯例影响。

## 编号发现/核验列表

1. **每日3%原始数额**（第72条第一款第（一）项）：未达封顶时，加处罚款（缩放值）为
   `3 * days * fineFen`；证明 `art72_surcharge100_eq_raw_of_within`、`art72_within_cap_iff_day33`。
2. **封顶不得超出罚款数额**（同项后半句）：加处罚款缩放值恒不超过 `100 * fineFen`（即罚款数额本身）；
   证明 `art72_surcharge100_eq_cap_of_reached`、`art72_surcharge100_le_cap`。
3. **第33/34日封顶悬崖**（同项）：`3 * days ≤ 100 ↔ days ≤ 33`，故第33日为99%（`99 * fineFen`），
   第34日起 raw 数额达102%已越封顶、实际为100%（`100 * fineFen`）；`capReached` 以 `100 ≤ 3 * days`
   定义，其充要刻画见 `art72_capReached_iff`，与第34日阈值的互证见 `art72_cap_iff_day34`，
   两侧算例见 `art72_day33_eq_99pct`、`art72_day34_eq_cap`、`art72_cliff_concrete`。
4. **总额不超过双倍罚款**（同项推论）：本金与加处罚款（缩放值）之和不超过 `200 * fineFen`；
   证明 `art72_total100_le_double_fine`。
5. **单调性与零罚款**（同项）：逾期日数增加时加处罚款不减，罚款数额增加时加处罚款亦不减；
   罚款为零时加处罚款为零；证明 `art72_surcharge100_mono_day`、`art72_surcharge100_mono_fine`、
   `art72_zero_fine`。
6. **范围外不作认定（`none` 兜底）**：`inScope = false` 时返回 `none`，不静默归零；
   证明 `art72_lateSurcharge100_none_iff`。

## 定理分层声明（反空洞锚定理 vs 接口与边界规格定理）

- **反空洞锚定理**：`art72_cliff_concrete`——第0/1/33/34/100日与1 fen、封顶判定、双倍罚款总额、
  `Option` 两分支的具体数字锚；模型定义写错（如把 `min` 写成直接取 raw，或封顶日错位）即编译失败。
- **接口与边界规格定理**：`art72_surcharge100_eq_raw_of_within`、`art72_surcharge100_eq_cap_of_reached`、
  `art72_cap_iff_day34`、`art72_within_cap_iff_day33`、`art72_capReached_iff`、`art72_surcharge100_le_cap`、
  `art72_total100_le_double_fine`、`art72_surcharge100_mono_day`、`art72_surcharge100_mono_fine`、
  `art72_day33_eq_99pct`、`art72_day34_eq_cap`、`art72_zero_fine`、`art72_lateSurcharge100_none_iff`。

## 建模边界

- 本模块仅建模第一款第（一）项。第一款第（二）、（三）、（四）项措施（查封扣押财物处置、其他强制执行方式、
  申请人民法院强制执行）不建模。
- 第72条末段“行政机关批准延期、分期缴纳罚款的，申请人民法院强制执行的期限，自暂缓或者分期缴纳罚款
  期限结束之日起计算。”（第13行）不在本模块范围；延期/分期批准事实本身亦不建模。
- 申请人民法院强制执行的期限、缴纳/打款事实的认定、到期与否和逾期日数的起算惯例，均属外部核定，
  以 `inScope` 与 `LateSurchargeFacts` 输入承载，不在本模块内认定。
- 本模块不就加处罚款是否属执行罚、以及其与《行政强制法》第45条第2款（加处罚款或者滞纳金不得超出
  金钱给付义务的数额）的关系作认定；两者封顶口径虽同，跨法衔接不在本模块核验范围。
- 与既有模块互补不重叠：`CnLaw/Semantics/Administrative/AdministrativePenalty/Limitation.lean`（《行政处罚法》
  第29、36、37条）覆盖追责时效、一事不再罚款与从旧兼从轻，本模块仅覆盖第72条第一款第（一）项，二者不重叠；
  `CnLaw/Generated/Administrative/AdministrativePenaltyLaw.lean` 为该法结构骨架（仅条文结构，无规则语义）。

本模块为现行规则的正面核验，不作立法瑕疵主张，无缺陷标记。
-/

namespace CnLaw.Semantics.AdministrativePenaltyLateSurcharge

/-- 第72条第一款第（一）项的事实输入：罚款数额（分）与已计数的逾期日数（第1日为第一个逾期日）。 -/
structure LateSurchargeFacts where
  fineFen : Nat
  daysOverdue : Nat
  deriving Repr, DecidableEq

/-- 第72条第一款第（一）项“每日按罚款数额的百分之三加处罚款，加处罚款的数额不得超出罚款的数额”：
缩放表示的加处罚款，为以分计加处罚款（有理数）的100倍，即未封顶原始数额与罚款数额封顶两者中的较小者。 -/
def surcharge100 (days fineFen : Nat) : Nat :=
  min (3 * days * fineFen) (100 * fineFen)

/-- 第72条第一款第（一）项封顶是否已达：`100 ≤ 3 * days` 当且仅当 `34 ≤ days`，即第34日起原始
每日3%累计已达102%、超过罚款数额的封顶线。定义直接取系数阈值，充要刻画见 `art72_capReached_iff`。 -/
def capReached (days : Nat) : Bool :=
  decide (100 ≤ 3 * days)

/-- 第72条第一款第（一）项下的应缴总额（缩放值）：罚款本金100倍与加处罚款缩放值之和，
恒不超过双倍罚款（`200 * fineFen`）。 -/
def totalPayable100 (days fineFen : Nat) : Nat :=
  100 * fineFen + surcharge100 days fineFen

/-- 第72条第一款第（一）项加处罚款判定：`inScope` 为已确认属于“到期不缴纳罚款、当事人逾期不履行”
范围时返回 `some (surcharge100 ...)`；范围外返回 `none`，不作认定。 -/
def lateSurcharge100 (inScope : Bool) (f : LateSurchargeFacts) : Option Nat :=
  if inScope then some (surcharge100 f.daysOverdue f.fineFen) else none

/-- 第72条第一款第（一）项“每日按罚款数额的百分之三加处罚款”：当 `3 * days ≤ 100`（未越封顶）时，
加处罚款缩放值恰为原始数额 `3 * days * fineFen`。 -/
theorem art72_surcharge100_eq_raw_of_within (days fineFen : Nat) (h : 3 * days ≤ 100) :
    surcharge100 days fineFen = 3 * days * fineFen :=
  Nat.min_eq_left (Nat.mul_le_mul_right fineFen h)

/-- 第72条第一款第（一）项“加处罚款的数额不得超出罚款的数额”：当 `100 ≤ 3 * days`（原始数额已达或越过
罚款数额）时，加处罚款缩放值恰为封顶值 `100 * fineFen`。 -/
theorem art72_surcharge100_eq_cap_of_reached (days fineFen : Nat) (h : 100 ≤ 3 * days) :
    surcharge100 days fineFen = 100 * fineFen :=
  Nat.min_eq_right (Nat.mul_le_mul_right fineFen h)

/-- 第72条第一款第（一）项封顶时点充要刻画：原始数额达到罚款数额（`100 ≤ 3 * days`）当且仅当
逾期已达第34日（`34 ≤ days`），因第33日仅为99%、第34日原始达102%。 -/
theorem art72_cap_iff_day34 (days : Nat) :
    (100 ≤ 3 * days) ↔ 34 ≤ days := by
  omega

/-- 第72条第一款第（一）项未越封顶充要刻画：原始数额未超过罚款数额（`3 * days ≤ 100`）当且仅当
逾期不超过第33日（`days ≤ 33`）。 -/
theorem art72_within_cap_iff_day33 (days : Nat) :
    (3 * days ≤ 100) ↔ days ≤ 33 := by
  omega

/-- 第72条第一款第（一）项封顶判定 `capReached` 的充要刻画：`capReached days = true` 当且仅当
每日3%的原始数额已达罚款数额（`100 ≤ 3 * days`），即第34日及以后。 -/
theorem art72_capReached_iff (days : Nat) :
    capReached days = true ↔ 100 ≤ 3 * days := by
  simp [capReached]

/-- 第72条第一款第（一）项封顶悬崖的模型级充要刻画：加处罚款缩放值恰等于罚款数额的100倍，当且仅当
逾期已达第34日（原始数额越过封顶），或罚款数额本身为零（此时两侧同为零）。 -/
theorem art72_surcharge100_eq_cap_iff (days fineFen : Nat) :
    surcharge100 days fineFen = 100 * fineFen ↔ 34 ≤ days ∨ fineFen = 0 := by
  constructor
  · intro h
    by_cases hf : fineFen = 0
    · exact Or.inr hf
    · left
      by_cases hd34 : 34 ≤ days
      · exact hd34
      · have hd : days ≤ 33 := by omega
        have hraw : surcharge100 days fineFen = 3 * days * fineFen :=
          art72_surcharge100_eq_raw_of_within days fineFen (by omega)
        rw [hraw] at h
        have hle : 3 * days * fineFen ≤ 99 * fineFen :=
          Nat.mul_le_mul_right fineFen (by omega)
        omega
  · rintro (hd | hf)
    · exact art72_surcharge100_eq_cap_of_reached days fineFen (by omega)
    · subst hf
      simp [surcharge100]

/-- 第72条第一款第（一）项封顶守恒：“加处罚款的数额不得超出罚款的数额”——加处罚款缩放值恒不超过
罚款数额的100倍，对任意逾期日数与罚款数额成立。 -/
theorem art72_surcharge100_le_cap (days fineFen : Nat) :
    surcharge100 days fineFen ≤ 100 * fineFen :=
  Nat.min_le_right _ _

/-- 第72条第一款第（一）项总额守恒：罚款本金与加处罚款（均为缩放值）之和恒不超过双倍罚款
`200 * fineFen`，对任意逾期日数与罚款数额成立。 -/
theorem art72_total100_le_double_fine (days fineFen : Nat) :
    totalPayable100 days fineFen ≤ 200 * fineFen := by
  have h := art72_surcharge100_le_cap days fineFen
  unfold totalPayable100
  omega

/-- 第72条第一款第（一）项单调性：逾期日数增加时，每日3%的原始数额随之不减，封顶后保持封顶值，
故加处罚款缩放值对逾期日数单调不减。 -/
theorem art72_surcharge100_mono_day (days₁ days₂ fineFen : Nat) (h : days₁ ≤ days₂) :
    surcharge100 days₁ fineFen ≤ surcharge100 days₂ fineFen := by
  unfold surcharge100
  exact Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left _ _)
    (Nat.mul_le_mul_right fineFen (Nat.mul_le_mul_left 3 h)), Nat.min_le_right _ _⟩

/-- 第72条第一款第（一）项对罚款数额的单调性：罚款数额增加时，每日3%的原始数额与封顶值均不减，
故加处罚款缩放值对罚款数额单调不减。 -/
theorem art72_surcharge100_mono_fine (days fineFen₁ fineFen₂ : Nat) (h : fineFen₁ ≤ fineFen₂) :
    surcharge100 days fineFen₁ ≤ surcharge100 days fineFen₂ := by
  unfold surcharge100
  exact Nat.le_min.mpr
    ⟨Nat.le_trans (Nat.min_le_left _ _) (Nat.mul_le_mul_left (3 * days) h),
     Nat.le_trans (Nat.min_le_right _ _) (Nat.mul_le_mul_left 100 h)⟩

/-- 第72条第一款第（一）项第33日锚点：逾期第33日原始数额为99%，尚在封顶之内，加处罚款缩放值
恰为 `99 * fineFen`。 -/
theorem art72_day33_eq_99pct (fineFen : Nat) :
    surcharge100 33 fineFen = 99 * fineFen := by
  have h := art72_surcharge100_eq_raw_of_within 33 fineFen (by decide)
  rw [h]

/-- 第72条第一款第（一）项第34日锚点：逾期第34日原始数额达102%、已越封顶，加处罚款缩放值
恰为封顶值 `100 * fineFen`（而非102%）。 -/
theorem art72_day34_eq_cap (fineFen : Nat) :
    surcharge100 34 fineFen = 100 * fineFen :=
  art72_surcharge100_eq_cap_of_reached 34 fineFen (by decide)

/-- 第72条第一款第（一）项零罚款边界：罚款数额为零时，每日3%与封顶值均为零，加处罚款缩放值为零。 -/
theorem art72_zero_fine (days : Nat) :
    surcharge100 days 0 = 0 := by
  simp [surcharge100]

/-- 反空洞锚定理（`decide` 数字锚）：第72条第一款第（一）项第33/34日封顶悬崖两侧及范围外分支算例。
罚款10000分（¥100）时第0/1/33/34/100日加处罚款缩放值为0/30000/990000/1000000/1000000
（÷100即以分计）；罚款1分时第33/34日为99/100；较大日数不再增加；第34日应缴总额为双倍罚款；
范围外（`false`）返回 `none`，范围内（`true`）返回 `some`。 -/
theorem art72_cliff_concrete :
    surcharge100 0 10000 = 0 ∧
    surcharge100 1 10000 = 30000 ∧
    surcharge100 33 10000 = 990000 ∧
    surcharge100 34 10000 = 1000000 ∧
    surcharge100 100 10000 = 1000000 ∧
    surcharge100 33 1 = 99 ∧
    surcharge100 34 1 = 100 ∧
    capReached 33 = false ∧
    capReached 34 = true ∧
    totalPayable100 34 10000 = 2000000 ∧
    lateSurcharge100 false ⟨10000, 34⟩ = none ∧
    lateSurcharge100 true ⟨10000, 33⟩ = some 990000 := by
  decide

/-- 第72条第一款第（一）项范围外兜底规格：加处罚款判定返回 `none` 当且仅当不在适用范围内
（`inScope = false`），不静默归零。 -/
theorem art72_lateSurcharge100_none_iff (inScope : Bool) (f : LateSurchargeFacts) :
    lateSurcharge100 inScope f = none ↔ inScope = false := by
  cases inScope <;> simp [lateSurcharge100]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：第72条第一款
第（一）项每日3%加处罚款与封顶悬崖算例演示文案。缩放值 ÷100 即以分计加处罚款。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《行政处罚法》第72条第一款第（一）项每日3%加处罚款与封顶"
  IO.println s!"    - 逾期第0/1/33/34/100日加处罚款(surcharge100, 罚款¥100=10000分): {surcharge100 0 10000} / {surcharge100 1 10000} / {surcharge100 33 10000} / {surcharge100 34 10000} / {surcharge100 100 10000}（÷100=以分计: 0分/300分/9900分/封顶10000分/封顶10000分）"
  IO.println s!"    - 封顶是否已达(capReached 33/34): {capReached 33} / {capReached 34}；第34日应缴总额(totalPayable100, 缩放值): {totalPayable100 34 10000}（缩放值2000000，÷100=20000分=¥200.00，恰为双倍罚款）"
  IO.println s!"    - Option口径(inScope=true第33日 / inScope=false第34日): {repr (lateSurcharge100 true ⟨10000, 33⟩)} / {repr (lateSurcharge100 false ⟨10000, 34⟩)}"

end CnLaw.Semantics.AdministrativePenaltyLateSurcharge
