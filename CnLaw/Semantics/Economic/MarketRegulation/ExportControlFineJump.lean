/-!
# 《中华人民共和国出口管制法》第 33 条：最低罚款的算术断崖（未取得出口经营资格）

## 法条原文（逐字）

《中华人民共和国出口管制法》（2020-10-17 公布，2020-12-01 施行）第 33 条：

> “出口经营者未取得相关管制物项的出口经营资格从事有关管制物项出口的，给予警告，责令停止违法行为，没收违法所得，违法经营额五十万元以上的，并处违法经营额五倍以上十倍以下罚款；没有违法经营额或者违法经营额不足五十万元的，并处五十万元以上五百万元以下罚款。”

## 来源依据

本模块的来源依据为 `CnLawNational/S/Economic/S059.lean` Layer-1 骨架
（lexifina/china-law@8cfb75cfc5 锚点）、全国人大法律法规数据库
https://flk.npc.gov.cn/detail?title=中华人民共和国出口管制法&id=ff80808175265dd401753fb348ce1266
及商务部出口管制网站。本法**不在** `corpus/*.md`（共 90 部）语料中——特此声明，
先例为 `CnLaw/Findings/NationalSweepDiscoveries.lean` 的外部官方来源建模方式。

## 分界划分（端点归属）

“五十万元以上”含本数（cf. 《民法典》第 1259 条“以上包括本数”约定口径），
与“不足五十万元”互补构成穷尽划分：端点 `50,000,000` 分（¥500,000）归入上档
（5 倍口径），不归入定额档。

## 编号核验列表

1. **最低罚款断崖**：违法经营额由 ¥499,999.99 增至 ¥500,000（仅增 1 分）时，
   最低罚款由 ¥500,000 跳升至 ¥2,500,000（5 × ¥500,000），单步跳升 ¥2,000,000。
2. **最高罚款无跳变对照**：最高罚款在同一端点连续衔接——定额档上限 ¥5,000,000
   恰等于 10 × ¥500,000，不存在跳变；断崖仅发生在最低罚款一侧。
3. **单调性 ≠ 连续性**：最低罚款函数全局单调不减，但端点处不连续（断崖）；
   本模块以单调性定理与端点跳变定理同时刻画“不倒挂、但断崖”。
4. **修法补丁**：将定额档分界线改至 ¥100,000（`10,000,000` 分，恰为 ¥500,000 ÷ 5），
   则最低罚款在分界点连续衔接（5 × ¥100,000 = ¥500,000），且任意单步增量
   不超过 5 分，消除断崖。
5. **`none` 分支**：行为不在第 33 条适用范围（`inScope = false`）时，罚款区间为
   `none`；适用范围内恒为 `some`。

## 建模边界

- 本模块**仅**建模第 33 条。Arts 34–37 同模式罚则不在本模块范围，为后续跟进项。
- “未取得相关管制物项的出口经营资格”之认定与“违法经营额”之核定属外部事实，
  由调用方作为输入 `inScope`（是否适用，`Bool`）与 `turnoverFen`（违法经营额，
  单位：分，`Nat`）提供；本模块不建模该等认定过程。
- “给予警告、责令停止违法行为、没收违法所得”不建模；本模块仅建模罚款区间。
- 分类定位：`legislativeDefect` 候选（算术断崖），`CONFIRMED_HIGH`，审计标识
  e0120b2694c9，双模型共识，法学复核 pending。本模块**不**声称为已确认缺陷，
  亦不添加 `SEMANTIC_FAULTS` 条目（先例：`CnLaw/Findings/NationalSweepDiscoveries.lean`）。
- Issue #1081：本模块 scope = 出口管制法第 33 条 only。
- 金额单位均为分（`Nat`，精确整数，零浮点）。
-/

namespace CnLaw.Semantics.ExportControlFineJump

/-- 第 33 条法定最低罚款（单位：分）：
- 违法经营额不足 50 万元（`< 50,000,000` 分）：50 万元（`50,000,000` 分）；
- 违法经营额 50 万元以上（`≥ 50,000,000` 分，含本数）：违法经营额的 5 倍。 -/
def minFineFen (turnoverFen : Nat) : Nat :=
  if turnoverFen < 50_000_000 then 50_000_000 else 5 * turnoverFen

/-- 第 33 条法定最高罚款（单位：分）：
- 违法经营额不足 50 万元（`< 50,000,000` 分）：500 万元（`500,000,000` 分）；
- 违法经营额 50 万元以上（`≥ 50,000,000` 分，含本数）：违法经营额的 10 倍。 -/
def maxFineFen (turnoverFen : Nat) : Nat :=
  if turnoverFen < 50_000_000 then 500_000_000 else 10 * turnoverFen

/-- 修法补丁后最低罚款（单位：分）：将定额档分界线由 50 万元改至 10 万元
（`10,000,000` 分），使分界点处 5 × 10 万元 = 50 万元与定额档连续衔接。 -/
def patchedMinFineFen (turnoverFen : Nat) : Nat :=
  if turnoverFen < 10_000_000 then 50_000_000 else 5 * turnoverFen

/-- 第 33 条罚款区间（单位：分）：适用范围内返回 `(最低罚款, 最高罚款)`，
范围外返回 `none`。 -/
def fineRangeFen (inScope : Bool) (turnoverFen : Nat) : Option (Nat × Nat) :=
  if inScope then some (minFineFen turnoverFen, maxFineFen turnoverFen) else none

/-- 核验 1a：违法经营额不足 50 万元时，最低罚款为定额 50 万元。 -/
theorem art33_minFine_of_below (turnoverFen : Nat) (h : turnoverFen < 50_000_000) :
    minFineFen turnoverFen = 50_000_000 := by
  unfold minFineFen
  simp [h]

/-- 核验 1b：违法经营额 50 万元以上（含本数）时，最低罚款为违法经营额的 5 倍。 -/
theorem art33_minFine_of_atOrAbove (turnoverFen : Nat) (h : 50_000_000 ≤ turnoverFen) :
    minFineFen turnoverFen = 5 * turnoverFen := by
  unfold minFineFen
  have hnot : ¬ turnoverFen < 50_000_000 := by omega
  simp [hnot]

/-- 核验 2a：违法经营额不足 50 万元时，最高罚款为定额 500 万元。 -/
theorem art33_maxFine_of_below (turnoverFen : Nat) (h : turnoverFen < 50_000_000) :
    maxFineFen turnoverFen = 500_000_000 := by
  unfold maxFineFen
  simp [h]

/-- 核验 2b：违法经营额 50 万元以上（含本数）时，最高罚款为违法经营额的 10 倍。 -/
theorem art33_maxFine_of_atOrAbove (turnoverFen : Nat) (h : 50_000_000 ≤ turnoverFen) :
    maxFineFen turnoverFen = 10 * turnoverFen := by
  unfold maxFineFen
  have hnot : ¬ turnoverFen < 50_000_000 := by omega
  simp [hnot]

/-- 核验 1/2/4/5 具体见证：端点两侧（0、¥499,999.99、¥500,000、¥500,000.01）
最低/最高罚款的具体值、补丁在 ¥99,999.99 / ¥100,000 / ¥500,000 处的衔接，
以及 `fineRangeFen` 的 `none` / `some` 分支。 -/
theorem art33_cliff_concrete :
    minFineFen 0 = 50_000_000 ∧ maxFineFen 0 = 500_000_000 ∧
    minFineFen 49999999 = 50_000_000 ∧ maxFineFen 49999999 = 500_000_000 ∧
    minFineFen 50000000 = 250_000_000 ∧ maxFineFen 50000000 = 500_000_000 ∧
    minFineFen 50000001 = 250_000_005 ∧
    patchedMinFineFen 9999999 = 50_000_000 ∧ patchedMinFineFen 10000000 = 50_000_000 ∧
    patchedMinFineFen 50000000 = 250_000_000 ∧
    fineRangeFen false 50000000 = none ∧
    fineRangeFen true 49999999 = some (50_000_000, 500_000_000) := by
  decide

/-- 核验 1：端点处最低罚款单步跳升 ¥2,000,000（`200,000,000` 分）——
违法经营额仅增 1 分（¥499,999.99 → ¥500,000），最低罚款由 ¥500,000 升至 ¥2,500,000。 -/
theorem art33_minFine_jump_at_threshold :
    minFineFen 50000000 = minFineFen 49999999 + 200_000_000 := by
  unfold minFineFen
  simp

/-- 核验 3（前半）：任意不足 50 万元的违法经营额，其最低罚款均严格低于端点值
`minFineFen 50000000`（定额档下界恒小于上档端点值，无倒挂）。 -/
theorem art33_minFine_below_lt_at_threshold (turnoverFen : Nat)
    (h : turnoverFen < 50_000_000) :
    minFineFen turnoverFen < minFineFen 50000000 := by
  unfold minFineFen
  simp [h]

/-- 核验 2：最高罚款单步增量至多 10 分——最高罚款函数在端点处无跳变，
且上档内每增 1 分经营额至多增 10 分罚款。 -/
theorem art33_maxFine_step_bound (turnoverFen : Nat) :
    maxFineFen (turnoverFen + 1) ≤ maxFineFen turnoverFen + 10 := by
  unfold maxFineFen
  by_cases h1 : turnoverFen < 50_000_000 <;>
    by_cases h2 : turnoverFen + 1 < 50_000_000 <;>
    simp only [h1, h2, ↓reduceIte] <;> omega

/-- 核验 3（后半）：最低罚款全局单调不减——断崖仅为不连续，不构成数值倒挂。 -/
theorem art33_minFine_mono (a b : Nat) (h : a ≤ b) :
    minFineFen a ≤ minFineFen b := by
  unfold minFineFen
  by_cases ha : a < 50_000_000 <;> by_cases hb : b < 50_000_000 <;>
    simp only [ha, hb, ↓reduceIte] <;> omega

/-- 核验 4：补丁后最低罚款单步增量至多 5 分——分界点 ¥100,000 处连续衔接
（5 × 10 万元 = 50 万元定额），上档内每增 1 分经营额至多增 5 分罚款。 -/
theorem art33_patchedMinFine_step_bound (turnoverFen : Nat) :
    patchedMinFineFen (turnoverFen + 1) ≤ patchedMinFineFen turnoverFen + 5 := by
  unfold patchedMinFineFen
  by_cases h1 : turnoverFen < 10_000_000 <;>
    by_cases h2 : turnoverFen + 1 < 10_000_000 <;>
    simp only [h1, h2, ↓reduceIte] <;> omega

/-- 核验 4（补丁一致性）：违法经营额在原分界 50 万元以上时，补丁最低罚款与原
最低罚款一致（两档均为 5 倍口径）——补丁仅改变 [10 万元, 50 万元) 区间的定额档，
不改变 50 万元以上档。 -/
theorem art33_patched_agrees_atOrAbove_threshold (turnoverFen : Nat)
    (h : 50_000_000 ≤ turnoverFen) :
    patchedMinFineFen turnoverFen = minFineFen turnoverFen := by
  unfold patchedMinFineFen minFineFen
  have h1 : ¬ turnoverFen < 10_000_000 := by omega
  have h2 : ¬ turnoverFen < 50_000_000 := by omega
  simp [h1, h2]

/-- 核验 5：`fineRangeFen` 返回 `none` 当且仅当行为不在第 33 条适用范围内。 -/
theorem art33_fineRange_none_iff (inScope : Bool) (turnoverFen : Nat) :
    fineRangeFen inScope turnoverFen = none ↔ inScope = false := by
  cases inScope <;> simp [fineRangeFen]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：
第 33 条最低罚款断崖算例演示文案——违法经营额 ¥499,999.99 与 ¥500,000 时的
最低/最高罚款及补丁值对照。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《出口管制法》第33条罚款断崖（未取得出口经营资格；金额单位：元）"
  IO.println s!"    - 违法经营额 ¥499,999.99（49999999 分）: 最低罚款 ¥{CnLaw.Semantics.ExportControlFineJump.minFineFen 49999999 / 100}（{CnLaw.Semantics.ExportControlFineJump.minFineFen 49999999} 分）, 最高罚款 ¥{CnLaw.Semantics.ExportControlFineJump.maxFineFen 49999999 / 100}（{CnLaw.Semantics.ExportControlFineJump.maxFineFen 49999999} 分）, 补丁最低罚款 ¥{CnLaw.Semantics.ExportControlFineJump.patchedMinFineFen 49999999 / 100}（{CnLaw.Semantics.ExportControlFineJump.patchedMinFineFen 49999999} 分）"
  IO.println s!"    - 违法经营额 ¥500,000（50000000 分，仅多 1 分）: 最低罚款 ¥{CnLaw.Semantics.ExportControlFineJump.minFineFen 50000000 / 100}（{CnLaw.Semantics.ExportControlFineJump.minFineFen 50000000} 分，跳升 ¥2,000,000）, 最高罚款 ¥{CnLaw.Semantics.ExportControlFineJump.maxFineFen 50000000 / 100}（{CnLaw.Semantics.ExportControlFineJump.maxFineFen 50000000} 分，无跳变）, 补丁最低罚款 ¥{CnLaw.Semantics.ExportControlFineJump.patchedMinFineFen 50000000 / 100}（{CnLaw.Semantics.ExportControlFineJump.patchedMinFineFen 50000000} 分）"
  IO.println s!"    - 罚款区间(适用内/范围外): {repr (CnLaw.Semantics.ExportControlFineJump.fineRangeFen true 49999999)} / {repr (CnLaw.Semantics.ExportControlFineJump.fineRangeFen false 50000000)}"

end CnLaw.Semantics.ExportControlFineJump
