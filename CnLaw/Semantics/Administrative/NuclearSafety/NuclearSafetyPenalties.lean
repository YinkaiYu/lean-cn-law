import Init

/-!
# CnLaw.Semantics.NuclearSafetyPenalties — 《中华人民共和国核安全法》第 77–89 条罚款数额（分）

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`）；骨架文本来源
CnLawNational/N/Administrative/S066/Part002.lean（i_152–i_164），与
`results/national_300_norms/numeric_penalty_catalog.jsonl` 中 `law_id = cn_04_066`
各行 `amt` 字段逐字交叉核对（见下「编号核验列表」）。本模块 conventions 承
CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean：`import Init`、中文逐字引文、外部事实参数、
`decide` 具体算例与 `demoOutput`。

POSITIVE verification 盘点（正向核验声明）：全章第 77–89 条逐条 sweep 完毕，
**未发现任何按营业额、违法所得或货值倍数计罚的倍数型罚款**（无 turnover/gain-multiplier
fines）；本章全部罚款均为固定金额区间（元→分，1 元 = 100 分，1 万元 = 1,000,000 分）。
唯一按严重程度分档者为第 86 条：`art86FineRangeFen` 的 `severe` 参数是外部认定的
「情节严重」事实输入，两档在 50 万元（=50000000 分）端点相接、构成连续阶梯；
另注意骨架原文第 77、80 条的罚款区间本身亦以「情节严重的」为触发语（非严重时
分别为警告等措施），第 88 条以「拒不改正的」为触发语，第 89 条为「可以处」裁量
罚款——下表 `fineRangeFen` 只刻画法定数额区间，触发/裁量条件不在本模块建模。

编号核验列表（骨架 i_152–i_164 逐字罚则首句金额短语，与目录 `amt` 字段一致）：
- 第 77 条（i_152）「情节严重的，处二十万元以上一百万元以下的罚款」→ (20000000, 100000000)
- 第 78 条（i_153）「处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 79 条（i_154）「处一百万元以上五百万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员，处五万元以上二十万元以下的罚款」→ 单位 (100000000, 500000000)，
  责任人员 (5000000, 20000000)
- 第 80 条（i_155）「情节严重的，处五十万元以上二百万元以下的罚款」→ (50000000, 200000000)
- 第 81 条（i_156）「处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 82 条（i_157）「处二十万元以上一百万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员处十万元以上二十万元以下的罚款」→ 单位 (20000000, 100000000)，
  责任人员 (10000000, 20000000)
- 第 83 条（i_158）「处五十万元以上一百万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员处二万元以上十万元以下的罚款」→ 单位 (50000000, 100000000)，
  责任人员 (2000000, 10000000)
- 第 84 条（i_159）「处十万元以上五十万元以下的罚款……对直接负责的主管人员和
  其他直接责任人员处二万元以上十万元以下的罚款」→ 单位 (10000000, 50000000)，
  责任人员 (2000000, 10000000)
- 第 85 条（i_160）「并处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 86 条（i_161）「处十万元以上五十万元以下的罚款；情节严重的，处五十万元以上
  二百万元以下的罚款」→ 非严重 (10000000, 50000000)，严重 (50000000, 200000000)
- 第 87 条（i_162）「处十万元以上五十万元以下的罚款；对直接负责的主管人员和其他
  直接责任人员，处二万元以上五万元以下的罚款」→ 单位 (10000000, 50000000)，
  责任人员 (2000000, 5000000)
- 第 88 条（i_163）「拒不改正的，处十万元以上五十万元以下的罚款」→ (10000000, 50000000)
- 第 89 条（i_164）「可以处十万元以上五十万元以下的罚款」→ (10000000, 50000000)

与任务给定目录交叉核对结论：第 77–89 条单位罚款区间（13 项，其中第 86 条含两档）与
第 79、82、83、84、87 条责任人员罚款区间（5 项）合计 18 个条目，骨架、目录 `amt`
字段、本模块常量三方一致，
**无偏差**（偏差清单：空）。

建模边界：金额一律以「分」为整数（1 万元 = 1,000,000 分，1 元 = 100 分）；
本模块只固定法定上下限，不选择具体罚款额，触发条件（情节严重、拒不改正、
可以处之裁量等）为外部认定事实，不在本模块判定。
-/

namespace CnLaw.Semantics.NuclearSafetyPenalties

/-- 第 77–89 条单位罚款法定区间（分）：`some (下限, 上限)`；第 77–89 条之外（含
第 75 条处分、第 76 条治安管理处罚）为 `none`。换算：X 万元 = X × 1000000 分。 -/
def fineRangeFen (article : Nat) : Option (Nat × Nat) :=
  match article with
  | 77 => some (20000000, 100000000)
  | 78 => some (10000000, 50000000)
  | 79 => some (100000000, 500000000)
  | 80 => some (50000000, 200000000)
  | 81 => some (10000000, 50000000)
  | 82 => some (20000000, 100000000)
  | 83 => some (50000000, 100000000)
  | 84 => some (10000000, 50000000)
  | 85 => some (10000000, 50000000)
  | 86 => some (10000000, 50000000)
  | 87 => some (10000000, 50000000)
  | 88 => some (10000000, 50000000)
  | 89 => some (10000000, 50000000)
  | _ => none

/-- 第 86 条分档区间（分）：`severe` 为外部认定的「情节严重」事实参数；
非严重档与 `fineRangeFen 86` 一致（标准档 10 万–50 万元），严重档 50 万–200 万元。 -/
def art86FineRangeFen (severe : Bool) : Nat × Nat :=
  if severe then (50000000, 200000000) else (10000000, 50000000)

/-- 直接负责的主管人员和其他直接责任人员个人罚款区间（分）：
仅第 79、82、83、84、87 条设有双轨个人罚款，其余第 77–89 条为 `none`。 -/
def responsiblePersonRangeFen (article : Nat) : Option (Nat × Nat) :=
  match article with
  | 79 => some (5000000, 20000000)
  | 82 => some (10000000, 20000000)
  | 83 => some (2000000, 10000000)
  | 84 => some (2000000, 10000000)
  | 87 => some (2000000, 5000000)
  | _ => none

/-- 标准档七条（第 78、81、84、85、87、88、89 条）单位罚款同为 10 万–50 万元
（目录 `amt` 均为「十万元以上五十万元以下」）。 -/
theorem penalty_standard_tier_concrete :
    fineRangeFen 78 = some (10000000, 50000000) ∧
    fineRangeFen 81 = some (10000000, 50000000) ∧
    fineRangeFen 84 = some (10000000, 50000000) ∧
    fineRangeFen 85 = some (10000000, 50000000) ∧
    fineRangeFen 87 = some (10000000, 50000000) ∧
    fineRangeFen 88 = some (10000000, 50000000) ∧
    fineRangeFen 89 = some (10000000, 50000000) := by
  decide

/-- 第 77 条为情节严重档 20 万–100 万元（骨架 i_152），非标准档。 -/
theorem art77_fine_range_concrete :
    fineRangeFen 77 = some (20000000, 100000000) := by
  decide

/-- 第 79 条单位罚款 100 万–500 万元为本章最高档（骨架 i_154）。 -/
theorem penalty_art79_unit_range_concrete :
    fineRangeFen 79 = some (100000000, 500000000) := by
  decide

/-- 第 80 条情节严重档 50 万–200 万元（骨架 i_155），亦为第 86 条严重档数额。 -/
theorem penalty_art80_range_concrete :
    fineRangeFen 80 = some (50000000, 200000000) := by
  decide

/-- 第 86 条非严重档即标准档（10 万–50 万元），与 `fineRangeFen 86` 一致。 -/
theorem art86_nonsevere_standard_tier :
    art86FineRangeFen false = (10000000, 50000000) ∧
    some (art86FineRangeFen false) = fineRangeFen 86 := by
  decide

/-- 第 86 条两档在共同端点 50000000 分（50 万元）相接：非严重档上限 = 严重档下限。 -/
theorem art86_tier_shared_endpoint :
    (art86FineRangeFen false).2 = (art86FineRangeFen true).1 ∧
    (art86FineRangeFen false).2 = 50000000 ∧
    some (art86FineRangeFen false) = fineRangeFen 86 := by
  decide

/-- 第 86 条严重档上下限均高于非严重档（下限 10 万→50 万元，上限 50 万→200 万元）。 -/
theorem art86_severe_raises_both_bounds :
    (art86FineRangeFen false).1 < (art86FineRangeFen true).1 ∧
    (art86FineRangeFen false).2 < (art86FineRangeFen true).2 ∧
    (art86FineRangeFen true).1 = 50000000 ∧
    (art86FineRangeFen true).2 = 200000000 := by
  decide

/-- 双轨条文（79、82、83、84、87）个人罚款上限均不超过单位罚款下限：
79: 20万 ≤ 100万；82: 20万 ≤ 20万；83: 10万 ≤ 50万；84: 10万 ≤ 10万；87: 5万 ≤ 10万。 -/
theorem dual_track_personal_le_unit_min :
    (responsiblePersonRangeFen 79).map Prod.snd = some 20000000 ∧
    (fineRangeFen 79).map Prod.fst = some 100000000 ∧
    20000000 ≤ 100000000 ∧
    (responsiblePersonRangeFen 82).map Prod.snd = some 20000000 ∧
    (fineRangeFen 82).map Prod.fst = some 20000000 ∧
    20000000 ≤ 20000000 ∧
    (responsiblePersonRangeFen 83).map Prod.snd = some 10000000 ∧
    (fineRangeFen 83).map Prod.fst = some 50000000 ∧
    10000000 ≤ 50000000 ∧
    (responsiblePersonRangeFen 84).map Prod.snd = some 10000000 ∧
    (fineRangeFen 84).map Prod.fst = some 10000000 ∧
    10000000 ≤ 10000000 ∧
    (responsiblePersonRangeFen 87).map Prod.snd = some 5000000 ∧
    (fineRangeFen 87).map Prod.fst = some 10000000 ∧
    5000000 ≤ 10000000 := by
  decide

/-- 端点相接算例：第 82 条个人上限 20 万元恰等于单位下限 20 万元；
第 84 条个人上限 10 万元恰等于单位下限 10 万元（两条双轨上界与单位下界同值）。 -/
theorem penalty_art82_art84_endpoint_touch :
    (responsiblePersonRangeFen 82).map Prod.snd = (fineRangeFen 82).map Prod.fst ∧
    (responsiblePersonRangeFen 84).map Prod.snd = (fineRangeFen 84).map Prod.fst ∧
    (responsiblePersonRangeFen 82).map Prod.snd = some 20000000 ∧
    (responsiblePersonRangeFen 84).map Prod.snd = some 10000000 := by
  decide

/-- 五条责任人员个人罚款区间逐条钉定（分）：79: 5万–20万；82: 10万–20万；
83: 2万–10万；84: 2万–10万；87: 2万–5万。 -/
theorem penalty_responsible_person_ranges_concrete :
    responsiblePersonRangeFen 79 = some (5000000, 20000000) ∧
    responsiblePersonRangeFen 82 = some (10000000, 20000000) ∧
    responsiblePersonRangeFen 83 = some (2000000, 10000000) ∧
    responsiblePersonRangeFen 84 = some (2000000, 10000000) ∧
    responsiblePersonRangeFen 87 = some (2000000, 5000000) := by
  decide

/-- 无个人双轨罚款的条文：77、78、80、81、85、86、88、89 条个人区间均为 `none`
（骨架罚则首句未设直接负责的主管人员和其他直接责任人员罚款项）。 -/
theorem penalty_no_personal_track_concrete :
    responsiblePersonRangeFen 77 = none ∧ responsiblePersonRangeFen 78 = none ∧
    responsiblePersonRangeFen 80 = none ∧ responsiblePersonRangeFen 81 = none ∧
    responsiblePersonRangeFen 85 = none ∧ responsiblePersonRangeFen 86 = none ∧
    responsiblePersonRangeFen 88 = none ∧ responsiblePersonRangeFen 89 = none := by
  decide

/-- 第 77–89 条单位罚款区间逐条良构（`some true` = 下限 ≤ 上限）：无下限大于上限者。 -/
theorem penalty_range_wellformed :
    (fineRangeFen 77).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 78).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 79).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 80).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 81).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 82).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 83).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 84).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 85).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 86).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 87).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 88).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (fineRangeFen 89).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (art86FineRangeFen false).1 ≤ (art86FineRangeFen false).2 ∧
    (art86FineRangeFen true).1 ≤ (art86FineRangeFen true).2 ∧
    (responsiblePersonRangeFen 79).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 82).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 83).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 84).map (fun p => decide (p.1 ≤ p.2)) = some true ∧
    (responsiblePersonRangeFen 87).map (fun p => decide (p.1 ≤ p.2)) = some true := by
  decide

/-- 章界：本罚款表只及第 77–89 条；第 76 条（治安管理处罚）与第 90 条均不在表内。
第 75 条骨架为「依法给予处分」、第 76 条为「依法给予治安管理处罚」，均无本表数额。 -/
theorem penalty_out_of_chapter_none :
    fineRangeFen 76 = none ∧ fineRangeFen 90 = none := by
  decide

/-- 第 75 条为处分而非本表罚款，其单位罚款区间同为 `none`（与第 76 条同属章界外）。 -/
theorem penalty_art75_out_of_table :
    fineRangeFen 75 = none := by
  decide

/-- 罚款表的作用范围（全称）：凡不在第 77–89 条区间内的条号，单位罚款区间一律为 `none`；
在区间内的条号一律为 `some`。这是本表「只及第 77–89 条」的全称刻画，而不是单点算例。 -/
theorem penalty_table_scope (a : Nat) :
    (fineRangeFen a = none ↔ a < 77 ∨ 89 < a) ∧
      (responsiblePersonRangeFen a = none ↔
        a ≠ 79 ∧ a ≠ 82 ∧ a ≠ 83 ∧ a ≠ 84 ∧ a ≠ 87) := by
  unfold fineRangeFen responsiblePersonRangeFen
  constructor
  · split <;> simp_all <;> omega
  · split <;> simp_all <;> omega

/-- 双轨包含（全称）：凡设有个人罚款轨的条号必设有单位罚款轨——个人轨不独立于单位轨。 -/
theorem responsible_track_requires_unit_track (a lo hi : Nat)
    (h : responsiblePersonRangeFen a = some (lo, hi)) :
    ∃ lo' hi', fineRangeFen a = some (lo', hi') := by
  unfold responsiblePersonRangeFen fineRangeFen at *
  split at h <;> simp_all <;> split <;> simp_all

/-- Main.lean 演示输出入口（由 Main 以单条语句调用）：第 77–89 条标准档/高档区间、
第 86 条双档端点、双轨个人区间与端点相接算例。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第77-89条罚款区间(分): 标准档78/81/84/85/87/88/89=(10000000,50000000); 77=(20000000,100000000); 79=(100000000,500000000); 80=(50000000,200000000); 82=(20000000,100000000); 83=(50000000,100000000); 86非严重/严重=(10000000,50000000)/(50000000,200000000)"
  IO.println s!"    - 第86条端点相接: 非严重上限={(art86FineRangeFen false).2} 严重下限={(art86FineRangeFen true).1}; 第82条个人上限/单位下限={(responsiblePersonRangeFen 82).map Prod.snd}/{(fineRangeFen 82).map Prod.fst}; 第84条个人上限/单位下限={(responsiblePersonRangeFen 84).map Prod.snd}/{(fineRangeFen 84).map Prod.fst}"
  IO.println s!"    - 责任人员个人区间(分): 79={responsiblePersonRangeFen 79} 82={responsiblePersonRangeFen 82} 83={responsiblePersonRangeFen 83} 84={responsiblePersonRangeFen 84} 87={responsiblePersonRangeFen 87}; 章界76/90={fineRangeFen 76}/{fineRangeFen 90}"

end CnLaw.Semantics.NuclearSafetyPenalties
