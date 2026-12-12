import Init

/-!
# CnLaw.Semantics.NuclearSafetyCore — 《中华人民共和国核安全法》核心条文语义建模

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`，94 条 / 181 款）；
本法不在 `corpus/*.md` main 90 之内——先例为 CnLaw/Findings/NationalSweepDiscoveries.lean
对非主语料法律的处理方式；文本来源为全国人大法律法规数据库与仓库骨架锚
lexifina/china-law@8cfb75cfc5（CnLawNational/N/Administrative/S066/Part001.lean、Part002.lean 与
CnLawNational/S/Administrative/S066.lean）。本模块逐字引文除下文明确标注「经官本补入」的三项
（第 75 条第（三）项、第 77 条第（五）项、第 79 条第（一）项）外，均抄自上述骨架文本，不另行
编造；该三项经全国人大法律法规数据库（flk.npc.gov.cn 条目 `2c909fdd678bf17901678bf8592a0a19`，
2026-12-12 检索）逐字复核。

全法盘点声明：94 条中 L1 骨架与 L2 Norm 已全量，深度精证仅本模块 3 组核心候选；其余数值/
罚则条款见 `results/national_300_norms/numeric_penalty_catalog.jsonl`（`law_id = cn_04_066`
共 23 行）与 `results/national_300_norms/norm_tension_candidates.jsonl`（6 组），待后续按章
推进，原则 / 裁量条款标注不深核。

编号核验列表（按组）：
- A 组（第 27、28 条）：第 27 条第 3 款运行许可证有效期与第 28 条届满前五年延期申请——
  s_27 第 3 款（i_53）、s_28（i_55）逐字核对。
- B 组（第 93、79、85 条）：第 93 条第 4 款核设施营运单位定义（i_173）、第 79 条罚则主语
  （i_154 条首）、第 85 条未经许可持有核材料（i_160）逐字核对。骨架中第 79 条列举项文
  未展开（s_79 仅记子项号），其第（一）项「未经许可，从事核设施建造、运行或者退役等活动
  的」已经全国人大法律法规数据库官本逐字核对补入（见 OperatorFacts 处），与模型参数
  `unlicensedConstructionOrOperation` 对应。
- C 组（第 66、75、77 条）：第 66 条征求意见并反馈（i_133、i_134）、第 75 条处分首句
  （i_150）、第 77 条责令改正首句（i_152）逐字核对；第 75 条第（三）项「核设施所在地
  省、自治区、直辖市人民政府未就影响公众利益的重大核安全事项征求利益相关方意见的」与
  第 77 条第（五）项「核设施营运单位未就涉及公众利益的重大核安全事项征求利益相关方意见
  的」同样经官本逐字核对补入——两项均只及“未征求”，未及“未反馈”。

建模边界：月份以整数计，签发月为 0，设计寿期 `L` 个月即运行许可证有效期（月）；
续期申请截止为届满前 60 个月（条文「五年」按 12 月/年折算，属建模约定）。定性待法学复核：
A = legislativeDefect 候选（条件式）、B = legislativeDefect 候选、C = interpretiveGap 候选；
不新增 SEMANTIC_FAULTS；`inScope` 与各事实参数均由外部认定。

前提核查（A 组）：本组悬崖仅在存在设计寿期短于 60 个月的持证核设施时成立。我国核动力厂设计
寿期实务为 30–60 年（「华龙一号」设计寿命 60 年），研究堆及放射性废物处理、贮存设施亦以十年
计；`L < 60` 月属高度边缘、可能不可实现的情景，反例设施类型为假设而非已获规范确认的类型。
故 A 组应读作「条件式开放问题」：若配套规范设有设计寿期下限使 `L ≥ 60` 恒成立，则悬崖不可
实现，本组不构成立法瑕疵。该前提未经外部规范核实，不作确认缺陷主张。

前提核查（B 组）：本组结论限于**本法罚则内部**。经官本逐条核对，本法对「未经许可」另有主体
中立的罚则：第 83 条第（一）项「未经许可，为核设施提供核安全设备设计、制造、安装或者无损
检验服务的」、第 86 条第（一）项「未经许可，从事放射性废物处理、贮存、处置活动的」，二者
条首都以「有下列情形之一的」直接开列、不附加「核设施营运单位」主语；唯独第 79 条第（一）项
「未经许可，从事核设施建造、运行或者退役等活动的」被限定在第 79 条条首的「核设施营运单位」
之内，而第 93 条第 4 款的定义以「申请或者持有」许可证为前提。该对照组说明立法者对同类「未经
许可」行为通常不加主体限定，第 79 条加主语后与定义不衔接才是异常。本法之外的兜底（《放射性
污染防治法》等行政处罚、《民法典》高度危险责任、第 91 条刑责）不在本模块判定范围；同条款集
在本仓库语义扫雷中另有被判假阳性的记录（`4f6a519031f4`，理由即「法外兜底」），本模块不否认
该争点，只就本法罚则内部建模。

修补口径（`patchedRenewalDeadlineMonth` 取下界 12 个月）为本模块的修法候选，不是现行法条文。

Claim：GitHub issue #1249（https://github.com/lean-cn-law/lean-cn-law/issues/1249）。
-/

namespace CnLaw.Semantics.NuclearSafetyCore

/-! ## A 组 — 第 27、28 条：运行许可证有效期与续期申请截止（届满前五年） -/

/-- 第 27 条第 3 款逐字文本（骨架 i_53）：
「核设施运行许可证的有效期为设计寿期。在有效期内，国务院核安全监督管理部门可以根据法律、
行政法规和新的核安全标准的要求，对许可证规定的事项作出合理调整。」 -/
def renewalDeadlineMonth (designLifeMonths : Nat) : Int := (designLifeMonths : Int) - 60

/-- 第 28 条逐字文本（骨架 i_55）：
「核设施运行许可证有效期届满需要继续运行的，核设施营运单位应当于有效期届满前五年，
向国务院核安全监督管理部门提出延期申请，并对其是否符合核安全标准进行论证、验证，
经审查批准后，方可继续运行。」
建模约定：月份为整数，签发月为 0，设计寿期即有效期（月），续期申请截止 = 届满 − 60 个月。 -/
def renewalWindowFeasible (designLifeMonths : Nat) : Bool := decide (0 ≤ renewalDeadlineMonth designLifeMonths)

/-- 修法候选补丁（非现行法）：截止月下界 12 个月，即有效期开始后至少留 12 个月窗口。 -/
def patchedRenewalDeadlineMonth (designLifeMonths : Nat) : Int := max 12 (renewalDeadlineMonth designLifeMonths)

/-- `inScope` 表示已确认该许可证适用第 28 条续期规则，由外部认定。 -/
structure LicenceFacts where
  designLifeMonths : Nat
  inScope : Bool
  deriving Repr, DecidableEq

/-- 适用范围内才给出续期申请截止月；范围外为 `none`。 -/
def renewalDeadline (f : LicenceFacts) : Option Int :=
  if f.inScope then some (renewalDeadlineMonth f.designLifeMonths) else none

/-- 设计寿期不足 60 个月时，届满前五年的申请截止落在签发之前（时间窗为空）。 -/
theorem art28_deadline_before_issuance_of_short_life (designLifeMonths : Nat)
    (h : designLifeMonths < 60) :
    renewalDeadlineMonth designLifeMonths < 0 := by
  unfold renewalDeadlineMonth
  omega

/-- 续期窗口可行（截止月不早于签发月 0）当且仅当设计寿期至少 60 个月。 -/
theorem art28_feasible_iff_at_least_60 (x : Nat) :
    (0 ≤ renewalDeadlineMonth x) ↔ 60 ≤ x := by
  unfold renewalDeadlineMonth
  omega

/-- 悬崖算例：36 个月寿期截止为 −24（签发前两年，不可行），60 个月恰为 0，61 个月为 1，
600 个月（50 年）为 540；补丁口径下 36 个月回拉到 12，600 个月不变；
范围外（`inScope = false`）无截止月。 -/
theorem art28_cliff_concrete :
    renewalDeadlineMonth 36 = -24 ∧ renewalDeadlineMonth 60 = 0 ∧ renewalDeadlineMonth 61 = 1 ∧
    renewalDeadlineMonth 600 = 540 ∧ renewalWindowFeasible 36 = false ∧ renewalWindowFeasible 60 = true ∧
    patchedRenewalDeadlineMonth 36 = 12 ∧ patchedRenewalDeadlineMonth 600 = 540 ∧
    renewalDeadline ⟨36, true⟩ = some (-24) ∧ renewalDeadline ⟨36, false⟩ = none := by
  decide

/-- 补丁截止月恒不早于签发月 0。 -/
theorem art28_patched_not_before_issuance (x : Nat) :
    0 ≤ patchedRenewalDeadlineMonth x := by
  unfold patchedRenewalDeadlineMonth
  omega

/-- 寿期至少 72 个月时，补丁截止月与现行口径截止月一致（不改变长寿期情形）。 -/
theorem art28_patched_agrees_long_life (x : Nat) (h : 72 ≤ x) :
    patchedRenewalDeadlineMonth x = renewalDeadlineMonth x := by
  unfold patchedRenewalDeadlineMonth renewalDeadlineMonth
  omega

/-- 寿期至少 12 个月时，补丁截止月不超过有效期终点（仍在有效期内）。 -/
theorem art28_patched_within_validity (x : Nat) (h : 12 ≤ x) :
    patchedRenewalDeadlineMonth x ≤ (x : Int) := by
  unfold patchedRenewalDeadlineMonth renewalDeadlineMonth
  omega

/-- 无续期截止月当且仅当该许可证不在第 28 条适用范围内。 -/
theorem art28_renewalDeadline_none_iff (f : LicenceFacts) :
    renewalDeadline f = none ↔ f.inScope = false := by
  unfold renewalDeadline
  cases hf : f.inScope <;> simp

/-- 有续期截止月当且仅当该许可证在第 28 条适用范围内；此时截止月即设计寿期减 60。
与 `art28_renewalDeadline_none_iff` 合成 `Option` 两支的完整全称刻画。 -/
theorem art28_renewalDeadline_some_iff (f : LicenceFacts) :
    renewalDeadline f = some (renewalDeadlineMonth f.designLifeMonths) ↔ f.inScope = true := by
  unfold renewalDeadline
  cases hf : f.inScope <;> simp

/-! ## B 组 — 第 93、79、85 条：核设施营运单位定义、罚则主语与直接罚则对照 -/

/-- 第 93 条第 4 款逐字文本（骨架 i_173）：
「核设施营运单位，是指在中华人民共和国境内，申请或者持有核设施安全许可证，
可以经营和运行核设施的单位。」
第 79 条条首逐字文本（骨架 i_154，仅条首，列举情形项文在骨架中未展开）：
「违反本法规定，核设施营运单位有下列情形之一的，由国务院核安全监督管理部门责令改正，
处一百万元以上五百万元以下的罚款；拒不改正的，责令停止建设或者停产整顿；有违法所得的，
没收违法所得；造成环境污染的，责令限期采取治理措施消除污染，逾期不采取措施的，
指定有能力的单位代为履行，所需费用由污染者承担；对直接负责的主管人员和其他直接责任人员，
处五万元以上二十万元以下的罚款：」
条首主语确为「核设施营运单位」，与第 93 条定义衔接。骨架 Part002 只收该条首、四项列举
项文未展开；其第（一）项行为构成「未经许可，从事核设施建造、运行或者退役等活动的」，
第 93 条定义文本已另行对照全国人大法律法规数据库官本逐字核对（本法 flk.npc.gov.cn 条目
`2c909fdd678bf17901678bf8592a0a19`，2026-12-12 检索）。`unlicensedConstructionOrOperation`
对应该第（一）项行为的外部认定参数。 -/
structure OperatorFacts where
  inTerritory : Bool
  appliedOrHoldsLicence : Bool
  capableOfOperation : Bool
  unlicensedConstructionOrOperation : Bool
  deriving Repr, DecidableEq

/-- 第 93 条定义的合取刻画：境内、申请或持有许可证、可以经营和运行核设施。 -/
def isNuclearOperator (f : OperatorFacts) : Bool :=
  f.inTerritory && f.appliedOrHoldsLicence && f.capableOfOperation

/-- 第 79 条罚则主语 = 核设施营运单位，且行为属于列举情形之一（此处以
`unlicensedConstructionOrOperation` 为外部认定的列举情形成员参数）。 -/
def art79Punishable (f : OperatorFacts) : Bool :=
  isNuclearOperator f && f.unlicensedConstructionOrOperation

/-- 第 85 条逐字文本（骨架 i_160）：
「违反本法规定，未经许可持有核材料的，由国务院核工业主管部门没收非法持有的核材料，
并处十万元以上五十万元以下的罚款；有违法所得的，没收违法所得。」
该条主语不是第 93 条定义的核设施营运单位，而是直接以未经许可持有核材料为构成。
`art85DirectPenalty` 仅为记号投影（返回入参本身），用于在算例中与第 79 条的主语限定作对照，
不承载条文结构；数额见 `NuclearSafetyPenalties.fineRangeFen 85`。 -/
def art85DirectPenalty (unlicensedHoldingNuclearMaterial : Bool) : Bool :=
  unlicensedHoldingNuclearMaterial

/-- 从未申请或持有许可证者按第 93 条定义永远不是核设施营运单位——也因此落在
第 79 条以「核设施营运单位」为罚则主语的条首之外。 -/
theorem art93_never_applied_not_operator (f : OperatorFacts)
    (h : f.appliedOrHoldsLicence = false) :
    isNuclearOperator f = false := by
  simp [isNuclearOperator, h]

/-- 第 79 条可罚当且仅当行为人是核设施营运单位且其行为属于列举情形。 -/
theorem art79_punishable_iff (f : OperatorFacts) :
    art79Punishable f = true ↔ isNuclearOperator f = true ∧ f.unlicensedConstructionOrOperation = true := by
  simp [art79Punishable]

/-- 差距见证：境内、可运行、从事无证建设或运行，但从未申请或持有许可证者——
不是核设施营运单位，第 79 条不可罚；而持照营运者同行为可罚；
第 85 条则直接以未经许可持有核材料为构成（对照组）。 -/
theorem art79_operator_gap_concrete :
    isNuclearOperator ⟨true, false, true, true⟩ = false ∧
    art79Punishable ⟨true, false, true, true⟩ = false ∧
    isNuclearOperator ⟨true, true, true, true⟩ = true ∧
    art79Punishable ⟨true, true, true, true⟩ = true ∧
    art85DirectPenalty true = true := by
  decide

/-- 从未申请或持有许可证者在**任何**其余事实组合下都不落入第 79 条条首：全称形式钉定
「第 79 条可罚 ⇒ 已申请或持有许可证」。第 85 条的直接罚则（`art85DirectPenalty`）不经本定义
判定，二者的对照见 `art79_operator_gap_concrete` 的算例。 -/
theorem art79_never_applied_not_punishable (f : OperatorFacts)
    (h : f.appliedOrHoldsLicence = false) :
    art79Punishable f = false := by
  simp [art79Punishable, isNuclearOperator, h]

/-! ## C 组 — 第 66、75、77 条：征求意见并反馈义务与罚则覆盖

第 66 条第 1 款逐字文本（骨架 i_133）：
「核设施营运单位应当就涉及公众利益的重大核安全事项通过问卷调查、听证会、论证会、座谈会，
或者采取其他形式征求利益相关方的意见，并以适当形式反馈。」
第 66 条第 2 款（i_134）将同一义务课以核设施所在地省级人民政府；本组仅建模第 1 款的
核设施营运单位一侧，两个参数均为外部认定事实。
第 75 条条首（i_150）：「违反本法规定，有下列情形之一的，对直接负责的主管人员和其他直接
责任人员依法给予处分：」；第 77 条条首（i_152）：「违反本法规定，有下列情形之一的，由国务院
核安全监督管理部门或者其他有关部门责令改正，给予警告；情节严重的，处二十万元以上一百万元
以下的罚款；拒不改正的，责令停止建设或者停产整顿：」
两条罚则在骨架中只收条首、列举情形项文未展开；经官本（全国人大法律法规数据库）逐字
核对：第 75 条第（三）项「核设施所在地省、自治区、直辖市人民政府未就影响公众利益的
重大核安全事项征求利益相关方意见的」、第 77 条第（五）项「核设施营运单位未就涉及公众
利益的重大核安全事项征求利益相关方意见的」——两项均只及“未征求意见”，未及以适当形式
反馈。故 `art75Art77PenaltyCovers consulted = !consulted` 按该两项文义建模，反馈缺位
是否由其他规范补足待法学复核（interpretiveGap 候选）。
已核验范围限定：官本第 75 条共六项（均系国家机关及其工作人员情形）、第 77 条共五项
（未设置核设施纵深防御体系、未建立或未实施质量保证体系、未按要求控制辐射照射剂量、
未建立核安全经验反馈体系、未就涉及公众利益的重大核安全事项征求利益相关方意见），
无一项及「未以适当形式反馈」；本口径仅就已逐条核验的这两项列举项建模，不外推至
第 75、77 条的其他列举情形。 -/

/-- 第 66 条第 1 款合规 = 已征求利益相关方意见且已以适当形式反馈。 -/
def art66Compliant (consulted feedbackGiven : Bool) : Bool := consulted && feedbackGiven

/-- 候选解释口径：第 75、77 条罚则覆盖未征求意见的情形；已征求但未反馈者不在该口径内。 -/
def art75Art77PenaltyCovers (consulted : Bool) : Bool := !consulted

/-- 第 66 条合规当且仅当征求与反馈两项均已完成。 -/
theorem art66_compliant_iff (c f : Bool) :
    art66Compliant c f = true ↔ c = true ∧ f = true := by
  cases c <;> cases f <;> simp [art66Compliant]

/-- 反馈缺口见证：已征求意见但未反馈——不合规，且在候选解释口径下第 75、77 条罚则不覆盖。 -/
theorem art66_feedback_gap (c f : Bool) (hc : c = true) (hf : f = false) :
    art66Compliant c f = false ∧ art75Art77PenaltyCovers c = false := by
  subst hc; subst hf
  decide

/-- 凡落入第 75、77 条罚则口径（未征求意见）者，必然不合规（罚则蕴含不合规，
但不合规不蕴含罚则覆盖，前条反馈缺口即为反例）。 -/
theorem art66_penalty_implies_noncompliant (c f : Bool)
    (h : art75Art77PenaltyCovers c = true) :
    art66Compliant c f = false := by
  cases c <;> cases f <;> simp_all [art66Compliant, art75Art77PenaltyCovers]

/-- Main.lean 演示输出入口（由 Main 以单条语句调用）：A 组 36/60/600 个月悬崖、
B 组营运单位差距见证、C 组反馈缺口算例。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第27/28条运行许可证续期悬崖与第93/79/85、66/75/77条核心候选"
  IO.println s!"    - A组 寿期36/60/61/600个月的截止月(签发月=0): {renewalDeadlineMonth 36} / {renewalDeadlineMonth 60} / {renewalDeadlineMonth 61} / {renewalDeadlineMonth 600}; 窗口可行(36/60): {renewalWindowFeasible 36} / {renewalWindowFeasible 60}; 补丁截止(36/600): {patchedRenewalDeadlineMonth 36} / {patchedRenewalDeadlineMonth 600}"
  IO.println s!"    - B组 未申请未持证的建设者(境内/可运行/无证行为): 是营运单位={isNuclearOperator ⟨true, false, true, true⟩} / 第79条可罚={art79Punishable ⟨true, false, true, true⟩}; 持照营运者同行为: 是营运单位={isNuclearOperator ⟨true, true, true, true⟩} / 第79条可罚={art79Punishable ⟨true, true, true, true⟩}; 第85条未经许可持材直接罚则={art85DirectPenalty true}"
  IO.println s!"    - C组 已征求未反馈: 合规={art66Compliant true false} / 第75-77条口径覆盖={art75Art77PenaltyCovers true}; 未征求: 合规={art66Compliant false false} / 覆盖={art75Art77PenaltyCovers false}"

end CnLaw.Semantics.NuclearSafetyCore
