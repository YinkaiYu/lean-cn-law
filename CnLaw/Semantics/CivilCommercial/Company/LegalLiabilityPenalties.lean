import CnLaw.Kernel.Basic
import CnLaw.Kernel.Fault
import CnLaw.Kernel.Interpretation

/-!
# CnLaw.Semantics.CompanyLegalLiability — 《中华人民共和国公司法》第十四章法律责任行政罚款体系、清算虚假记载基数落空、主从/跨条罚则倒挂与第 263 条民事优先清偿核验

基于国家法律法规数据库现行逐字文本（2023 年 12 月 29 日修订，2024 年 7 月 1 日起施行，`corpus/company_law.md` 第 1331–1370 行），
并联动核对以下现行有效配套法律、行政法规、部门规章、指导性案例及历史修法沿革：
- **2018 年修正《中华人民共和国公司法》**（2018-10-26 至 2024-06-30 施行）第 198、199、200、201、202、204、210、211、212、214 条；
- **2024 年修改《中华人民共和国会计法》**（2024-07-01 施行）第 40、41 条（对应《公司法》第 254 条财政部门处罚转致边界）；
- **2021 年修订《中华人民共和国行政处罚法》**（2021-07-15 施行）第 35 条第 2 款、《行政执法机关移送涉嫌犯罪案件的规定》（2020 修订）第 11 条及最高人民法院指导性案例 211 号（同一违法行为涉罪时已缴罚款折抵罚金、未处行政罚款不再给予罚款，以及行政罚款高于刑事罚金且尚未缴清时的两读法对比）；
- **国务院令第 746 号《中华人民共和国市场主体登记管理条例》**（2022-03-01 施行）第 44、45、46 条（其中第 45 条第 1 款限定“虚报注册资本”适用于实行注册资本实缴登记制的市场主体）；
- **国家市场监督管理总局令第 95 号《公司登记管理实施办法》**（2025-02-10 施行）第 26 条（虚假材料/隐瞒重要事实进行公司登记时，中介机构明知或应知代办协助、善意不知情与以自己/冒用他人名义三路分流）。

## 核心核验范围与四组结构性结论

1. **全章罚款模态与前置程序区分（第 250、251、252、253、255、256、259、260 条第 2 款、第 261 条）**：
   - 法定违法基数输入统一以整“分”（`Nat`）计量，罚款区间在百分之一分（`centiFen = 0.01 分 = 10⁻⁴ 元`）尺度上精确对齐，确保任意正整“分”基数的 `5%`、`10%`、`15%` 区间恒为非空精确整数闭区间（零截断失真、零空真隐含）；
   - 严格区分法定必罚模态（`“处以”`）与裁量处/并处模态（`“可以处以 / 可以并处”`），证成第 251、255、259、260(2)、261 条各定额幅度良定及第 251 条在 `5 万元` 处的连续衔接基准（同时注记第 251 条第 2 句标点结构下主管人员罚则位于“情节严重的”分句之后）。
2. **第 256 条清算违法三行为中“单纯虚假记载”公司罚款基数归零（`legislativeDefect`，回应 #443 高优第 18 项）、容斥去重补丁与第 254 条跨法解释边界**：
   - 第 256 条将“隐匿财产”“对资产负债表或者财产清单作虚假记载”“未清偿债务前分配公司财产”并列为清算违法行为，对直接责任人员统一处 `1 万–10 万元` 罚款，却仅以“隐匿财产或者未清偿债务前分配公司财产金额”的 `5%–10%` 作为公司罚款基数；
   - 无论采去重净额、简单相加或择大口径，单纯虚假记载（`concealed = 0` 且 `prematureDist = 0`）下公司罚款基数恒归零，唯一满足比例约束的公司罚款为 `0`；
   - 通过 `CnLaw.Interpretation` 同步建入第 256 条严格文义读法与第 254 条第（二）项转致《会计法》第 41 条体系衔接读法，证成对“单纯清算财产清单（第 234 条第（一）项）虚假记载”，现行规则集下存在跨解释稳健的公司罚款基数缺口；
   - 修法补丁通过显式两级容斥去重（先去重资产负债表与财产清单对同一财产差额的重复记载，再去重已计入隐匿/提前分配净额的同一财产），保证任意违法输入基数严格为正，且对同一 `100 万元` 隐匿并漏记财产绝不二倍/三倍重复计罚。
3. **第 250 条虚假登记双分支倒挂与 2023 修法新增“公司上限低于主管人员下限”倒挂（`legislativeDefect`），含实缴登记制前提与总局令第 95 号第 26 条分流**：
   - 统一校验“取得公司登记”及虚报注册资本分支“适用注册资本实缴登记制”法定前提；在 `0 < 3 * uFen < 100,000,000`（不足 `33.33... 万元`）时，虚报注册资本公司最高罚款低于同条虚假材料分支下限 `5 万元`；在 `0 < uFen < 20,000,000`（不足 `20 万元`）时，公司最高罚款低于 2023 修法新增直接责任人员下限 `3 万元`。
4. **第 253 条抽逃出资相对第 252 条未按期出资的跨条/主从双重倒挂（`legislativeDefect`，含 2018 旧法第 199 条“仅限虚假出资金额”文本沿革对照），以及第 263 条民事优先瀑布**：
   - 真实建入 `[20181026, 20240701)` 与 `≥ 20240701` 双版本判定器：证成 2018 旧法第 199 条字面仅以“虚假出资金额”为基数（单纯未按期交付基数为 0）且第 199、200 条均无主管人员个人罚则；2023 修法在补齐第 252 条“未出资金额”及一般定额档的同时，将第 253 条主管人员罚则设为第 252 条的 3 倍（`[3万, 30万]` vs `[1万, 10万]`），却遗留第 253 条股东无保底 `5%–15%`，致小额抽逃出现跨条与主从双重倒挂；补丁 `[max(5万, 5% w), max(30万, 15% w)]` 同时消除上下限全部倒挂且在 `≥ 200 万元` 区间与原法完全重合；
   - 第 263 条明确 `availableAssetsFen` 为**既往已实际缴纳罚款（不可退回）流出公司财产后、清偿时点剩余可供分配的公司财产快照**；对行政罚款高于刑事罚金且尚未缴清（`crimFine < imposed ∧ paid < imposed`）的实务争议，显式并列“刑事罚金封顶吸收读法”与“指导性案例 211 号不撤销原处罚决定差额存续读法”，证成两读法一致的充要条件及三项守恒与民事赔偿绝对优先。

*范围说明*：本模块仅核验上述条文的行政罚款算术幅度、法定前置事实、跨法罚金折抵净额及民事赔偿优先顺位；《行政处罚法》第 32、33 条从轻、减轻或不予处罚情节、吊销营业执照裁量、中介违法所得没收核定及刑事定罪量刑由外部程序独立认定。
-/

namespace CnLaw.Semantics.CompanyLegalLiability

open CnLaw
open CnLaw.Interpretation

/-! ## 一、精确货币尺度（整“分”基数 → 百分之一分 `centiFen` 罚款）与全章定额模态 -/

/-- `1 分 = 100 centiFen`（将法定整“分”金额无损升格至百分之一分 `centiFen = 10⁻⁴ 元` 尺度）。 -/
def fenToCentiFen (fen : Nat) : Nat := 100 * fen

/-- `1 元 = 100 分 = 10,000 centiFen`。 -/
def oneYuanCentiFen : Nat := 10_000

/-- `1 万元 = 1,000,000 分 = 100,000,000 centiFen`。 -/
def tenThousandYuanCentiFen : Nat := 100_000_000

/-- 2018 年修正《公司法》施行日（`2018-10-26`，有效窗口 `[20181026, 20240701)`）。 -/
def companyLaw2018EffectiveDate : Nat := 20181026

/-- 2023 年修订《公司法》施行日（`2024-07-01`，有效窗口 `≥ 20240701`）。 -/
def companyLaw2023EffectiveDate : Nat := 20240701

/-- 市场监管总局令第 95 号《公司登记管理实施办法》施行日（`2025-02-10`）。 -/
def samrOrder95EffectiveDate : Nat := 20250210

/-- 货币换算一致性核验定理：`1 元 = 100 分` 且 `1 万元 = 10,000 元`。 -/
theorem currency_scale_consistent :
    oneYuanCentiFen = fenToCentiFen 100 ∧
    tenThousandYuanCentiFen = 10_000 * oneYuanCentiFen ∧
    tenThousandYuanCentiFen = fenToCentiFen 1_000_000 := by
  simp [oneYuanCentiFen, tenThousandYuanCentiFen, fenToCentiFen]

/-- 法定罚款模态：区分必罚（`“处以”`）与裁量处/并处（`“可以处以 / 可以并处”`）。 -/
inductive FineModality where
  | mandatory      -- 法条明文“处以”，构成违法且满足前置条件时须在法定幅度内处以罚款
  | discretionary  -- 法条明文“可以处以 / 可以并处”，登记机关可单处责令改正/取缔/关闭，若决定罚款须落入幅度
  deriving DecidableEq, Repr, Inhabited

/-- 闭区间罚款幅度 `[lo, hi]`（单位：`centiFen`）及其法定模态。 -/
structure FineBand where
  modality : FineModality
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 幅度自身非空良定（正下限且下限不超过上限）。 -/
def FineBand.wellFormed (b : FineBand) : Prop :=
  0 < b.lo ∧ b.lo ≤ b.hi

/-- 在决定处以罚款的前提下，罚款金额 `fineCentiFen` 是否落入闭区间 `[lo, hi]`。 -/
def FineBand.allowsImposedFine (b : FineBand) (fineCentiFen : Nat) : Prop :=
  b.lo ≤ fineCentiFen ∧ fineCentiFen ≤ b.hi

/-- 综合模态判断最终罚款金额（`0` 代表未并处/未处以罚款）是否符合本条幅度规定。 -/
def FineBand.allowsOutcome (b : FineBand) (fineCentiFen : Nat) : Prop :=
  match b.modality with
  | .mandatory => b.allowsImposedFine fineCentiFen
  | .discretionary => fineCentiFen = 0 ∨ b.allowsImposedFine fineCentiFen

/--
整“分”基数 `baseFen` 上的精确比例罚款谓词（罚款 `fineCentiFen` 以 `centiFen` 计）：
因 `100 * fineCentiFen` 与 `ratePct * (100 * baseFen)` 两端同除以 `100`，
`rateLoPct% ≤ fine / base ≤ rateHiPct%` 在 `centiFen` 上精确等价于闭区间
`rateLoPct * baseFen ≤ fineCentiFen ∧ fineCentiFen ≤ rateHiPct * baseFen`，无任何舍入误差或空集退化。
-/
def proportionalFineOnFenHolds (baseFen fineCentiFen : Nat) (rateLoPct rateHiPct : Nat) : Prop :=
  rateLoPct * baseFen ≤ fineCentiFen ∧ fineCentiFen ≤ rateHiPct * baseFen

/-- 精确等价核验定理：`proportionalFineOnFenHolds` 与 `100` 倍交叉相乘不等式完全等价，且在任意 `baseFen > 0`、`rateLo ≤ rateHi` 上恒有整数解。 -/
theorem proportionalFineOnFen_iff_cross_mul_and_nonempty
    (baseFen fineCentiFen rateLo rateHi : Nat) (hRate : rateLo ≤ rateHi) :
    (proportionalFineOnFenHolds baseFen fineCentiFen rateLo rateHi ↔
      rateLo * fenToCentiFen baseFen ≤ 100 * fineCentiFen ∧
      100 * fineCentiFen ≤ rateHi * fenToCentiFen baseFen) ∧
    (0 < baseFen → 0 < rateLo →
      ∃ wCentiFen, 0 < wCentiFen ∧ proportionalFineOnFenHolds baseFen wCentiFen rateLo rateHi) := by
  unfold proportionalFineOnFenHolds fenToCentiFen
  constructor
  · rw [Nat.mul_left_comm rateLo 100 baseFen, Nat.mul_left_comm rateHi 100 baseFen]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.mul_le_mul_left 100 h1, Nat.mul_le_mul_left 100 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.le_of_mul_le_mul_left h1 (by decide), Nat.le_of_mul_le_mul_left h2 (by decide)⟩
  · intro hBase hLoPos
    refine ⟨rateHi * baseFen, ?_, ?_⟩
    · have hHiPos : 0 < rateHi := by omega
      exact Nat.mul_pos hHiPos hBase
    · exact ⟨Nat.mul_le_mul_right baseFen hRate, Nat.le_refl _⟩

/-! ### 第 251、255、259、260(2)、261 条定额幅度与前置程序 -/

/-- 第 251 条第 1 句信息公示违法一般情形公司罚款：`可以处以 1 万元以上 5 万元以下`。 -/
def art251OrdinaryCompanyBand : FineBand :=
  { modality := .discretionary
    lo := 1 * tenThousandYuanCentiFen
    hi := 5 * tenThousandYuanCentiFen }

/-- 第 251 条第 2 句信息公示违法情节严重公司罚款：`处以 5 万元以上 20 万元以下`。 -/
def art251SeriousCompanyBand : FineBand :=
  { modality := .mandatory
    lo := 5 * tenThousandYuanCentiFen
    hi := 20 * tenThousandYuanCentiFen }

/--
第 251 条第 2 句分号后直接负责的主管人员和其他直接责任人员罚款：`处以 1 万元以上 10 万元以下`
（注：按 `corpus/company_law.md` 第 1335 行句号与分号结构，该分句位于第 2 句“情节严重的”句内）。
-/
def art251SeriousManagerBand : FineBand :=
  { modality := .mandatory
    lo := 1 * tenThousandYuanCentiFen
    hi := 10 * tenThousandYuanCentiFen }

/-- 第 255 条合并、分立、减资、清算未依法通知或公告债权人公司罚款：`处以 1 万元以上 10 万元以下`。 -/
def art255NoticeOmissionBand : FineBand :=
  { modality := .mandatory
    lo := 1 * tenThousandYuanCentiFen
    hi := 10 * tenThousandYuanCentiFen }

/--
第 259 条冒用公司或分公司名义：`可以并处 10 万元以下的罚款`
（不并处时为 `0`；若决定并处整“分”人民币罚款，最小正整分单位为 `1 分 = fenToCentiFen 1`，上限 `10 万元`）。
-/
def art259MisuseNameBand : FineBand :=
  { modality := .discretionary
    lo := fenToCentiFen 1
    hi := 10 * tenThousandYuanCentiFen }

/-- 第 261 条外国公司擅自设立分支机构：`可以并处 5 万元以上 20 万元以下的罚款`。 -/
def art261ForeignBranchBand : FineBand :=
  { modality := .discretionary
    lo := 5 * tenThousandYuanCentiFen
    hi := 20 * tenThousandYuanCentiFen }

/-- 第 260 条第 2 款变更登记违规的阶段处置结果。 -/
inductive Art260ChangeRegAction where
  | noViolation
  | orderTimeLimitedRegistrationOnly
  | mandatoryFine (band : FineBand)
  deriving DecidableEq, Repr, Inhabited

/--
第 260 条第 2 款：“公司登记事项发生变更时，未依照本法规定办理有关变更登记的，
由公司登记机关责令限期登记；逾期不登记的，处以一万元以上十万元以下的罚款。”
- 未违反变更登记义务：`some .noViolation`；
- 已违反变更登记义务，但“责令限期登记后是否届期仍未登记”事实待核实（`none`）：返回 `none`；
- 尚未下达限期登记或限期尚未届满（`some false`）：仅可责令限期登记，禁止跳步罚款；
- 已核实责令限期登记后逾期不登记（`some true`）：触发 `1 万–10 万元` 必罚幅度。
-/
def evalArt260Para2
    (failedChangeReg : Bool)
    (overdueAfterRectificationOrder : Option Bool) : Option Art260ChangeRegAction :=
  if !failedChangeReg then
    some .noViolation
  else
    match overdueAfterRectificationOrder with
    | none => none
    | some false => some .orderTimeLimitedRegistrationOnly
    | some true =>
        some (.mandatoryFine
          { modality := .mandatory
            lo := 1 * tenThousandYuanCentiFen
            hi := 10 * tenThousandYuanCentiFen })

/-- 第 251 条良性基准定理：一般情形与情节严重在 `5 万元` 临界点精确衔接，下限、上限同步单调递增，且责任人员下限低于公司上限。 -/
theorem art251_ordinary_serious_boundary_continuous :
    art251OrdinaryCompanyBand.wellFormed ∧
    art251SeriousCompanyBand.wellFormed ∧
    art251OrdinaryCompanyBand.hi = art251SeriousCompanyBand.lo ∧
    art251OrdinaryCompanyBand.lo < art251SeriousCompanyBand.lo ∧
    art251OrdinaryCompanyBand.hi < art251SeriousCompanyBand.hi ∧
    art251SeriousManagerBand.lo < art251SeriousCompanyBand.hi := by
  simp [FineBand.wellFormed, art251OrdinaryCompanyBand, art251SeriousCompanyBand,
    art251SeriousManagerBand, tenThousandYuanCentiFen]

/-- 第 255、259、261 条定额幅度良定与必罚/裁量模态区分定理。 -/
theorem chapter14_fixed_bands_well_formed_and_modality :
    art255NoticeOmissionBand.wellFormed ∧
    art259MisuseNameBand.wellFormed ∧
    art261ForeignBranchBand.wellFormed ∧
    ¬ art255NoticeOmissionBand.allowsOutcome 0 ∧
    art259MisuseNameBand.allowsOutcome 0 ∧
    art261ForeignBranchBand.allowsOutcome 0 ∧
    (∀ fineFen, 0 < fineFen →
      (art259MisuseNameBand.allowsImposedFine (fenToCentiFen fineFen) ↔ fineFen ≤ 10_000_000)) := by
  refine ⟨?_, ?_, ?_, ?_, Or.inl rfl, Or.inl rfl, ?_⟩
  · simp [FineBand.wellFormed, art255NoticeOmissionBand, tenThousandYuanCentiFen]
  · simp [FineBand.wellFormed, art259MisuseNameBand, fenToCentiFen, tenThousandYuanCentiFen]
  · simp [FineBand.wellFormed, art261ForeignBranchBand, tenThousandYuanCentiFen]
  · simp [FineBand.allowsOutcome, FineBand.allowsImposedFine, art255NoticeOmissionBand, tenThousandYuanCentiFen]
  · intro fineFen hPos
    simp only [FineBand.allowsImposedFine, art259MisuseNameBand, fenToCentiFen, tenThousandYuanCentiFen]
    omega

/-- 第 260 条第 2 款三值完备定理：未核实逾期状态返回 `none`，未逾期阶段禁止跳步处以罚款。 -/
theorem art260_para2_precondition_gate :
    evalArt260Para2 false none = some .noViolation ∧
    evalArt260Para2 true none = none ∧
    evalArt260Para2 true (some false) = some .orderTimeLimitedRegistrationOnly ∧
    (∀ fine, evalArt260Para2 true (some true) =
      some (.mandatoryFine { modality := .mandatory, lo := 100_000_000, hi := 1_000_000_000 }) ∧
      (fine = 0 → ¬ ({ modality := .mandatory, lo := 100_000_000, hi := 1_000_000_000 } : FineBand).allowsOutcome fine)) := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  intro fine
  refine ⟨rfl, ?_⟩
  intro hZero
  subst hZero
  simp [FineBand.allowsOutcome, FineBand.allowsImposedFine]

/-! ## 二、第 256 条清算违法“单纯虚假记载”公司罚款基数归零（#443 第 18 项）、两级容斥去重补丁与第 254 条跨法边界 -/

/--
第 256 条清算阶段违法事实输入（金额均以整“分” `Nat` 计）：
- `inLiquidation`：公司是否处于清算阶段（第 256 条法定适用前提）；
- `concealedFen`：隐匿财产金额；
- `falseBalanceSheetFen`：对清算资产负债表（第 234 条第（一）项）作虚假记载的金额；
- `falsePropertyInventoryFen`：对清算财产清单（第 234 条第（一）项）作虚假记载的金额；
- `prematureDistFen`：未清偿债务前分配公司财产金额；
- `concealedDistOverlapFen`：同一笔被隐匿财产随后又在清偿前被分配的重叠金额（`≤ min concealedFen prematureDistFen`）；
- `falseDocsOverlapFen`：同一项财产差额同时体现在清算资产负债表与财产清单中的重叠虚假记载额（`≤ min falseBalanceSheetFen falsePropertyInventoryFen`）；
- `falseWithConcealedOrDistOverlapFen`：去重后的虚假记载净额中，其对应底层财产已被计入隐匿/提前分配去重净额的重叠额（防补丁基数重复计罚同一笔被隐匿财产）。
-/
structure Art256LiquidationFacts where
  inLiquidation : Bool
  concealedFen : Nat
  falseBalanceSheetFen : Nat
  falsePropertyInventoryFen : Nat
  prematureDistFen : Nat
  concealedDistOverlapFen : Nat
  falseDocsOverlapFen : Nat := 0
  falseWithConcealedOrDistOverlapFen : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- 隐匿财产与未清偿债务前分配财产的一级容斥去重净额（单位：分）。 -/
def Art256LiquidationFacts.netConcealedOrDistFen (f : Art256LiquidationFacts) : Nat :=
  f.concealedFen + f.prematureDistFen - f.concealedDistOverlapFen

/-- 清算资产负债表与财产清单两份文件间的一级容斥去重虚假记载净额（单位：分）。 -/
def Art256LiquidationFacts.dedupFalseRecordFen (f : Art256LiquidationFacts) : Nat :=
  f.falseBalanceSheetFen + f.falsePropertyInventoryFen - f.falseDocsOverlapFen

/--
输入有效域校验（防直接构造绕过与 `Nat` 减法截断掩盖越界）：
1. 必须处于清算期内（`inLiquidation = true`）；
2. 三项容斥重叠额分别不超过各自两集合的较小值。
-/
def Art256LiquidationFacts.domainValid (f : Art256LiquidationFacts) : Bool :=
  f.inLiquidation &&
    decide (f.concealedDistOverlapFen ≤ min f.concealedFen f.prematureDistFen) &&
    decide (f.falseDocsOverlapFen ≤ min f.falseBalanceSheetFen f.falsePropertyInventoryFen) &&
    decide (f.falseWithConcealedOrDistOverlapFen ≤ min f.dedupFalseRecordFen f.netConcealedOrDistFen)

/-- 是否构成第 256 条所列三类清算违法行为中的至少一类（单位：分）。 -/
def Art256LiquidationFacts.hasViolation (f : Art256LiquidationFacts) : Bool :=
  f.domainValid &&
    decide (0 < f.concealedFen + f.falseBalanceSheetFen + f.falsePropertyInventoryFen + f.prematureDistFen)

/-- 第 256 条“隐匿财产或者未清偿债务前分配公司财产金额”在两行为并存时的三种候选基数口径。 -/
inductive Art256BaseReading where
  | netDeduplicated  -- 去重净额：`concealedFen + prematureDistFen - concealedDistOverlapFen`
  | rawAdditive      -- 逐项相加：`concealedFen + prematureDistFen`
  | branchMax        -- 择大计罚：`max concealedFen prematureDistFen`
  deriving DecidableEq, Repr, Inhabited

/-- 计算第 256 条字面下的公司罚款基数（单位：整“分”）；越出有效域或未构成违法时返回 `none`。 -/
def evalArt256CompanyBaseFen (reading : Art256BaseReading) (f : Art256LiquidationFacts) : Option Nat :=
  if !f.hasViolation then
    none
  else
    match reading with
    | .netDeduplicated => some f.netConcealedOrDistFen
    | .rawAdditive => some (f.concealedFen + f.prematureDistFen)
    | .branchMax => some (max f.concealedFen f.prematureDistFen)

/-- 第 256 条直接负责的主管人员和其他直接责任人员法定必罚幅度（`1 万元以上 10 万元以下`）。 -/
def art256ManagerBand : FineBand :=
  { modality := .mandatory
    lo := 1 * tenThousandYuanCentiFen
    hi := 10 * tenThousandYuanCentiFen }

/-- 核验第 256 条字面下公司罚款金额 `companyFineCentiFen` 是否落入 `5%–10%` 法定比例区间。 -/
def art256LiteralCompanyFineHolds
    (reading : Art256BaseReading)
    (f : Art256LiquidationFacts)
    (companyFineCentiFen : Nat) : Prop :=
  ∃ baseFen, evalArt256CompanyBaseFen reading f = some baseFen ∧
    proportionalFineOnFenHolds baseFen companyFineCentiFen 5 10

/-- 防直接构造绕过定理：非清算阶段或任一重叠额超界一律被拒绝返回 `none`。 -/
theorem art256_invalid_or_clean_returns_none (reading : Art256BaseReading) (f : Art256LiquidationFacts) :
    evalArt256CompanyBaseFen reading f = none ↔ f.hasViolation = false := by
  unfold evalArt256CompanyBaseFen
  cases h : f.hasViolation <;> simp
  cases reading <;> simp

/-- 两行为并存时三种基数口径分歧定理：当隐匿财产与提前分配同时为正且存在重叠财产时，三种口径严格分离。 -/
theorem art256_readings_diverge_on_concurrent_acts
    (c d ov : Nat) (hC : 0 < c) (hD : 0 < d) (hOvPos : 0 < ov) (hOvLe : ov ≤ min c d) :
    let f : Art256LiquidationFacts :=
      { inLiquidation := true
        concealedFen := c
        falseBalanceSheetFen := 0
        falsePropertyInventoryFen := 0
        prematureDistFen := d
        concealedDistOverlapFen := ov }
    evalArt256CompanyBaseFen .netDeduplicated f = some (c + d - ov) ∧
    evalArt256CompanyBaseFen .rawAdditive f = some (c + d) ∧
    evalArt256CompanyBaseFen .branchMax f = some (max c d) ∧
    c + d - ov < c + d ∧
    max c d < c + d := by
  intro f
  have hDom : f.domainValid = true := by
    simp [f, Art256LiquidationFacts.domainValid, Art256LiquidationFacts.dedupFalseRecordFen,
      Art256LiquidationFacts.netConcealedOrDistFen, hOvLe]
  have hViol : f.hasViolation = true := by
    unfold Art256LiquidationFacts.hasViolation
    rw [hDom]
    simp [f]
    omega
  refine ⟨?_, ?_, ?_, by omega, by omega⟩ <;>
    simp [evalArt256CompanyBaseFen, Art256LiquidationFacts.netConcealedOrDistFen, hViol, f]

/--
**核心缺陷定理 1（#443 高优第 18 项，`legislativeDefect`）**：
对任意合法重叠约束下的清算虚假记载（`falseSheet + falseInv > 0`，`ovDocs ≤ min falseSheet falseInv`），
当公司仅对资产负债表或财产清单作虚假记载，而未隐匿财产且未提前分配财产（`concealed = 0, prematureDist = 0`）时：
1. 行为明确构成第 256 条违法（`hasViolation = true`），直接责任人员面临至少 `1 万元` 必罚下限；
2. 但在**全部三种基数口径**下，公司罚款基数恒为 `some 0`，唯一满足 `5%–10%` 比例约束的公司罚款为 `0`。
-/
theorem art256_pure_false_record_collapses_all_readings
    (reading : Art256BaseReading)
    (falseSheet falseInv ovDocs companyFineCentiFen : Nat)
    (hFalsePos : 0 < falseSheet + falseInv)
    (hOvDocs : ovDocs ≤ min falseSheet falseInv) :
    let f : Art256LiquidationFacts :=
      { inLiquidation := true
        concealedFen := 0
        falseBalanceSheetFen := falseSheet
        falsePropertyInventoryFen := falseInv
        prematureDistFen := 0
        concealedDistOverlapFen := 0
        falseDocsOverlapFen := ovDocs
        falseWithConcealedOrDistOverlapFen := 0 }
    f.hasViolation = true ∧
    evalArt256CompanyBaseFen reading f = some 0 ∧
    (art256LiteralCompanyFineHolds reading f companyFineCentiFen ↔ companyFineCentiFen = 0) ∧
    0 < art256ManagerBand.lo := by
  intro f
  have hDom : f.domainValid = true := by
    simp [f, Art256LiquidationFacts.domainValid, Art256LiquidationFacts.dedupFalseRecordFen,
      Art256LiquidationFacts.netConcealedOrDistFen, hOvDocs]
  have hViol : f.hasViolation = true := by
    unfold Art256LiquidationFacts.hasViolation
    rw [hDom]
    simp [f]
    omega
  have hBase : evalArt256CompanyBaseFen reading f = some 0 := by
    unfold evalArt256CompanyBaseFen
    rw [hViol]
    cases reading <;> simp [f, Art256LiquidationFacts.netConcealedOrDistFen]
  refine ⟨hViol, hBase, ?_, ?_⟩
  · constructor
    · intro hHolds
      rcases hHolds with ⟨baseFen, hb, hProp⟩
      rw [hBase] at hb
      injection hb with hb0
      subst hb0
      rcases hProp with ⟨_, hHi⟩
      omega
    · intro hZero
      subst hZero
      exact ⟨0, hBase, by simp [proportionalFineOnFenHolds]⟩
  · simp [art256ManagerBand, tenThousandYuanCentiFen]

/-! ### 第 256 条 × 第 254 条 × 2024《会计法》第 41 条多解释稳健性核验（`CnLaw.Interpretation`） -/

/--
候选解释 1（第 256 条严格文义读法）：
公司登记机关对清算违法公司的罚款基数限隐匿财产或未清偿债务前分配财产金额
（注：采用 `.doctrinalOpinion` 与 `.admissibleOpen` 表征尚未经全国人大常委会法律解释或司法解释专门裁断的条文文义解释分支）。
-/
def art256SamrCorporateSanctionCandidate : Candidate Art256LiquidationFacts :=
  { id := "company_law_2023_art256_samr_literal"
    provisionId := "/cn/law/company_law/art256"
    methods := [.literal]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "中华人民共和国公司法（2023年修订）第256条严格文义读法"
        effectiveDate := some companyLaw2023EffectiveDate
        scopeNote := "公司登记机关依第256条对公司罚款的基数仅限隐匿财产或未清偿债务前分配公司财产金额" }
    status := .admissibleOpen
    applies := fun f => f.hasViolation = true
    holds := fun f => 0 < f.concealedFen + f.prematureDistFen }

/--
候选解释 2（跨条体系衔接第 254 条第（二）项 × 2024《会计法》第 41 条读法）：
若清算资产负债表同时构成对外提供的虚假财务会计报告，可另由财政部门依《会计法》第 41 条对单位并处罚款；
但该路径仍不覆盖“单纯对清算财产清单（第 234 条第（一）项）作虚假记载”且无隐匿/提前分配的情形。
-/
def art254AccountingFallbackCandidate : Candidate Art256LiquidationFacts :=
  { id := "company_law_2023_art254_accounting_law_2024_art41_fallback"
    provisionId := "/cn/law/company_law/art256"
    methods := [.systematic]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "公司法第254条第（二）项转致会计法（2024修改）第41条体系衔接读法"
        effectiveDate := some companyLaw2023EffectiveDate
        scopeNote := "仅当涉及虚假财务会计报告（资产负债表）时可尝试移送财政部门处罚，不覆盖单纯清算财产清单虚假记载" }
    status := .admissibleOpen
    applies := fun f => f.hasViolation = true
    holds := fun f => 0 < f.concealedFen + f.prematureDistFen + f.falseBalanceSheetFen }

def art256CorporateSanctionCandidates : List (Candidate Art256LiquidationFacts) :=
  [art256SamrCorporateSanctionCandidate, art254AccountingFallbackCandidate]

/-- 单纯清算财产清单（第 234 条第（一）项）虚假记载适用域（`falsePropertyInventoryFen > 0`，其余三项违法金额及重叠额均为 0）。 -/
def purePropertyInventoryFalseDomain (f : Art256LiquidationFacts) : Prop :=
  f.inLiquidation = true ∧
  f.concealedFen = 0 ∧
  f.falseBalanceSheetFen = 0 ∧
  0 < f.falsePropertyInventoryFen ∧
  f.prematureDistFen = 0 ∧
  f.concealedDistOverlapFen = 0 ∧
  f.falseDocsOverlapFen = 0 ∧
  f.falseWithConcealedOrDistOverlapFen = 0

/-- 跨解释稳健性定理：即便计入第 254 条/《会计法》第 41 条体系转致读法，单纯清算财产清单虚假记载在现行全部候选解释下均无公司罚款依据。 -/
theorem art256_pure_inventory_false_record_gap_robust :
    RobustPropertyOn
      purePropertyInventoryFalseDomain
      art256CorporateSanctionCandidates
      (fun holds => ∀ f, purePropertyInventoryFalseDomain f → ¬ holds f) := by
  refine ⟨⟨art256SamrCorporateSanctionCandidate, by simp [art256CorporateSanctionCandidates], rfl, ?_⟩, ?_⟩
  · intro f ⟨hLiq, hC, hBS, hInv, hD, hOv1, hOv2, hOv3⟩
    simp [art256SamrCorporateSanctionCandidate, Art256LiquidationFacts.hasViolation,
      Art256LiquidationFacts.domainValid, Art256LiquidationFacts.dedupFalseRecordFen,
      Art256LiquidationFacts.netConcealedOrDistFen, hLiq, hC, hBS, hD, hOv1, hOv2, hOv3]
    omega
  · intro cand hMem _ _ f ⟨_, hC, hBS, _, hD, _, _, _⟩
    simp only [art256CorporateSanctionCandidates, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · simp [art256SamrCorporateSanctionCandidate, hC, hD]
    · simp [art254AccountingFallbackCandidate, hC, hD, hBS]

/--
第 256 条两级容斥去重修法补丁基数（单位：整“分”）：
`patchedBaseFen = netConcealedOrDistFen + dedupFalseRecordFen - falseWithConcealedOrDistOverlapFen`。
- 第一级去重消除资产负债表与财产清单对同一笔财产虚假差额的 2 倍重计；
- 第二级去重消除同一笔被隐匿/提前分配财产因同步漏记在报表中导致的 3 倍重计。
-/
def evalArt256PatchedCompanyBaseFen (f : Art256LiquidationFacts) : Option Nat :=
  if !f.hasViolation then
    none
  else
    some (f.netConcealedOrDistFen + f.dedupFalseRecordFen - f.falseWithConcealedOrDistOverlapFen)

/--
第 256 条补丁完备性、保守兼容与防重计三合一定理：
1. 任意构成第 256 条违法的有效输入，去重补丁基数恒严格为正（因而 `5%–10%` 必含正整 `centiFen` 罚款解）；
2. 无虚假记载时，补丁基数与 `netDeduplicated` 原基数完全相等；
3. **防二倍/三倍重计核验**：对同一笔金额为 `a > 0` 的隐匿机器，即使同时在资产负债表和财产清单中漏记 `a`（`ovDocs = a, ovWithCD = a`），补丁基数精确等于 `1 × a`，绝不膨胀为 `2a` 或 `3a`。
-/
theorem art256_patched_positive_conservative_and_deduplicated :
    (∀ f : Art256LiquidationFacts, f.hasViolation = true →
      (∃ baseFen, evalArt256PatchedCompanyBaseFen f = some baseFen ∧ 0 < baseFen) ∧
      (f.falseBalanceSheetFen = 0 → f.falsePropertyInventoryFen = 0 →
        evalArt256PatchedCompanyBaseFen f = evalArt256CompanyBaseFen .netDeduplicated f)) ∧
    (∀ a : Nat, 0 < a →
      evalArt256PatchedCompanyBaseFen
        { inLiquidation := true
          concealedFen := a
          falseBalanceSheetFen := a
          falsePropertyInventoryFen := a
          prematureDistFen := 0
          concealedDistOverlapFen := 0
          falseDocsOverlapFen := a
          falseWithConcealedOrDistOverlapFen := a } = some a) := by
  constructor
  · intro f hViol
    have hDom : f.domainValid = true := by
      unfold Art256LiquidationFacts.hasViolation at hViol
      cases hd : f.domainValid
      · simp [hd] at hViol
      · rfl
    unfold Art256LiquidationFacts.domainValid at hDom
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hDom
    rcases hDom with ⟨⟨⟨_, hOv1⟩, hOv2⟩, hOv3⟩
    have hPosSum : 0 < f.concealedFen + f.falseBalanceSheetFen +
        f.falsePropertyInventoryFen + f.prematureDistFen := by
      unfold Art256LiquidationFacts.hasViolation at hViol
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hViol
      exact hViol.2
    unfold Art256LiquidationFacts.dedupFalseRecordFen Art256LiquidationFacts.netConcealedOrDistFen at *
    constructor
    · refine ⟨(f.concealedFen + f.prematureDistFen - f.concealedDistOverlapFen) +
        (f.falseBalanceSheetFen + f.falsePropertyInventoryFen - f.falseDocsOverlapFen) -
        f.falseWithConcealedOrDistOverlapFen, ?_, ?_⟩
      · simp [evalArt256PatchedCompanyBaseFen, Art256LiquidationFacts.netConcealedOrDistFen,
          Art256LiquidationFacts.dedupFalseRecordFen, hViol]
      · omega
    · intro hBS hInv
      have hOv2Zero : f.falseDocsOverlapFen = 0 := by omega
      have hOv3Zero : f.falseWithConcealedOrDistOverlapFen = 0 := by omega
      simp [evalArt256PatchedCompanyBaseFen, evalArt256CompanyBaseFen,
        Art256LiquidationFacts.netConcealedOrDistFen, Art256LiquidationFacts.dedupFalseRecordFen,
        hViol, hBS, hInv, hOv2Zero, hOv3Zero]
  · intro a hA
    have hViol : ({ inLiquidation := true
                    concealedFen := a
                    falseBalanceSheetFen := a
                    falsePropertyInventoryFen := a
                    prematureDistFen := 0
                    concealedDistOverlapFen := 0
                    falseDocsOverlapFen := a
                    falseWithConcealedOrDistOverlapFen := a } : Art256LiquidationFacts).hasViolation = true := by
      simp [Art256LiquidationFacts.hasViolation, Art256LiquidationFacts.domainValid,
        Art256LiquidationFacts.dedupFalseRecordFen, Art256LiquidationFacts.netConcealedOrDistFen]
      omega
    simp [evalArt256PatchedCompanyBaseFen, Art256LiquidationFacts.netConcealedOrDistFen,
      Art256LiquidationFacts.dedupFalseRecordFen, hViol]

/-! ## 三、第 250 条欺诈取得公司登记双分支倒挂、公司/高管主从倒挂与总局令第 95 号第 26 条中介分流 -/

/--
第 250 条欺诈取得公司登记的两类法定行为（均要求已“取得公司登记” `registrationObtained = true`）：
- `overstatedCapital`：虚报注册资本（依《市场主体登记管理条例》第 45 条第 1 款及《公司法》第 47 条第 2 款、第 98/107 条，须满足实行注册资本实缴登记制/法定实缴验资前提 `paidInRegimeApplicable = true` 且 `overstatedFen > 0`）；
- `falseMaterialOrOtherFraud`：提交虚假材料或者采取其他欺诈手段隐瞒重要事实。
-/
inductive Art250RegistrationFraud where
  | overstatedCapital (paidInRegimeApplicable : Bool) (overstatedFen : Nat)
  | falseMaterialOrOtherFraud
  deriving DecidableEq, Repr, Inhabited

/-- 第 250 条“提交虚假材料或者采取其他欺诈手段隐瞒重要事实”公司必罚幅度：`5 万元以上 200 万元以下`。 -/
def art250FalseMaterialCompanyBand : FineBand :=
  { modality := .mandatory
    lo := 5 * tenThousandYuanCentiFen
    hi := 200 * tenThousandYuanCentiFen }

/-- 第 250 条直接负责的主管人员和其他直接责任人员必罚幅度（2023 修法新增）：`3 万元以上 30 万元以下`。 -/
def art250ManagerBand : FineBand :=
  { modality := .mandatory
    lo := 3 * tenThousandYuanCentiFen
    hi := 30 * tenThousandYuanCentiFen }

/--
统一核验第 250 条公司罚款金额 `companyFineCentiFen`：
未取得公司登记、非实缴登记制适用对象误套虚报分支、或虚报金额为 `0` 时一律返回 `none`。
-/
def evalArt250CompanyFineHolds
    (registrationObtained : Bool)
    (fraud : Art250RegistrationFraud)
    (companyFineCentiFen : Nat) : Option Prop :=
  if !registrationObtained then
    none
  else
    match fraud with
    | .overstatedCapital paidInRegime overstatedFen =>
        if !paidInRegime || overstatedFen == 0 then
          none
        else
          some (proportionalFineOnFenHolds overstatedFen companyFineCentiFen 5 15)
    | .falseMaterialOrOtherFraud =>
        some (art250FalseMaterialCompanyBand.allowsImposedFine companyFineCentiFen)

/-- 第 250 条前置定义域守卫定理：未取得公司登记、非实缴制适用对象或 `0` 虚报额均被拒绝返回 `none`。 -/
theorem art250_precondition_guard (fine : Nat) :
    (∀ fraud, evalArt250CompanyFineHolds false fraud fine = none) ∧
    (∀ uFen, evalArt250CompanyFineHolds true (.overstatedCapital false uFen) fine = none) ∧
    evalArt250CompanyFineHolds true (.overstatedCapital true 0) fine = none := by
  refine ⟨fun _ => rfl, fun _ => rfl, rfl⟩

/-- 防空真引理：对任意正整“分”基数 `uFen > 0`，`5%–15%` 比例罚款集合在 `centiFen` 上恒非空（含正整数下界 `5 * uFen` 与上界 `15 * uFen`）。 -/
theorem proportional_5_15_nonempty_of_fen (uFen : Nat) (hu : 0 < uFen) :
    0 < 5 * uFen ∧
    proportionalFineOnFenHolds uFen (5 * uFen) 5 15 ∧
    proportionalFineOnFenHolds uFen (15 * uFen) 5 15 := by
  unfold proportionalFineOnFenHolds
  omega

/--
**核心缺陷定理 2A（第 250 条分支间上限低于下限充要条件，`legislativeDefect`）**：
在取得公司登记且适用实缴登记制前提下，对任意正整“分”虚报注册资本金额 `uFen > 0`：
当且仅当 `3 * uFen < 100,000,000`（即虚报金额不足 `33.33... 万元`）时，虚报分支允许的**全部合法罚款（含精确上限 `15%`）**
均严格低于同条“提交虚假材料”分支的**最低罚款 `5 万元`**。
-/
theorem art250_overstated_below_false_material_floor_iff (uFen : Nat) (_hu : 0 < uFen) :
    (∀ fine, proportionalFineOnFenHolds uFen fine 5 15 →
      fine < art250FalseMaterialCompanyBand.lo) ↔
      3 * uFen < 100_000_000 := by
  unfold proportionalFineOnFenHolds art250FalseMaterialCompanyBand tenThousandYuanCentiFen
  simp only
  constructor
  · intro hAll
    have hMax : 5 * uFen ≤ 15 * uFen ∧ 15 * uFen ≤ 15 * uFen := by omega
    have hLt := hAll (15 * uFen) hMax
    omega
  · intro hLt fine hBounds
    rcases hBounds with ⟨_, hHi⟩
    omega

/--
**核心缺陷定理 2B（第 250 条 2023 修法新增“公司最高罚低于主管人员最低罚”主从倒挂充要条件，`legislativeDefect`）**：
对任意正整“分”虚报注册资本金额 `uFen > 0`，当且仅当 `uFen < 20,000,000`（即不足 `20 万元`）时，
虚报注册资本**公司本身**可被处以的最高罚款严格低于其**直接负责的主管人员**的法定最低罚款 `3 万元`。
-/
theorem art250_company_ceiling_below_manager_floor_iff (uFen : Nat) (_hu : 0 < uFen) :
    (∀ fine, proportionalFineOnFenHolds uFen fine 5 15 →
      fine < art250ManagerBand.lo) ↔
      uFen < 20_000_000 := by
  unfold proportionalFineOnFenHolds art250ManagerBand tenThousandYuanCentiFen
  simp only
  constructor
  · intro hAll
    have hMax : 5 * uFen ≤ 15 * uFen ∧ 15 * uFen ≤ 15 * uFen := by omega
    have hLt := hAll (15 * uFen) hMax
    omega
  · intro hLt fine hBounds
    rcases hBounds with ⟨_, hHi⟩
    omega

/-- 第 250 条具体见证算例：虚报注册资本 `10 万元`（`10,000,000 分`）时，公司最高罚款为 `1.5 万元`，同时低于虚假材料最低罚 `5 万元` 与主管人员最低罚 `3 万元`。 -/
theorem art250_ten_wan_double_inversion_witness (fine : Nat)
    (hFine : proportionalFineOnFenHolds 10_000_000 fine 5 15) :
    fine ≤ 150_000_000 ∧
    fine < art250ManagerBand.lo ∧
    fine < art250FalseMaterialCompanyBand.lo := by
  rcases hFine with ⟨_, hHi⟩
  unfold art250ManagerBand art250FalseMaterialCompanyBand tenThousandYuanCentiFen at *
  simp only at *
  omega

/--
第 250 条虚报注册资本分支修法补丁（输出单位：`centiFen` 闭区间 `Option (Nat × Nat)`）：
- 严格校验 `registrationObtained`、`paidInRegimeApplicable` 与 `0 < uFen`；
- 下限取 `max(5 万元, 5% u)`（对齐同条虚假材料下限 `5 万元`，且高于主管人员下限 `3 万元`）；
- 上限取 `max(30 万元, 15% u)`（对齐同条主管人员上限 `30 万元`，彻底消除公司上限低于主管人员上限的残余倒挂）。
-/
def evalArt250PatchedBoundsCentiFen
    (registrationObtained paidInRegimeApplicable : Bool)
    (uFen : Nat) : Option (Nat × Nat) :=
  if !registrationObtained || !paidInRegimeApplicable || uFen == 0 then
    none
  else
    some (max (5 * tenThousandYuanCentiFen) (5 * uFen),
          max (30 * tenThousandYuanCentiFen) (15 * uFen))

/-- 第 250 条补丁前置拒绝、良定、上下限双向消解主从/分支倒挂、单调不减及 `≥ 200 万元` 保守重合定理。 -/
theorem art250_patched_complete_properties :
    evalArt250PatchedBoundsCentiFen true true 0 = none ∧
    (∀ u₁ u₂ : Nat, 0 < u₁ → u₁ ≤ u₂ →
      ∃ b₁ b₂,
        evalArt250PatchedBoundsCentiFen true true u₁ = some b₁ ∧
        evalArt250PatchedBoundsCentiFen true true u₂ = some b₂ ∧
        b₁.1 ≤ b₁.2 ∧
        art250FalseMaterialCompanyBand.lo ≤ b₁.1 ∧
        art250ManagerBand.lo < b₁.1 ∧
        art250ManagerBand.hi ≤ b₁.2 ∧
        b₁.1 ≤ b₂.1 ∧
        b₁.2 ≤ b₂.2) ∧
    (∀ uFen : Nat, 200_000_000 ≤ uFen →
      evalArt250PatchedBoundsCentiFen true true uFen = some (5 * uFen, 15 * uFen)) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro u₁ u₂ hPos1 hLe
    have hPos2 : 0 < u₂ := by omega
    have hZ1 : (u₁ == 0) = false := by cases u₁ <;> simp at hPos1 ⊢
    have hZ2 : (u₂ == 0) = false := by cases u₂ <;> simp at hPos2 ⊢
    refine ⟨(max (5 * tenThousandYuanCentiFen) (5 * u₁), max (30 * tenThousandYuanCentiFen) (15 * u₁)),
            (max (5 * tenThousandYuanCentiFen) (5 * u₂), max (30 * tenThousandYuanCentiFen) (15 * u₂)),
            ?_, ?_, ?_⟩
    · simp [evalArt250PatchedBoundsCentiFen, hZ1]
    · simp [evalArt250PatchedBoundsCentiFen, hZ2]
    · unfold art250FalseMaterialCompanyBand art250ManagerBand tenThousandYuanCentiFen
      simp only
      omega
  · intro uFen hLarge
    have hZ : (uFen == 0) = false := by cases uFen <;> simp at hLarge ⊢
    simp [evalArt250PatchedBoundsCentiFen, hZ, tenThousandYuanCentiFen]
    omega

/--
市场监管总局令第 95 号《公司登记管理实施办法》（2025-02-10 施行）第 26 条：
针对“提交虚假材料或者采取其他欺诈手段隐瞒重要事实进行公司登记”（申请办理登记阶段即触发）的中介机构三路行为：
- `delegateAssistance (knewOrShouldKnow : Bool)`：第 26 条第 1 款接受委托代办或协助虚假登记（仅在明知或应当知道时没收违法所得、处 10 万元以下罚款；善意不知情且不应知的不触发本款处罚）；
- `actingInOwnOrUsurpedName`：第 26 条第 2 款以自己名义或者冒用他人名义进行虚假登记（按《公司法》第 250 条对公司及直接责任人员依法从重处罚）。
-/
inductive Samr95IntermediaryConduct where
  | delegateAssistance (knewOrShouldKnow : Bool)
  | actingInOwnOrUsurpedName
  deriving DecidableEq, Repr, Inhabited

inductive Samr95Art26Sanction where
  | noArt26Penalty
  | confiscateAndMandatoryFineUpToTenWan
  | referToCompanyLawArt250Heavy
  deriving DecidableEq, Repr, Inhabited

/-- 核验总局令第 95 号第 26 条的施行日期边界（`queryDate ≥ 20250210`）、主观明知/应知要件与两款分流。 -/
def evalSamr95Art26 (queryDate : Nat) (conduct : Samr95IntermediaryConduct) : Option Samr95Art26Sanction :=
  if queryDate < samrOrder95EffectiveDate then
    none
  else
    match conduct with
    | .delegateAssistance false => some .noArt26Penalty
    | .delegateAssistance true => some .confiscateAndMandatoryFineUpToTenWan
    | .actingInOwnOrUsurpedName => some .referToCompanyLawArt250Heavy

/-- 总局令第 95 号第 26 条生效前隔离、善意代办免罚与生效后恶意义务分流定理。 -/
theorem samr95_art26_temporal_scienter_and_mode_gate (day : Nat) :
    (day < samrOrder95EffectiveDate →
      ∀ c, evalSamr95Art26 day c = none) ∧
    (samrOrder95EffectiveDate ≤ day →
      evalSamr95Art26 day (.delegateAssistance false) = some .noArt26Penalty ∧
      evalSamr95Art26 day (.delegateAssistance true) = some .confiscateAndMandatoryFineUpToTenWan ∧
      evalSamr95Art26 day .actingInOwnOrUsurpedName = some .referToCompanyLawArt250Heavy) := by
  constructor
  · intro hLt c
    unfold evalSamr95Art26
    simp [hLt]
  · intro hGe
    unfold evalSamr95Art26
    have hNotLt : ¬ day < samrOrder95EffectiveDate := by omega
    simp [hNotLt]

/-! ## 四、第 253 条抽逃出资 vs 第 252 条未按期出资：2018→2023 双版本沿革、跨条倒挂与主从倒挂 -/

/-- 第 252 条一般情形（非情节严重）股东罚款：`可以处以 5 万元以上 20 万元以下`（裁量模态）。 -/
def art252OrdinaryShareholderBand : FineBand :=
  { modality := .discretionary
    lo := 5 * tenThousandYuanCentiFen
    hi := 20 * tenThousandYuanCentiFen }

/-- 第 252 条直接负责的主管人员和其他直接责任人员必罚幅度：`1 万元以上 10 万元以下`。 -/
def art252ManagerBand : FineBand :=
  { modality := .mandatory
    lo := 1 * tenThousandYuanCentiFen
    hi := 10 * tenThousandYuanCentiFen }

/-- 第 253 条抽逃出资直接负责的主管人员和其他直接责任人员必罚幅度：`3 万元以上 30 万元以下`。 -/
def art253ManagerBand : FineBand :=
  { modality := .mandatory
    lo := 3 * tenThousandYuanCentiFen
    hi := 30 * tenThousandYuanCentiFen }

/--
按施行日期核验 **2018 年旧《公司法》第 199 条**（有效窗口 `[20181026, 20240701)`）字面罚款基数（单位：分）：
2018 年第 199 条原文为：“公司的发起人、股东虚假出资，未交付或者未按期交付作为出资的货币或者非货币财产的，
由公司登记机关责令改正，处以**虚假出资金额**百分之五以上百分之十五以下的罚款。”
（字面基数仅列 `falseCapitalFen`，未列单纯未按期交付的 `unpaidOnlyFen`；2023 年第 252 条始补入“或者未出资金额”。）
-/
def evalArt199LiteralBaseFen2018
    (queryDate falseCapitalFen unpaidOnlyFen : Nat) : Option Nat :=
  if queryDate < companyLaw2018EffectiveDate || companyLaw2023EffectiveDate ≤ queryDate then
    none
  else if falseCapitalFen + unpaidOnlyFen == 0 then
    none
  else
    some falseCapitalFen

/--
按施行日期核验抽逃出资在 **2018 年第 200 条**（`[20181026, 20240701)`）与 **2023 年第 253 条**（`≥ 20240701`）下的双轨罚则结构：
返回 `(股东比例罚款谓词, 主管人员个人必罚幅度 Option FineBand)`。
2018 年第 200 条无主管人员个人罚款（`none`）；2023 年第 253 条新增 `some art253ManagerBand`（`3 万–30 万元`）。
-/
def evalWithdrawalRegimeAtDate
    (queryDate : Nat)
    (companyFormed : Bool)
    (withdrawnFen shareholderFineCentiFen : Nat) : Option (Prop × Option FineBand) :=
  if !companyFormed || withdrawnFen == 0 || queryDate < companyLaw2018EffectiveDate then
    none
  else if queryDate < companyLaw2023EffectiveDate then
    some (proportionalFineOnFenHolds withdrawnFen shareholderFineCentiFen 5 15, none)
  else
    some (proportionalFineOnFenHolds withdrawnFen shareholderFineCentiFen 5 15, some art253ManagerBand)

/-- 2023《公司法》第 253 条现行股东罚款单点核验器（须在公司成立后且 `withdrawnFen > 0`）。 -/
def evalArt253ShareholderFineHolds
    (companyFormed : Bool)
    (withdrawnFen shareholderFineCentiFen : Nat) : Option Prop :=
  if !companyFormed || withdrawnFen == 0 then
    none
  else
    some (proportionalFineOnFenHolds withdrawnFen shareholderFineCentiFen 5 15)

/-- 第 253 条定义域守卫定理：公司成立前或抽逃额为 `0` 时一律返回 `none`。 -/
theorem art253_domain_guard (formed : Bool) (wFen fine : Nat) :
    evalArt253ShareholderFineHolds formed wFen fine = none ↔ (formed = false ∨ wFen = 0) := by
  unfold evalArt253ShareholderFineHolds
  cases formed <;> cases wFen <;> simp

/-- 立法恶性评价锚点定理：2023《公司法》第 253 条对抽逃出资直接责任人员的罚款下限与上限，均精确为第 252 条的 3 倍。 -/
theorem art253_manager_fine_three_times_art252 :
    art253ManagerBand.lo = 3 * art252ManagerBand.lo ∧
    art253ManagerBand.hi = 3 * art252ManagerBand.hi := by
  simp [art253ManagerBand, art252ManagerBand, tenThousandYuanCentiFen]

/--
2018→2023 修法沿革实质对比定理（非重言式跨版本证明）：
1. 在 `[20181026, 20240701)` 期间，2018 旧法第 199 条对单纯未按期交付（`falseCap = 0, unpaidOnly > 0`）字面罚款基数为 `some 0`，且第 200 条抽逃出资无主管人员个人罚则（`none`）；
2. 自 `20240701` 起，2018 旧法第 199 条失效（`none`），而第 253 条在维持股东 `5%–15%` 比例罚的同时新增主管人员 `3 万–30 万元` 必罚幅度（`some art253ManagerBand`）。
-/
theorem company2018_to_2023_edition_evolution
    (d2018 d2023 unpaidFen wFen fine : Nat)
    (h2018 : companyLaw2018EffectiveDate ≤ d2018 ∧ d2018 < companyLaw2023EffectiveDate)
    (h2023 : companyLaw2023EffectiveDate ≤ d2023)
    (hUnpaid : 0 < unpaidFen)
    (hW : 0 < wFen) :
    evalArt199LiteralBaseFen2018 d2018 0 unpaidFen = some 0 ∧
    evalArt199LiteralBaseFen2018 d2023 0 unpaidFen = none ∧
    evalWithdrawalRegimeAtDate d2018 true wFen fine =
      some (proportionalFineOnFenHolds wFen fine 5 15, none) ∧
    evalWithdrawalRegimeAtDate d2023 true wFen fine =
      some (proportionalFineOnFenHolds wFen fine 5 15, some art253ManagerBand) := by
  rcases h2018 with ⟨h18Lo, h18Hi⟩
  have hWZ : (wFen == 0) = false := by cases wFen <;> simp at hW ⊢
  have hNotLt18 : ¬ d2018 < companyLaw2018EffectiveDate := by omega
  have hNotGe23 : ¬ companyLaw2023EffectiveDate ≤ d2018 := by omega
  have hNotLt23_18 : ¬ d2023 < companyLaw2018EffectiveDate := by
    unfold companyLaw2018EffectiveDate companyLaw2023EffectiveDate at *
    omega
  have hNotLt23 : ¬ d2023 < companyLaw2023EffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [evalArt199LiteralBaseFen2018, hNotLt18, hNotGe23]
    omega
  · simp [evalArt199LiteralBaseFen2018, h2023]
  · simp [evalWithdrawalRegimeAtDate, hWZ, hNotLt18, h18Hi]
  · simp [evalWithdrawalRegimeAtDate, hWZ, hNotLt23_18, hNotLt23]

/-- 模态不对称定理：第 252 条一般情形（“可以处以”）允许单处责令改正而不并处罚款（`0`），第 253 条抽逃出资（“处以”）对任意正抽逃额禁止零罚款。 -/
theorem art252_discretionary_zero_vs_art253_mandatory_positive (wFen : Nat) (hw : 0 < wFen) :
    art252OrdinaryShareholderBand.allowsOutcome 0 ∧
    ¬ proportionalFineOnFenHolds wFen 0 5 15 := by
  refine ⟨Or.inl rfl, ?_⟩
  unfold proportionalFineOnFenHolds
  omega

/--
**核心缺陷定理 3A（第 253 条抽逃出资 vs 第 252 条一般未按期出资跨条轻重倒挂，`legislativeDefect`）**：
对任意正整“分”抽逃出资金额 `wFen > 0`，当且仅当 `3 * wFen < 100,000,000`（不足 `33.33... 万元`）时，
抽逃股东的**法定最高罚款**严格低于第 252 条一般情形决定处以罚款时的**法定最低罚款 `5 万元`**。
-/
theorem art253_withdrawal_ceiling_below_art252_imposed_floor_iff (wFen : Nat) (hw : 0 < wFen) :
    (∀ fine, proportionalFineOnFenHolds wFen fine 5 15 →
      fine < art252OrdinaryShareholderBand.lo) ↔
      3 * wFen < 100_000_000 := by
  exact art250_overstated_below_false_material_floor_iff wFen hw

/--
**核心缺陷定理 3B（第 253 条抽逃出资“主犯股东最高罚低于协助高管最低罚”主从倒挂，`legislativeDefect`）**：
对任意正整“分”抽逃出资金额 `wFen > 0`，当且仅当 `wFen < 20,000,000`（不足 `20 万元`）时，
抽逃出资股东本人的法定最高罚款严格低于同条直接责任人员的法定最低罚款 `3 万元`。
-/
theorem art253_shareholder_ceiling_below_manager_floor_iff (wFen : Nat) (hw : 0 < wFen) :
    (∀ fine, proportionalFineOnFenHolds wFen fine 5 15 →
      fine < art253ManagerBand.lo) ↔
      wFen < 20_000_000 := by
  exact art250_company_ceiling_below_manager_floor_iff wFen hw

/--
第 253 条抽逃出资股东罚款修法补丁（输出单位：`centiFen` 闭区间 `Option (Nat × Nat)`）：
校验 `companyFormed = true` 与 `0 < wFen`，补齐 `[max(5 万元, 5% w), max(30 万元, 15% w)]`，
同时消除跨条下限倒挂、股东上限低于高管下限倒挂以及股东上限低于高管上限（`30 万元`）倒挂。
-/
def evalArt253PatchedBoundsCentiFen (companyFormed : Bool) (wFen : Nat) : Option (Nat × Nat) :=
  evalArt250PatchedBoundsCentiFen companyFormed true wFen

theorem art253_patched_complete_properties :
    (∀ w, evalArt253PatchedBoundsCentiFen false w = none) ∧
    evalArt253PatchedBoundsCentiFen true 0 = none ∧
    (∀ w₁ w₂ : Nat, 0 < w₁ → w₁ ≤ w₂ →
      ∃ b₁ b₂,
        evalArt253PatchedBoundsCentiFen true w₁ = some b₁ ∧
        evalArt253PatchedBoundsCentiFen true w₂ = some b₂ ∧
        b₁.1 ≤ b₁.2 ∧
        art252OrdinaryShareholderBand.lo ≤ b₁.1 ∧
        art253ManagerBand.lo < b₁.1 ∧
        art253ManagerBand.hi ≤ b₁.2 ∧
        b₁.1 ≤ b₂.1 ∧
        b₁.2 ≤ b₂.2) ∧
    (∀ wFen : Nat, 200_000_000 ≤ wFen →
      evalArt253PatchedBoundsCentiFen true wFen = some (5 * wFen, 15 * wFen)) := by
  refine ⟨fun _ => rfl, rfl, art250_patched_complete_properties.2.1, art250_patched_complete_properties.2.2⟩

/-! ## 五、第 263 条民事赔偿优先清偿瀑布 ×《行政处罚法》第 35 条第 2 款及指导性案例 211 号两读法 -/

/--
同一公司违法行为涉及行政罚款与刑事罚金竞合时的三种法定事实状态（单位：整“分” `Nat`）：
- `noCriminalOverlap`：仅存在行政罚款（未构成犯罪），待缴罚款为 `adminUnpaidFen`；
- `crimeAfterAdminFine`：同一违法行为构成犯罪且移送前行政机关已作出罚款决定（核定额 `adminImposedFen`，**此前已实际缴纳并流出公司资金池的金额** `adminActuallyPaidFen`，法院判处罚金 `criminalAssessedFen`）；
- `crimeWithoutPriorAdminFine`：同一违法行为构成犯罪且移送前行政机关尚未给予罚款（依《行政处罚法》第 35 条第 2 款后段“行政机关尚未给予当事人罚款的，不再给予罚款”，仅余罚金 `criminalAssessedFen`）。
-/
inductive SameActPublicLiability where
  | noCriminalOverlap (adminUnpaidFen : Nat)
  | crimeAfterAdminFine (adminImposedFen adminActuallyPaidFen criminalAssessedFen : Nat)
  | crimeWithoutPriorAdminFine (criminalAssessedFen : Nat)
  deriving DecidableEq, Repr, Inhabited

/--
当同一行为行政核定罚款高于刑事罚金且移送前尚未缴清（`criminalAssessedFen < adminImposedFen ∧ adminActuallyPaidFen < adminImposedFen`，
例如《公司法》第 250 条罚款 `5%–15%` 高于《刑法》第 158 条虚报注册资本罪罚金 `1%–5%`）时的两种执行衔接读法：
- `criminalCapAbsorbsUnpaidAdmin`：刑事罚金生效后不再追缴超出罚金的未缴行政罚款余额，待缴净额为 `crimFine - min paid crimFine`；
- `unrevokedAdminExcessSurvives`：参照《行政执法机关移送涉嫌犯罪案件的规定》第 11 条及最高人民法院指导性案例 211 号（原行政处罚决定不因移送刑事而撤销，折抵属执行竞合消除重复部分），已缴款同时扣减两项责任后待缴净额为 `max imposed crimFine - paid`。
-/
inductive AdminCriminalExcessReading where
  | criminalCapAbsorbsUnpaidAdmin
  | unrevokedAdminExcessSurvives
  deriving DecidableEq, Repr, Inhabited

/--
第 263 条公司财产清偿输入台账：
**资产快照时点约定**：`availableAssetsFen` 为**此前任何已缴罚款 `adminActuallyPaidFen` 已实际流出公司账户（且即便高于罚金亦不退回该资产池）之后，在第 263 条清偿时点公司剩余可供执行的全部财产净额**；`distinctAdminUnpaidFen` 为独立于涉罪行为的其他已生效未缴行政罚款。
-/
structure Art263LiabilityLedger where
  availableAssetsFen : Nat
  civilCompensationDueFen : Nat
  distinctAdminUnpaidFen : Nat
  sameActPublic : SameActPublicLiability
  deriving DecidableEq, Repr, Inhabited

/--
第 263 条清偿结果：
第 263 条仅规定“先承担民事赔偿责任”，未规定剩余财产不足以同时清偿行政罚款与刑事罚金时的公法内部先后顺位；
本模型输出折抵后的**公法金钱责任合计受偿额** `publicAggregatePaidFen`，不虚构公法内部受偿顺位。
-/
structure Art263WaterfallResult where
  civilPaidFen : Nat
  civilShortfallFen : Nat
  publicNetDueFen : Nat
  publicAggregatePaidFen : Nat
  publicShortfallFen : Nat
  surplusAssetsFen : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 核验并计算《行政处罚法》第 35 条第 2 款折抵后的同一行为待缴公法金钱责任净额（`imposed < paid` 错账拒绝为 `none`）。 -/
def evalSameActNetPublicDueFen
    (reading : AdminCriminalExcessReading) : SameActPublicLiability → Option Nat
  | .noCriminalOverlap adminUnpaid => some adminUnpaid
  | .crimeWithoutPriorAdminFine crimFine => some crimFine
  | .crimeAfterAdminFine imposed paid crimFine =>
      if imposed < paid then
        none
      else
        match reading with
        | .criminalCapAbsorbsUnpaidAdmin => some (crimFine - min paid crimFine)
        | .unrevokedAdminExcessSurvives => some (max imposed crimFine - paid)

/-- 执行第 263 条“民事赔偿绝对优先 + 公法净额次顺位汇总清偿”瀑布。 -/
def settleArt263Waterfall
    (reading : AdminCriminalExcessReading)
    (ledger : Art263LiabilityLedger) : Option Art263WaterfallResult :=
  match evalSameActNetPublicDueFen reading ledger.sameActPublic with
  | none => none
  | some sameActNet =>
      let publicNetDue := ledger.distinctAdminUnpaidFen + sameActNet
      let civilPaid := min ledger.availableAssetsFen ledger.civilCompensationDueFen
      let civilShortfall := ledger.civilCompensationDueFen - civilPaid
      let afterCivil := ledger.availableAssetsFen - civilPaid
      let publicPaid := min afterCivil publicNetDue
      let publicShortfall := publicNetDue - publicPaid
      let surplus := afterCivil - publicPaid
      some
        { civilPaidFen := civilPaid
          civilShortfallFen := civilShortfall
          publicNetDueFen := publicNetDue
          publicAggregatePaidFen := publicPaid
          publicShortfallFen := publicShortfall
          surplusAssetsFen := surplus }

/-- 防越界掩盖定理：同一行为已缴罚款超过核定罚款额（`imposed < paid`）时，两读法下台账均被拒绝返回 `none`。 -/
theorem art263_overpaid_input_rejected
    (reading : AdminCriminalExcessReading)
    (assets civil distinct imposed paid crim : Nat)
    (hInvalid : imposed < paid) :
    settleArt263Waterfall reading
      { availableAssetsFen := assets
        civilCompensationDueFen := civil
        distinctAdminUnpaidFen := distinct
        sameActPublic := .crimeAfterAdminFine imposed paid crim } = none := by
  unfold settleArt263Waterfall evalSameActNetPublicDueFen
  simp [hInvalid]

/--
两读法一致与分歧充要定理（`interpretiveGap` 精确边界）：
在合法输入 `paid ≤ imposed` 下，刑事吸收读法与原决定差额存续读法给出相同待缴净额，
**当且仅当** `imposed ≤ crimFine ∨ paid = imposed`；反之当 `crimFine < imposed ∧ paid < imposed` 时，存续读法待缴额严格更高。
-/
theorem art263_excess_readings_agree_iff (imposed paid crim : Nat) (hValid : paid ≤ imposed) :
    (evalSameActNetPublicDueFen .criminalCapAbsorbsUnpaidAdmin (.crimeAfterAdminFine imposed paid crim) =
     evalSameActNetPublicDueFen .unrevokedAdminExcessSurvives (.crimeAfterAdminFine imposed paid crim)) ↔
      (imposed ≤ crim ∨ paid = imposed) := by
  unfold evalSameActNetPublicDueFen
  have hNotLt : ¬ imposed < paid := by omega
  simp only [hNotLt, ↓reduceIte, Option.some.injEq]
  omega

/-- “核定未缴不折抵罚金”定理：当 `imposed ≤ crim` 且 `paid = 0` 时，两读法下待缴净额均精确等于全额罚金 `crim`（仅作出罚款决定而未实缴绝不折抵罚金）。 -/
theorem art263_unpaid_admin_fine_does_not_offset_criminal
    (reading : AdminCriminalExcessReading) (imposed crim : Nat) (hLe : imposed ≤ crim) :
    evalSameActNetPublicDueFen reading (.crimeAfterAdminFine imposed 0 crim) = some crim := by
  unfold evalSameActNetPublicDueFen
  cases reading <;> simp <;> omega

/-- 《行政处罚法》第 35 条第 2 款后段核验定理：构成犯罪前尚未给予行政罚款的，不再叠加行政罚款，两读法下净待缴公法责任均精确等于罚金。 -/
theorem art263_no_prior_admin_fine_no_double_imposition
    (reading : AdminCriminalExcessReading) (crim : Nat) :
    evalSameActNetPublicDueFen reading (.crimeWithoutPriorAdminFine crim) = some crim := by
  cases reading <;> rfl

/-- 折抵封顶不倒欠定理：当同一行为实际已缴行政罚款已缴清核定额且达到或超过刑事罚金（`crim ≤ paid ∧ paid = imposed`）时，两读法下待缴净额均精确归零。 -/
theorem art263_paid_offset_caps_at_zero
    (reading : AdminCriminalExcessReading) (imposed paid crim : Nat)
    (hPaidFull : paid = imposed) (hCover : crim ≤ paid) :
    evalSameActNetPublicDueFen reading (.crimeAfterAdminFine imposed paid crim) = some 0 := by
  subst hPaidFull
  unfold evalSameActNetPublicDueFen
  cases reading <;> simp <;> omega

/-- 第 263 条三项全额守恒定律（对两种折抵读法全称成立）：公司剩余可用资产、民事债权、折抵后公法净债务在清偿前后严格守恒。 -/
theorem art263_waterfall_triple_conservation
    (reading : AdminCriminalExcessReading)
    (ledger : Art263LiabilityLedger)
    (res : Art263WaterfallResult)
    (hSettle : settleArt263Waterfall reading ledger = some res) :
    res.civilPaidFen + res.publicAggregatePaidFen + res.surplusAssetsFen = ledger.availableAssetsFen ∧
    res.civilPaidFen + res.civilShortfallFen = ledger.civilCompensationDueFen ∧
    res.publicAggregatePaidFen + res.publicShortfallFen = res.publicNetDueFen := by
  unfold settleArt263Waterfall at hSettle
  cases hNet : evalSameActNetPublicDueFen reading ledger.sameActPublic with
  | none =>
      rw [hNet] at hSettle
      cases hSettle
  | some sameActNet =>
      rw [hNet] at hSettle
      injection hSettle with hEq
      subst hEq
      simp only
      omega

/-- 第 263 条民事赔偿绝对优先定理（对两种折抵读法全称成立）：只要公法罚款/罚金获得哪怕 1 分钱受偿（或仍有剩余资产），民事赔偿责任必已 100% 足额清偿。 -/
theorem art263_strict_civil_priority
    (reading : AdminCriminalExcessReading)
    (ledger : Art263LiabilityLedger)
    (res : Art263WaterfallResult)
    (hSettle : settleArt263Waterfall reading ledger = some res)
    (hPublicOrSurplus : 0 < res.publicAggregatePaidFen + res.surplusAssetsFen) :
    res.civilShortfallFen = 0 ∧ res.civilPaidFen = ledger.civilCompensationDueFen := by
  unfold settleArt263Waterfall at hSettle
  cases hNet : evalSameActNetPublicDueFen reading ledger.sameActPublic with
  | none =>
      rw [hNet] at hSettle
      cases hSettle
  | some sameActNet =>
      rw [hNet] at hSettle
      injection hSettle with hEq
      subst hEq
      simp only at *
      omega

/-- 第 263 条财产不足清偿民事债务边界定理（对两种折抵读法全称成立）：当公司财产不超过民事赔偿额时，全部财产用于清偿民事赔偿，公法受偿额恒为 `0`。 -/
theorem art263_assets_within_civil_leaves_zero_for_public
    (reading : AdminCriminalExcessReading)
    (ledger : Art263LiabilityLedger)
    (res : Art263WaterfallResult)
    (hSettle : settleArt263Waterfall reading ledger = some res)
    (hInsolvent : ledger.availableAssetsFen ≤ ledger.civilCompensationDueFen) :
    res.civilPaidFen = ledger.availableAssetsFen ∧
    res.publicAggregatePaidFen = 0 ∧
    res.surplusAssetsFen = 0 := by
  unfold settleArt263Waterfall at hSettle
  cases hNet : evalSameActNetPublicDueFen reading ledger.sameActPublic with
  | none =>
      rw [hNet] at hSettle
      cases hSettle
  | some sameActNet =>
      rw [hNet] at hSettle
      injection hSettle with hEq
      subst hEq
      simp only
      omega

end CnLaw.Semantics.CompanyLegalLiability
