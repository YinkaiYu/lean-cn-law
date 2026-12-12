import Init

/-!
# CnLaw.Semantics.ArbitrationAwardSetAside — 《中华人民共和国仲裁法（2025 修订）》撤销仲裁裁决事由、三个月期限、两月审理期、重新仲裁与中止执行语义建模

## 版本、外部官本声明与重大新法变动说明

- **外部官本声明**：本模块依据《中华人民共和国仲裁法（2025 修订）》（中华人民共和国主席令第 54 号，2025 年 9 月 12 日修订，2026 年 3 月 1 日施行），经聚法现行有效版本核对（官本全文来源 `batch5_fulltexts/arbitration_law.txt`）；该法暂未收录于仓库 `corpus/`，待后续统一并入语料库后再回链至 `corpus/` 路径。
- **重大新法变动**：2025 修订版《仲裁法》将国内仲裁裁决撤销条号由旧法第五十八条至第六十一条、第六十四条调整为**第七十一条至第七十四条、第七十七条**，并将当事人申请撤销裁决的法定期限由旧法六个月**缩短为“自收到裁决书之日起三个月内”**（第七十二条）。本模块严格依据 2025 修订版第七十一条至第七十四条、第七十七条逐字建模，并在定理层显式刻画新法三个月（平年整日算术近似 90 日）与旧法六个月（180 日）在收到裁决书后第 91 日至第 180 日区间内的效力差异。
- **计量口径**：日期以自然数“日序号”表示；期间计算遵循始日不计入规则（`startDay < d ∧ d ≤ deadline`）。默认三个月按 90 日、两个月按 60 日计，系**平年整日算术近似**，实际大小月历差及法定休假日顺延可通过外置参数调节。缺失日期以 `Option Nat` 承载，`none` 不作推定，留待有权机关核定或者当事人另行主张后认定。

## 核验要点

1. **六项法定撤销事由之计数与公共利益撤销**（第七十一条）：当事人举证证明六项法定情形之一且经人民法院组成合议庭审查核实的，应当裁定撤销；人民法院认定该裁决违背公共利益的，应当裁定撤销。经证明六项事由编号 1 至 6 一一对应、任意情形下已核实项数与未核实项数之和恒等于 6；任一法定事由经合议庭核实或违背公共利益均导出裁定撤销，均不成立则裁定驳回申请。
2. **三个月申请撤销期限与新旧法对比**（第七十二条）：当事人申请撤销裁决的，应当自收到裁决书之日起三个月内提出。经证明收到当日不计入，次日至第 90 日（平年整日算术近似）有效，第 91 日即逾期；第 91 日至第 180 日在旧法六个月框架内原本未逾期，在 2025 修订版第七十二条下已属逾期；缺失日期时不作推定，留待有权机关核定或者当事人另行主张后认定。
3. **两个月审理期限**（第七十三条）：人民法院应当在受理撤销裁决申请之日起两个月内作出撤销裁决或者驳回申请的裁定。经证明受理当日不计入，第 60 日（平年整日算术近似）属审限内，第 61 日即超审限。
4. **重新仲裁通知与撤销程序状态转换**（第七十四条）：通知仲裁庭重新仲裁时裁定中止撤销程序；仲裁庭开始重新仲裁的裁定终结撤销程序；仲裁庭拒绝重新仲裁的裁定恢复撤销程序。
5. **申请撤销与执行程序联动**（第七十七条）：一方申请执行、另一方申请撤销时裁定中止执行；裁定撤销裁决的裁定终结执行；撤销申请被裁定驳回的裁定恢复执行。
6. **具体算例**：以第 100 日收到裁决书为例，第 190 日仍在三个月期内，第 191 日逾期；第 150 日有效，第 200 日按 2025 新法已逾期。受理日第 200 日的，第 260 日属审限内，第 261 日超审限；并逐项核验第七十一条、第七十四条、第七十七条全部情形与 `none` 分支。

## 建模边界

建模边界：本模块不建模第七十一条第一款六项撤销事由及违背公共利益的个案事实认定标准，不建模第七十六条不予执行裁定程序，亦不建模第八十三条涉外仲裁裁决撤销（四项程序事由及公共利益）——上述实体认定与涉外程序由审理法院另行核定。
-/

namespace CnLaw.Semantics.ArbitrationAwardSetAside

/-! ## 一、撤销仲裁裁决六项法定事由与公共利益（第七十一条） -/

/-- 第七十一条第一款六项法定撤销事由：
    - （一）“没有仲裁协议”
    - （二）“裁决的事项不属于仲裁协议的范围或者仲裁机构无权仲裁”
    - （三）“仲裁庭的组成或者仲裁的程序违反法定程序”
    - （四）“裁决所根据的证据是伪造的”
    - （五）“对方当事人隐瞒了足以影响公正裁决的证据”
    - （六）“仲裁员在仲裁该案时有索贿受贿、徇私舞弊、枉法裁决行为” -/
inductive SetAsideGround where
  | noArbitrationAgreement
  | outsideScopeOrNoAuthority
  | unlawfulTribunalOrProcedure
  | forgedEvidence
  | concealedMaterialEvidence
  | arbitratorMisconduct
  deriving DecidableEq, Repr

/-- 第七十一条第一款六项事由法定项号（1 至 6）。 -/
def groundItemNumber : SetAsideGround → Nat
  | .noArbitrationAgreement => 1
  | .outsideScopeOrNoAuthority => 2
  | .unlawfulTribunalOrProcedure => 3
  | .forgedEvidence => 4
  | .concealedMaterialEvidence => 5
  | .arbitratorMisconduct => 6

/-- 第七十一条第一款全部六项撤销事由列表。 -/
def allSetAsideGrounds : List SetAsideGround :=
  [ .noArbitrationAgreement
  , .outsideScopeOrNoAuthority
  , .unlawfulTribunalOrProcedure
  , .forgedEvidence
  , .concealedMaterialEvidence
  , .arbitratorMisconduct
  ]

/-- 经审查核实的六项事由状态画像（第七十一条第一款）。 -/
structure VerifiedGroundProfile where
  noArbitrationAgreement : Bool
  outsideScopeOrNoAuthority : Bool
  unlawfulTribunalOrProcedure : Bool
  forgedEvidence : Bool
  concealedMaterialEvidence : Bool
  arbitratorMisconduct : Bool
  deriving DecidableEq, Repr

/-- 无任何核实事由的空画像。 -/
def emptyGroundProfile : VerifiedGroundProfile :=
  { noArbitrationAgreement := false
  , outsideScopeOrNoAuthority := false
  , unlawfulTribunalOrProcedure := false
  , forgedEvidence := false
  , concealedMaterialEvidence := false
  , arbitratorMisconduct := false
  }

/-- 仅单项事由经核实的画像构造。 -/
def singleGroundProfile : SetAsideGround → VerifiedGroundProfile
  | .noArbitrationAgreement => { emptyGroundProfile with noArbitrationAgreement := true }
  | .outsideScopeOrNoAuthority => { emptyGroundProfile with outsideScopeOrNoAuthority := true }
  | .unlawfulTribunalOrProcedure => { emptyGroundProfile with unlawfulTribunalOrProcedure := true }
  | .forgedEvidence => { emptyGroundProfile with forgedEvidence := true }
  | .concealedMaterialEvidence => { emptyGroundProfile with concealedMaterialEvidence := true }
  | .arbitratorMisconduct => { emptyGroundProfile with arbitratorMisconduct := true }

/-- 两态标志转 0/1 辅助计数函数。 -/
def flagCount (b : Bool) : Nat := if b then 1 else 0

/-- 已核实法定撤销事由项数。 -/
def verifiedGroundCount (p : VerifiedGroundProfile) : Nat :=
  flagCount p.noArbitrationAgreement +
  flagCount p.outsideScopeOrNoAuthority +
  flagCount p.unlawfulTribunalOrProcedure +
  flagCount p.forgedEvidence +
  flagCount p.concealedMaterialEvidence +
  flagCount p.arbitratorMisconduct

/-- 未核实法定撤销事由项数。 -/
def unverifiedGroundCount (p : VerifiedGroundProfile) : Nat :=
  flagCount (!p.noArbitrationAgreement) +
  flagCount (!p.outsideScopeOrNoAuthority) +
  flagCount (!p.unlawfulTribunalOrProcedure) +
  flagCount (!p.forgedEvidence) +
  flagCount (!p.concealedMaterialEvidence) +
  flagCount (!p.arbitratorMisconduct)

/-- 是否存在任一经核实的第七十一条第一款事由。 -/
def hasVerifiedGround (p : VerifiedGroundProfile) : Bool :=
  p.noArbitrationAgreement || p.outsideScopeOrNoAuthority ||
  p.unlawfulTribunalOrProcedure || p.forgedEvidence ||
  p.concealedMaterialEvidence || p.arbitratorMisconduct

/-- 第七十一条撤销审查结果。 -/
inductive SetAsideMeritsDecision where
  | setAsideAward
  | rejectApplication
  | collegiatePanelRequired
  deriving DecidableEq, Repr

/-- 第七十一条撤销裁决核定函数：
    - 第二款：“人民法院经组成合议庭审查核实裁决有前款规定情形之一的，应当裁定撤销。”
    - 第三款：“人民法院认定该裁决违背公共利益的，应当裁定撤销。” -/
def evalSetAsideMerits (profile : VerifiedGroundProfile)
    (collegiatePanelFormed : Bool) (contraryToPublicInterest : Bool) : SetAsideMeritsDecision :=
  if contraryToPublicInterest then
    .setAsideAward
  else if !collegiatePanelFormed then
    .collegiatePanelRequired
  else if hasVerifiedGround profile then
    .setAsideAward
  else
    .rejectApplication

/-! ## 二、三个月申请撤销期限与两个月审理期限（第七十二条、第七十三条） -/

/-- 2025 修订版第七十二条三个月申请期限的平年整日算术近似（90 日）。 -/
def defaultThreeMonthSetAsideDays : Nat := 90

/-- 旧法六个月申请期限的平年整日算术近似（180 日，仅用于新旧法对比定理）。 -/
def legacySixMonthSetAsideDays : Nat := 180

/-- 第七十三条两个月审理期限的平年整日算术近似（60 日）。 -/
def defaultTwoMonthAdjudicationDays : Nat := 60

/-- 申请撤销期限输入参数（第七十二条）：“当事人申请撤销裁决的，应当自收到裁决书之日起三个月内提出。” -/
structure SetAsideWindowInput where
  /-- 当事人收到裁决书之日；缺失时为 `none`。 -/
  receiptDay : Option Nat
  /-- 当事人向中级人民法院提出撤销申请之日；缺失时为 `none`。 -/
  applicationDay : Option Nat
  /-- 三个月折算天数（默认 90 日，平年整日算术近似）。 -/
  windowDays : Nat := defaultThreeMonthSetAsideDays
  /-- 末日逢法定休假日顺延天数。 -/
  holidayExtensionDays : Nat := 0
  deriving DecidableEq, Repr

/-- 申请撤销期限核定结论。 -/
inductive SetAsideWindowStatus where
  | excludedStartOrPrior
  | timely
  | expired
  deriving DecidableEq, Repr

/-- 核定申请撤销裁决是否处于第七十二条三个月期限内。 -/
def evalSetAsideWindow (inp : SetAsideWindowInput) : Option SetAsideWindowStatus :=
  match inp.receiptDay, inp.applicationDay with
  | some rDay, some aDay =>
    if aDay ≤ rDay then
      some .excludedStartOrPrior
    else if aDay ≤ rDay + inp.windowDays + inp.holidayExtensionDays then
      some .timely
    else
      some .expired
  | _, _ => none

/-- 人民法院审理期限输入参数（第七十三条）：“人民法院应当在受理撤销裁决申请之日起两个月内作出撤销裁决或者驳回申请的裁定。” -/
structure AdjudicationPeriodInput where
  /-- 人民法院受理撤销裁决申请之日；缺失时为 `none`。 -/
  acceptanceDay : Option Nat
  /-- 人民法院作出撤销裁决或驳回申请裁定之日；缺失时为 `none`。 -/
  rulingDay : Option Nat
  /-- 两个月折算天数（默认 60 日，平年整日算术近似）。 -/
  adjudicationDays : Nat := defaultTwoMonthAdjudicationDays
  /-- 末日逢法定休假日顺延天数。 -/
  holidayExtensionDays : Nat := 0
  deriving DecidableEq, Repr

/-- 审理期限核定结论。 -/
inductive AdjudicationPeriodStatus where
  | excludedStartOrPrior
  | withinAdjudicationPeriod
  | overdueAdjudicationPeriod
  deriving DecidableEq, Repr

/-- 核定人民法院是否在第七十三条两个月内作出裁定。 -/
def evalAdjudicationPeriod (inp : AdjudicationPeriodInput) : Option AdjudicationPeriodStatus :=
  match inp.acceptanceDay, inp.rulingDay with
  | some accDay, some rDay =>
    if rDay ≤ accDay then
      some .excludedStartOrPrior
    else if rDay ≤ accDay + inp.adjudicationDays + inp.holidayExtensionDays then
      some .withinAdjudicationPeriod
    else
      some .overdueAdjudicationPeriod
  | _, _ => none

/-! ## 三、重新仲裁通知与中止执行联动（第七十四条、第七十七条） -/

/-- 第七十四条重新仲裁通知后的仲裁庭响应状态：
    “人民法院受理撤销裁决的申请后，认为可以由仲裁庭重新仲裁的，通知仲裁庭在一定期限内重新仲裁，并裁定中止撤销程序。仲裁庭开始重新仲裁的，人民法院应当裁定终结撤销程序。仲裁庭拒绝重新仲裁的，人民法院应当裁定恢复撤销程序。” -/
inductive ReArbitrationResponse where
  | notifiedPending
  | tribunalStartedReArbitration
  | tribunalRefusedReArbitration
  deriving DecidableEq, Repr

/-- 第七十四条撤销程序状态。 -/
inductive SetAsideProcedureAction where
  | suspendSetAside
  | terminateSetAside
  | resumeSetAside
  deriving DecidableEq, Repr

/-- 根据仲裁庭对重新仲裁通知的响应确定撤销程序处分（第七十四条）。 -/
def evalReArbitrationAction : ReArbitrationResponse → SetAsideProcedureAction
  | .notifiedPending => .suspendSetAside
  | .tribunalStartedReArbitration => .terminateSetAside
  | .tribunalRefusedReArbitration => .resumeSetAside

/-- 第七十七条申请撤销裁决的审理状态：
    “一方当事人申请执行裁决，另一方当事人申请撤销裁决的，人民法院应当裁定中止执行。”
    “人民法院裁定撤销裁决的，应当裁定终结执行。撤销裁决的申请被裁定驳回的，人民法院应当裁定恢复执行。” -/
inductive SetAsideOutcomeState where
  | pendingReview
  | awardSetAside
  | applicationRejected
  deriving DecidableEq, Repr

/-- 第七十七条执行程序联动处分。 -/
inductive EnforcementProcedureAction where
  | suspendEnforcement
  | terminateEnforcement
  | resumeEnforcement
  deriving DecidableEq, Repr

/-- 根据撤销裁决审理状态确定执行程序联动处分（第七十七条）。 -/
def evalEnforcementLinkage : SetAsideOutcomeState → EnforcementProcedureAction
  | .pendingReview => .suspendEnforcement
  | .awardSetAside => .terminateEnforcement
  | .applicationRejected => .resumeEnforcement

/-! ## 四、核心规范定理、恒等式定理、新旧法对比与具体算例 -/

/-- 第七十一条六项撤销事由总数守恒（具体核验）：总数恒为 6，法定项号覆盖 1 至 6。 -/
theorem art71_six_grounds_conserved :
    allSetAsideGrounds.length = 6 ∧
    allSetAsideGrounds.map groundItemNumber = [1, 2, 3, 4, 5, 6] := by
  decide

/-- 第七十一条六项事由项号单射性。 -/
theorem art71_ground_number_injective (a b : SetAsideGround)
    (h : groundItemNumber a = groundItemNumber b) : a = b := by
  cases a <;> cases b <;> simp [groundItemNumber] at h ⊢

/-- 第七十一条事由划分计数守恒定理：任意核实画像中，已核实项数与未核实项数之和恒等于 6。 -/
theorem art71_ground_partition_conserved (p : VerifiedGroundProfile) :
    verifiedGroundCount p + unverifiedGroundCount p = 6 := by
  cases p with
  | mk b1 b2 b3 b4 b5 b6 =>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- 第七十一条存在核实事由充要定理：`hasVerifiedGround p = true` 当且仅当 `verifiedGroundCount p > 0`。 -/
theorem art71_has_ground_iff_count_pos (p : VerifiedGroundProfile) :
    hasVerifiedGround p = true ↔ 0 < verifiedGroundCount p := by
  cases p with
  | mk b1 b2 b3 b4 b5 b6 =>
    cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- 第七十一条单项事由触发撤销定理：经组成合议庭审查核实六项法定事由中任一项的，应当裁定撤销。 -/
theorem art71_each_ground_triggers_set_aside (g : SetAsideGround) :
    evalSetAsideMerits (singleGroundProfile g) true false = .setAsideAward := by
  cases g <;> decide

/-- 第七十一条第三款公共利益撤销定理：认定裁决违背公共利益的，应当裁定撤销。 -/
theorem art71_public_interest_triggers_set_aside (p : VerifiedGroundProfile) (panel : Bool) :
    evalSetAsideMerits p panel true = .setAsideAward := by
  simp [evalSetAsideMerits]

/-- 第七十一条无事由且不违背公共利益驳回定理：经合议庭审查六项事由均不成立且不违背公共利益的，裁定驳回申请。 -/
theorem art71_no_ground_rejects :
    evalSetAsideMerits emptyGroundProfile true false = .rejectApplication := by
  decide

/-- 第七十二条缺失日期不作静默归零定理：收到日或申请日为 `none` 时返回 `none`。 -/
theorem art72_missing_dates_returns_none (inp : SetAsideWindowInput)
    (h : inp.receiptDay = none ∨ inp.applicationDay = none) :
    evalSetAsideWindow inp = none := by
  cases h with
  | inl h1 => simp [evalSetAsideWindow, h1]
  | inr h2 => cases hr : inp.receiptDay <;> simp [evalSetAsideWindow, hr, h2]

/-- 第七十二条始日不计入定理：收到裁决书当日不计入三个月申请期内。 -/
theorem art72_start_day_excluded (rDay ext : Nat) :
    evalSetAsideWindow
      { receiptDay := some rDay, applicationDay := some rDay
      , windowDays := defaultThreeMonthSetAsideDays, holidayExtensionDays := ext } =
      some .excludedStartOrPrior := by
  simp [evalSetAsideWindow]

/-- 第七十二条次日起算定理：收到裁决书次日提出申请属有效期内。 -/
theorem art72_next_day_timely (rDay ext : Nat) :
    evalSetAsideWindow
      { receiptDay := some rDay, applicationDay := some (rDay + 1)
      , windowDays := defaultThreeMonthSetAsideDays, holidayExtensionDays := ext } =
      some .timely := by
  have h1 : ¬(rDay + 1 ≤ rDay) := by omega
  have h2 : rDay + 1 ≤ rDay + defaultThreeMonthSetAsideDays + ext := by
    simp [defaultThreeMonthSetAsideDays]; omega
  simp [evalSetAsideWindow, h1, h2]

/-- 第七十二条三个月届满当日有效与次日逾期定理：无顺延时第 90 日有效、第 91 日逾期。 -/
theorem art72_deadline_and_after (rDay : Nat) :
    let mk (a : Nat) : SetAsideWindowInput :=
      { receiptDay := some rDay, applicationDay := some a
      , windowDays := defaultThreeMonthSetAsideDays, holidayExtensionDays := 0 }
    evalSetAsideWindow (mk (rDay + 90)) = some .timely ∧
    evalSetAsideWindow (mk (rDay + 91)) = some .expired := by
  simp [evalSetAsideWindow, defaultThreeMonthSetAsideDays]

/-- 2025 修订版第七十二条期限缩短对比定理：在收到裁决书后第 91 日至第 180 日区间内（无顺延），按旧法六个月框架原属期内，按 2025 修订版三个月规定已属逾期。 -/
theorem art72_shortened_from_legacy_six_months (rDay aDay : Nat)
    (hlo : rDay + 91 ≤ aDay) (hhi : aDay ≤ rDay + 180) :
    evalSetAsideWindow
      { receiptDay := some rDay, applicationDay := some aDay
      , windowDays := defaultThreeMonthSetAsideDays, holidayExtensionDays := 0 } = some .expired ∧
    evalSetAsideWindow
      { receiptDay := some rDay, applicationDay := some aDay
      , windowDays := legacySixMonthSetAsideDays, holidayExtensionDays := 0 } = some .timely := by
  have hnotle : ¬(aDay ≤ rDay) := by omega
  have hexp : rDay + defaultThreeMonthSetAsideDays < aDay := by
    simp [defaultThreeMonthSetAsideDays]; omega
  have hleg : aDay ≤ rDay + legacySixMonthSetAsideDays := by
    simp [legacySixMonthSetAsideDays]; omega
  simp [evalSetAsideWindow, hnotle, hexp, hleg]

/-- 第七十三条两个月审理期限起止及缺失日期定理：缺失日期返回 `none`；受理当日不计入，第 60 日在审限内，第 61 日超审限。 -/
theorem art73_adjudication_deadline_rules (accDay : Nat) :
    let mk (r : Option Nat) : AdjudicationPeriodInput :=
      { acceptanceDay := some accDay, rulingDay := r
      , adjudicationDays := defaultTwoMonthAdjudicationDays, holidayExtensionDays := 0 }
    evalAdjudicationPeriod (mk none) = none ∧
    evalAdjudicationPeriod (mk (some accDay)) = some .excludedStartOrPrior ∧
    evalAdjudicationPeriod (mk (some (accDay + 60))) = some .withinAdjudicationPeriod ∧
    evalAdjudicationPeriod (mk (some (accDay + 61))) = some .overdueAdjudicationPeriod := by
  simp [evalAdjudicationPeriod, defaultTwoMonthAdjudicationDays]

/-- 第七十四条重新仲裁与撤销程序三态转换定理。 -/
theorem art74_rearbitration_state_transitions :
    evalReArbitrationAction .notifiedPending = .suspendSetAside ∧
    evalReArbitrationAction .tribunalStartedReArbitration = .terminateSetAside ∧
    evalReArbitrationAction .tribunalRefusedReArbitration = .resumeSetAside := by
  decide

/-- 第七十七条申请撤销与执行程序三态联动定理。 -/
theorem art77_enforcement_state_transitions :
    evalEnforcementLinkage .pendingReview = .suspendEnforcement ∧
    evalEnforcementLinkage .awardSetAside = .terminateEnforcement ∧
    evalEnforcementLinkage .applicationRejected = .resumeEnforcement := by
  decide

/-- 具体算例一（第七十一条、第七十二条）：第 100 日收到裁决书时，三个月起止日、新旧法差异日（第 200 日）以及实体撤销/驳回与缺失日期核验。 -/
theorem art71_art72_concrete :
    let win (a : Option Nat) : SetAsideWindowInput :=
      { receiptDay := some 100, applicationDay := a
      , windowDays := 90, holidayExtensionDays := 0 }
    evalSetAsideWindow (win (some 100)) = some .excludedStartOrPrior ∧
    evalSetAsideWindow (win (some 101)) = some .timely ∧
    evalSetAsideWindow (win (some 190)) = some .timely ∧
    evalSetAsideWindow (win (some 191)) = some .expired ∧
    evalSetAsideWindow (win (some 200)) = some .expired ∧
    evalSetAsideWindow (win none) = none ∧
    evalSetAsideMerits (singleGroundProfile .noArbitrationAgreement) true false = .setAsideAward ∧
    evalSetAsideMerits emptyGroundProfile true true = .setAsideAward ∧
    evalSetAsideMerits emptyGroundProfile true false = .rejectApplication ∧
    evalSetAsideMerits (singleGroundProfile .forgedEvidence) false false = .collegiatePanelRequired := by
  decide

/-- 具体算例二（第七十三条、第七十四条、第七十七条）：第 200 日受理时两个月审限起止、重新仲裁及执行联动核验。 -/
theorem art73_art74_art77_concrete :
    let adj (r : Option Nat) : AdjudicationPeriodInput :=
      { acceptanceDay := some 200, rulingDay := r
      , adjudicationDays := 60, holidayExtensionDays := 0 }
    evalAdjudicationPeriod (adj (some 200)) = some .excludedStartOrPrior ∧
    evalAdjudicationPeriod (adj (some 201)) = some .withinAdjudicationPeriod ∧
    evalAdjudicationPeriod (adj (some 260)) = some .withinAdjudicationPeriod ∧
    evalAdjudicationPeriod (adj (some 261)) = some .overdueAdjudicationPeriod ∧
    evalAdjudicationPeriod (adj none) = none ∧
    evalReArbitrationAction .notifiedPending = .suspendSetAside ∧
    evalEnforcementLinkage .pendingReview = .suspendEnforcement := by
  decide

/-- Main.lean 演示输出入口：展示 2025 修订版仲裁法三个月撤销期、两个月审限与中止执行算例。 -/
def demoOutput : IO Unit := do
  let w190 : SetAsideWindowInput := { receiptDay := some 100, applicationDay := some 190 }
  let w191 : SetAsideWindowInput := { receiptDay := some 100, applicationDay := some 191 }
  let a260 : AdjudicationPeriodInput := { acceptanceDay := some 200, rulingDay := some 260 }
  IO.println ""
  IO.println "《中华人民共和国仲裁法（2025修订）》第71-74、77条撤销仲裁裁决"
  IO.println s!"    - 第71条法定撤销事由项数: {allSetAsideGrounds.length}"
  IO.println s!"    - 第100日收到裁决书、第190日/第191日申请(三个月期): {repr (evalSetAsideWindow w190)} / {repr (evalSetAsideWindow w191)}"
  IO.println s!"    - 第200日受理、第260日裁定(两个月审限): {repr (evalAdjudicationPeriod a260)}"
  IO.println s!"    - 第77条审查期间执行程序状态: {repr (evalEnforcementLinkage .pendingReview)}"

end CnLaw.Semantics.ArbitrationAwardSetAside
