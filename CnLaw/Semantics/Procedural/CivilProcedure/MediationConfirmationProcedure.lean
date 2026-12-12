import Init

/-!
# CnLaw.Semantics.MediationConfirmationProcedure — 《民事诉讼法》调解协议司法确认申请期间、管辖路由与裁定救济语义建模

版本与口径：本模块依据外部官本《中华人民共和国民事诉讼法（2023 修正）》（中华人民共和国主席令第 11 号，2023 年 9 月 1 日通过，2024 年 1 月 1 日起施行，经聚法现行有效版本核对，暂未收录于仓库 `corpus/`，核对底本为 `batch5_fulltexts/civil_procedure_law.txt`）第二百零五条、第二百零六条（并参照第八十五条期间起算口径），对调解协议司法确认三十日申请期间、双方共同申请要件、管辖法院路由以及裁定有效后的强制执行与裁定驳回后的变更协议/另行起诉路径进行 Lean 4 正面核验。汉字条号在本模块注释中以阿拉伯数字第 205–206 条简称指代。

计量口径：本模块不涉货币金额；日期以日序号自然数表示，调解协议生效之日与提出司法确认申请之日均以 `Option Nat` 承载（`none` 表示尚未生效、尚未提出或未核定，不作推定）。三十日申请期间按第 85 条“期间开始的时和日，不计算在期间内”及 `CivilTimeLimits.lean` 口径，自调解协议生效次日起计至第 30 日闭区间（`effectiveDay < applicationDay ∧ applicationDay ≤ effectiveDay + 30`）。

1. **三类调解来源与管辖法院路由**（第 205 条）：“经依法设立的调解组织调解达成调解协议，申请司法确认的，由双方当事人自调解协议生效之日起三十日内，共同向下列人民法院提出：”“人民法院邀请调解组织开展先行调解的，向作出邀请的人民法院提出；”“调解组织自行开展调解的，向当事人住所地、标的物所在地、调解组织所在地的基层人民法院提出；调解协议所涉纠纷应当由中级人民法院管辖的，向相应的中级人民法院提出。”以 `MediationOrigin` 与 `CompetentCourt` 建立三类情形一一对应映射，证明总数恒为 3 且管辖路由单射互斥（`art205_three_origins_conserved`、`art205_route_competent_court_injective`）。

2. **三十日申请期间次日起算与首尾四点核验**（第 205 条、第 85 条）：经证明，申请期间长度恒为 30 日（`art205_window_length_is_30`），起算当日（生效当日）不计入期间、生效次日计入期间、第 30 日仍在期间内、第 31 日超出期间（`art205_start_day_excluded`、`art205_next_day_included`、`art205_day_30_included`、`art205_day_31_excluded`）。

3. **司法确认申请受理要件与缺失保留**（第 205 条）：经证明，调解协议生效日或申请日为 `none` 时，不作推定，留待有权机关核定或者当事人另行主张后认定（`art205_missing_effective_day_returns_none`、`art205_missing_application_day_returns_none`）；非双方共同申请（单方申请）或向无管辖权法院提出的均不予受理（`art205_unilateral_application_rejected`、`art205_wrong_court_rejected`）；同时满足依法设立调解组织、双方共同申请、三十日期间内且管辖正确时具备受理要件（`art205_all_requirements_admissible`）。

4. **审查裁定有效与驳回申请后的法定救济路径**（第 206 条）：“人民法院受理申请后，经审查，符合法律规定的，裁定调解协议有效，一方当事人拒绝履行或者未全部履行的，对方当事人可以向人民法院申请执行；不符合法律规定的，裁定驳回申请，当事人可以通过调解方式变更原调解协议或者达成新的调解协议，也可以向人民法院提起诉讼。”经证明：裁定有效且一方拒绝履行或未全部履行时，对方可申请强制执行（`art206_valid_refused_or_partial_allows_enforcement`）；已全部履行则无需申请执行（`art206_valid_fully_performed_no_enforcement`）；履行情况未核定（`none`）时，不作推定，留待有权机关核定或者当事人另行主张后认定（`art206_valid_missing_performance_returns_none`）；裁定驳回申请时，当事人可通过调解变更原协议、达成新协议或提起诉讼（`art206_dismissed_grants_remediation_or_lawsuit`）。

5. **具体算例**（第 205–206 条）：以调解协议于第 100 日生效为例，第 100 日（起算当日）不计入，第 101 日与第 130 日在三十日期间内符合受理要件，第 131 日逾期一日即超出期间；同时核验单方申请驳回、管辖错位驳回与 `none` 情形（`art205_window_and_jurisdiction_concrete`），以及第 206 条裁定有效后拒绝履行、未全部履行、全部履行与 `none` 四态和裁定驳回后救济路径（`art206_ruling_and_remedies_concrete`）。

建模边界：不建模调解协议实质合法性与自愿性事实审查；不建模「依法设立的调解组织」资质认定、管辖权异议程序、调解协议生效当日即时递交的实务宽限以及期间届满最后一日遇法定休假日之顺延（个案适用的末日调整须另行核定），上述裁量事实由审理者认定。与仓库既有 `CnLaw/Semantics/Procedural/CivilProcedure/` 下各模块条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.MediationConfirmationProcedure

/-! ## 一、调解来源、管辖法院与申请受理类型（第 205 条） -/

/-- 第 205 条：司法确认申请法定期间为三十日。 -/
def confirmationWindowDays : Nat := 30

/-- 第 205 条：三类调解来源与级别管辖情形。 -/
inductive MediationOrigin where
  | courtInvitedPreLitigation
  | organizationSelfInitiatedBasic
  | organizationSelfInitiatedIntermediate
  deriving Repr, DecidableEq

/-- 第 205 条：对应的三类有管辖权人民法院。 -/
inductive CompetentCourt where
  | invitingCourt
  | localBasicCourt
  | correspondingIntermediateCourt
  deriving Repr, DecidableEq

/-- 三类调解来源编号（1 至 3）。 -/
def mediationOriginNumber : MediationOrigin → Nat
  | .courtInvitedPreLitigation => 1
  | .organizationSelfInitiatedBasic => 2
  | .organizationSelfInitiatedIntermediate => 3

/-- 三类调解来源全集。 -/
def allMediationOrigins : List MediationOrigin :=
  [ .courtInvitedPreLitigation
  , .organizationSelfInitiatedBasic
  , .organizationSelfInitiatedIntermediate ]

/-- 第 205 条第（一）（二）项：依调解来源与纠纷级别管辖路由至法定管辖法院。 -/
def routeCompetentCourt : MediationOrigin → CompetentCourt
  | .courtInvitedPreLitigation => .invitingCourt
  | .organizationSelfInitiatedBasic => .localBasicCourt
  | .organizationSelfInitiatedIntermediate => .correspondingIntermediateCourt

/-- 第 205 条：司法确认申请期间届满日（次日起算第 30 日）。 -/
def confirmationDeadlineDay (effectiveDay : Nat) : Nat :=
  effectiveDay + confirmationWindowDays

/-- 第 205 条结合第 85 条：“自调解协议生效之日起三十日内”且“期间开始的时和日，不计算在期间内”。 -/
def withinConfirmationWindow (effectiveDay applicationDay : Nat) : Bool :=
  decide (effectiveDay < applicationDay ∧ applicationDay ≤ effectiveDay + confirmationWindowDays)

/-- 第 205 条：司法确认申请形式受理核验输入。 -/
structure ConfirmationApplicationInput where
  lawfullyEstablishedOrg : Bool
  jointApplicationByBothParties : Bool
  agreementEffectiveDay : Option Nat
  applicationDay : Option Nat
  origin : MediationOrigin
  filedCourt : CompetentCourt
  deriving Repr, DecidableEq

/-- 第 205 条：司法确认申请受理核验结果。 -/
inductive ApplicationAdmissibility where
  | admissible
  | rejectedUnlawfulOrg
  | rejectedUnilateralApplication
  | rejectedOutsideWindow
  | rejectedWrongCourt (expected : CompetentCourt)
  deriving Repr, DecidableEq

/-- 第 205 条：核验司法确认申请是否满足组织资质、双方共同申请、三十日期间及管辖要件；关键日期缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalApplicationAdmissibility (inp : ConfirmationApplicationInput) :
    Option ApplicationAdmissibility :=
  match inp.agreementEffectiveDay, inp.applicationDay with
  | some effDay, some appDay =>
    if !inp.lawfullyEstablishedOrg then
      some .rejectedUnlawfulOrg
    else if !inp.jointApplicationByBothParties then
      some .rejectedUnilateralApplication
    else if !withinConfirmationWindow effDay appDay then
      some .rejectedOutsideWindow
    else
      let expected := routeCompetentCourt inp.origin
      if inp.filedCourt == expected then
        some .admissible
      else
        some (.rejectedWrongCourt expected)
  | _, _ => none

/-! ## 二、审查裁定与裁定后救济路径（第 206 条） -/

/-- 第 206 条：法院审查后的两类裁定结果。 -/
inductive ReviewRuling where
  | rulingValid
  | rulingDismissed
  deriving Repr, DecidableEq

/-- 第 206 条：调解协议经裁定有效后的履行状态。 -/
inductive PerformanceStatus where
  | fullyPerformed
  | refusedToPerform
  | partiallyPerformed
  deriving Repr, DecidableEq

/-- 第 206 条：裁定作出后当事人的法定救济路径。 -/
inductive PostRulingRemedy where
  | noEnforcementNeeded
  | canApplyEnforcement
  | canModifyOrNewMediationOrSue
  deriving Repr, DecidableEq

/-- 第 206 条：符合法律规定的裁定有效，不符合法律规定的裁定驳回申请。 -/
def evalCourtReview (conformsToLaw : Bool) : ReviewRuling :=
  if conformsToLaw then .rulingValid else .rulingDismissed

/-- 第 206 条：依审查裁定与履行状态确定救济路径；裁定有效但履行状态未核定时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalPostRulingRemedy (ruling : ReviewRuling) (perf : Option PerformanceStatus) :
    Option PostRulingRemedy :=
  match ruling with
  | .rulingDismissed => some .canModifyOrNewMediationOrSue
  | .rulingValid =>
    match perf with
    | none => none
    | some .fullyPerformed => some .noEnforcementNeeded
    | some .refusedToPerform => some .canApplyEnforcement
    | some .partiallyPerformed => some .canApplyEnforcement

/-! ## 三、来源计数定理、期间规则、救济定理与具体算例（第 205–206 条） -/

/-- 来源计数算例（第 205 条）：三类调解来源总数为 3 且编号严格对应 1 至 3。 -/
theorem art205_three_origins_conserved :
    allMediationOrigins.length = 3 ∧
    allMediationOrigins.map mediationOriginNumber = [1, 2, 3] := by
  decide

/-- 互斥定理（第 205 条）：三类调解来源与三类管辖法院一一对应，路由函数单射互斥。 -/
theorem art205_route_competent_court_injective (o1 o2 : MediationOrigin)
    (h : routeCompetentCourt o1 = routeCompetentCourt o2) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [routeCompetentCourt] at h <;> rfl

/-- 期间长度定理（第 205 条）：司法确认申请期间届满日与生效日恒相隔 30 日。 -/
theorem art205_window_length_is_30 (eff : Nat) :
    confirmationDeadlineDay eff - eff = 30 := by
  simp [confirmationDeadlineDay, confirmationWindowDays]

/-- 期间起算定理（第 205 条、第 85 条）：调解协议生效当日不计入三十日申请期间。 -/
theorem art205_start_day_excluded (eff : Nat) :
    withinConfirmationWindow eff eff = false := by
  simp [withinConfirmationWindow, confirmationWindowDays]

/-- 期间起算定理（第 205 条、第 85 条）：调解协议生效次日在三十日申请期间内。 -/
theorem art205_next_day_included (eff : Nat) :
    withinConfirmationWindow eff (eff + 1) = true := by
  simp [withinConfirmationWindow, confirmationWindowDays]

/-- 期间届满定理（第 205 条）：调解协议生效后第 30 日仍在申请期间内。 -/
theorem art205_day_30_included (eff : Nat) :
    withinConfirmationWindow eff (eff + 30) = true := by
  simp [withinConfirmationWindow, confirmationWindowDays]

/-- 期间届满定理（第 205 条）：调解协议生效后第 31 日超出三十日申请期间。 -/
theorem art205_day_31_excluded (eff : Nat) :
    withinConfirmationWindow eff (eff + 31) = false := by
  simp [withinConfirmationWindow, confirmationWindowDays]

/-- 缺失保留定理（第 205 条）：调解协议生效日缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art205_missing_effective_day_returns_none (inp : ConfirmationApplicationInput)
    (h : inp.agreementEffectiveDay = none) :
    evalApplicationAdmissibility inp = none := by
  simp [evalApplicationAdmissibility, h]

/-- 缺失保留定理（第 205 条）：提出申请日缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art205_missing_application_day_returns_none (inp : ConfirmationApplicationInput)
    (h : inp.applicationDay = none) :
    evalApplicationAdmissibility inp = none := by
  cases he : inp.agreementEffectiveDay <;> simp [evalApplicationAdmissibility, he, h]

/-- 规则定理（第 205 条）：依法设立的调解组织达成协议但非由双方当事人共同申请的，不予受理。 -/
theorem art205_unilateral_application_rejected (inp : ConfirmationApplicationInput)
    (eff app : Nat)
    (he : inp.agreementEffectiveDay = some eff) (ha : inp.applicationDay = some app)
    (horg : inp.lawfullyEstablishedOrg = true)
    (hjoint : inp.jointApplicationByBothParties = false) :
    evalApplicationAdmissibility inp = some .rejectedUnilateralApplication := by
  simp [evalApplicationAdmissibility, he, ha, horg, hjoint]

/-- 规则定理（第 205 条）：其余要件具备但未向法定管辖法院提出的，提示应管辖法院并驳回。 -/
theorem art205_wrong_court_rejected (inp : ConfirmationApplicationInput) (eff app : Nat)
    (he : inp.agreementEffectiveDay = some eff) (ha : inp.applicationDay = some app)
    (horg : inp.lawfullyEstablishedOrg = true)
    (hjoint : inp.jointApplicationByBothParties = true)
    (hwin : withinConfirmationWindow eff app = true)
    (hwrong : inp.filedCourt ≠ routeCompetentCourt inp.origin) :
    evalApplicationAdmissibility inp = some (.rejectedWrongCourt (routeCompetentCourt inp.origin)) := by
  have hbeq : (inp.filedCourt == routeCompetentCourt inp.origin) = false :=
    beq_false_of_ne hwrong
  simp [evalApplicationAdmissibility, he, ha, horg, hjoint, hwin, hbeq]

/-- 规则定理（第 205 条）：同时满足组织资质、双方共同申请、三十日期间内且管辖正确的，符合受理要件。 -/
theorem art205_all_requirements_admissible (inp : ConfirmationApplicationInput) (eff app : Nat)
    (he : inp.agreementEffectiveDay = some eff) (ha : inp.applicationDay = some app)
    (horg : inp.lawfullyEstablishedOrg = true)
    (hjoint : inp.jointApplicationByBothParties = true)
    (hwin : withinConfirmationWindow eff app = true)
    (hcourt : inp.filedCourt = routeCompetentCourt inp.origin) :
    evalApplicationAdmissibility inp = some .admissible := by
  simp [evalApplicationAdmissibility, he, ha, horg, hjoint, hwin, hcourt]

/-- 规则定理（第 206 条）：裁定调解协议有效后，一方拒绝履行或者未全部履行的，对方可以申请强制执行。 -/
theorem art206_valid_refused_or_partial_allows_enforcement (perf : PerformanceStatus)
    (h : perf = .refusedToPerform ∨ perf = .partiallyPerformed) :
    evalPostRulingRemedy .rulingValid (some perf) = some .canApplyEnforcement := by
  rcases h with rfl | rfl <;> rfl

/-- 规则定理（第 206 条）：裁定调解协议有效且已全部履行的，无需申请强制执行。 -/
theorem art206_valid_fully_performed_no_enforcement :
    evalPostRulingRemedy .rulingValid (some .fullyPerformed) = some .noEnforcementNeeded := by
  rfl

/-- 缺失保留定理（第 206 条）：裁定有效但履行情况未核定（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art206_valid_missing_performance_returns_none :
    evalPostRulingRemedy .rulingValid none = none := by
  rfl

/-- 规则定理（第 206 条）：裁定驳回申请的，当事人可通过调解变更原协议、达成新协议或向人民法院提起诉讼。 -/
theorem art206_dismissed_grants_remediation_or_lawsuit (perf : Option PerformanceStatus) :
    evalPostRulingRemedy .rulingDismissed perf = some .canModifyOrNewMediationOrSue := by
  rfl

/-- 具体算例（第 205 条）：第 100 日生效协议之第 100/101/130/131 日四时点、单方申请、管辖错位与 `none` 分支核验。 -/
theorem art205_window_and_jurisdiction_concrete :
    let validApp : ConfirmationApplicationInput :=
      { lawfullyEstablishedOrg := true, jointApplicationByBothParties := true
      , agreementEffectiveDay := some 100, applicationDay := some 101
      , origin := .courtInvitedPreLitigation, filedCourt := .invitingCourt }
    evalApplicationAdmissibility { validApp with applicationDay := some 100 } = some .rejectedOutsideWindow ∧
    evalApplicationAdmissibility validApp = some .admissible ∧
    evalApplicationAdmissibility { validApp with applicationDay := some 130 } = some .admissible ∧
    evalApplicationAdmissibility { validApp with applicationDay := some 131 } = some .rejectedOutsideWindow ∧
    evalApplicationAdmissibility { validApp with jointApplicationByBothParties := false } = some .rejectedUnilateralApplication ∧
    evalApplicationAdmissibility { validApp with filedCourt := .localBasicCourt } = some (.rejectedWrongCourt .invitingCourt) ∧
    evalApplicationAdmissibility { validApp with origin := .organizationSelfInitiatedIntermediate, filedCourt := .correspondingIntermediateCourt } = some .admissible ∧
    evalApplicationAdmissibility { validApp with agreementEffectiveDay := none } = none := by
  decide

/-- 具体算例（第 206 条）：裁定有效与裁定驳回下的强制执行、无需执行、履行未核定及变更/起诉救济核验。 -/
theorem art206_ruling_and_remedies_concrete :
    evalCourtReview true = .rulingValid ∧
    evalCourtReview false = .rulingDismissed ∧
    evalPostRulingRemedy (evalCourtReview true) (some .refusedToPerform) = some .canApplyEnforcement ∧
    evalPostRulingRemedy (evalCourtReview true) (some .partiallyPerformed) = some .canApplyEnforcement ∧
    evalPostRulingRemedy (evalCourtReview true) (some .fullyPerformed) = some .noEnforcementNeeded ∧
    evalPostRulingRemedy (evalCourtReview true) none = none ∧
    evalPostRulingRemedy (evalCourtReview false) none = some .canModifyOrNewMediationOrSue := by
  decide

/-- Main.lean 演示输出入口：展示第 205–206 条司法确认三十日申请期间与裁定救济算例。 -/
def demoOutput : IO Unit := do
  let appDay130 : ConfirmationApplicationInput :=
    { lawfullyEstablishedOrg := true, jointApplicationByBothParties := true
    , agreementEffectiveDay := some 100, applicationDay := some 130
    , origin := .courtInvitedPreLitigation, filedCourt := .invitingCourt }
  IO.println ""
  IO.println "《民事诉讼法（2023修正）》第205-206条调解协议司法确认程序"
  IO.println s!"    - 第100日生效、第130日共同申请: {repr (evalApplicationAdmissibility appDay130)}"
  IO.println s!"    - 第100日生效、第131日逾期申请: {repr (evalApplicationAdmissibility { appDay130 with applicationDay := some 131 })}"
  IO.println s!"    - 裁定有效且一方拒绝履行: {repr (evalPostRulingRemedy .rulingValid (some .refusedToPerform))}"
  IO.println s!"    - 裁定驳回申请后救济: {repr (evalPostRulingRemedy .rulingDismissed none)}"

end CnLaw.Semantics.MediationConfirmationProcedure
