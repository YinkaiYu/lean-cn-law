import Init

/-!
# CnLaw.Semantics.CivilRetrialWindow — 《中华人民共和国民事诉讼法》申请再审六个月期限、调解书再审、离婚禁止再审及三个月审查期限语义建模

## 版本、外部官本声明与条号勘误

- **外部官本声明**：本模块依据《中华人民共和国民事诉讼法（2023 修正）》（中华人民共和国主席令第 11 号，2023 年 9 月 1 日修正，2024 年 1 月 1 日施行），经聚法现行有效版本核对（官本全文来源 `batch5_fulltexts/civil_procedure_law.txt`）；该法暂未收录于仓库 `corpus/`，待后续统一并入语料库后再回链至 `corpus/` 路径。
- **重要条号勘误**：第五批原选题清单将申请再审六个月期限标注为第二百一十二条；经核对 2023 修正版官本原文，**第二百一十二条实为调解书申请再审**，**申请再审六个月期限位于第二百一十六条**。本模块以**第二百一十六条**为主，兼及**第二百一十二条**（调解书再审要件）、**第二百一十三条**（解除婚姻关系的判决、调解书不得申请再审）与**第二百一十五条**（人民法院三个月审查期限及院长批准延长）。
- **计量口径**：日期以自然数“日序号”表示；期间计算遵循第八十五条第二款始日不计入规则（`startDay < d ∧ d ≤ deadline`）。默认 6 个月按 180 日、3 个月按 90 日计，系**平年整日算术近似**，实际大小月历差及法定休假日顺延均可通过外置参数调节。缺失日期以 `Option Nat` 承载，`none` 不作推定。

## 核验要点

1. **申请再审六个月期限与双起算点**（第二百一十六条）：当事人申请再审，应当在判决、裁定发生法律效力后六个月内提出；有第二百一十一条第一项（新的证据）、第三项（主要证据伪造）、第十二项（据以作出原裁判的法律文书被撤销或变更）、第十三项（审判人员贪污受贿、徇私舞弊、枉法裁判）规定情形的，自知道或者应当知道之日起六个月内提出。经证明四类特殊事由项号覆盖 `[1, 3, 12, 13]` 且彼此互斥；一般事由以生效日起算，四类特殊事由以知道或者应当知道之日起算，起算当日不计入，次日起至届满当日有效，届满次日逾期，缺失必要日期不作推定，留待有权机关核定或者当事人另行主张后认定。
2. **解除婚姻关系判决与调解书绝对禁止申请再审**（第二百一十三条）：当事人对已经发生法律效力的解除婚姻关系的判决、调解书，不得申请再审。经证明无论是否在六个月内或存在何种事由，解除婚姻关系裁判一律判定为禁止申请再审。
3. **调解书申请再审前置要件**（第二百一十二条）：当事人对已经发生法律效力的调解书，提出证据证明调解违反自愿原则或者调解协议的内容违反法律的，可以申请再审。经证明调解书既未违反自愿原则、内容亦未违反法律时，不符合再审申请要件。
4. **人民法院三个月审查期限与院长批准延长**（第二百一十五条）：人民法院应当自收到再审申请书之日起三个月内审查，有特殊情况需要延长的，由本院院长批准。经证明审查起算日不计入，第 90 日（平年整日算术近似）仍属期内、第 91 日无批准即逾期，经本院院长批准延长后按批准天数顺延。
5. **具体算例**：以生效日第 100 日的一般判决为例，第 100 日不计入、第 101 日与第 280 日有效、第 281 日逾期；若属第 211 条第 1 项新证据且第 500 日方才知悉，则第 680 日提出仍有效、第 681 日逾期；解除婚姻关系判决在第 120 日提出亦被禁止；审查收案日第 200 日时，第 290 日有效、第 291 日无批准逾期、经院长批准延长 30 日后第 320 日有效。

## 建模边界

建模边界：本模块不建模第二百一十一条各项再审事由的实体成立与否、第二百一十四条五日发送副本与十五日提交书面意见程序，亦不建模第二百一十条与第二百一十五条第二款关于申请再审管辖法院层级的选择规则——上述实体与管辖事实由审理法院认定。
-/

namespace CnLaw.Semantics.CivilRetrialWindow

/-! ## 一、裁判文书类型与第二百一十六条四类特殊起算事由 -/

/-- 生效法律文书类型（第二百一十二条、第二百一十三条、第二百一十六条）。 -/
inductive EffectiveInstrumentKind where
  | judgmentOrRuling
  | mediationStatement
  | divorceJudgmentOrMediation
  deriving DecidableEq, Repr

/-- 第二百一十六条规定的自知道或者应当知道之日起算六个月的四类特殊再审事由（对应第二百一十一条第一项、第三项、第十二项、第十三项）。 -/
inductive SpecialKnowledgeGround where
  | art211Item1NewEvidence
  | art211Item3ForgedEvidence
  | art211Item12PredicateRevoked
  | art211Item13JudicialMisconduct
  deriving DecidableEq, Repr

/-- 四类特殊再审事由在第二百一十一条中的法定项号。 -/
def specialGroundItemNumber : SpecialKnowledgeGround → Nat
  | .art211Item1NewEvidence => 1
  | .art211Item3ForgedEvidence => 3
  | .art211Item12PredicateRevoked => 12
  | .art211Item13JudicialMisconduct => 13

/-- 第二百一十六条全部四类特殊事由列表。 -/
def allSpecialKnowledgeGrounds : List SpecialKnowledgeGround :=
  [ .art211Item1NewEvidence
  , .art211Item3ForgedEvidence
  , .art211Item12PredicateRevoked
  , .art211Item13JudicialMisconduct
  ]

/-- 默认六个月期限的平年整日算术近似天数（180 日）。 -/
def defaultSixMonthDays : Nat := 180

/-- 默认三个月审查期限的平年整日算术近似天数（90 日）。 -/
def defaultThreeMonthDays : Nat := 90

/-! ## 二、申请再审期限核定（第二百一十二条、第二百一十三条、第二百一十六条） -/

/-- 当事人申请再审输入参数（第二百一十二条、第二百一十三条、第二百一十六条）。 -/
structure RetrialApplicationInput where
  instrumentKind : EffectiveInstrumentKind
  /-- 调解书是否违反自愿原则（第二百一十二条）。 -/
  mediationViolatedVoluntariness : Bool
  /-- 调解协议内容是否违反法律（第二百一十二条）。 -/
  mediationContentViolatedLaw : Bool
  /-- 是否具备第二百一十六条规定的四类特殊起算事由（`none` 表示一般事由）。 -/
  specialGround : Option SpecialKnowledgeGround
  /-- 原判决、裁定或调解书发生法律效力之日；缺失时为 `none`。 -/
  effectiveDay : Option Nat
  /-- 知道或者应当知道特殊事由之日；缺失时为 `none`。 -/
  knowledgeDay : Option Nat
  /-- 当事人提出再审申请之日；缺失时为 `none`。 -/
  applicationDay : Option Nat
  /-- 六个月折算天数（默认 180 日，平年整日算术近似，可按实际月历天数外置传入）。 -/
  sixMonthDays : Nat := defaultSixMonthDays
  /-- 末日逢法定休假日顺延天数（第八十五条第三款）。 -/
  holidayExtensionDays : Nat := 0
  deriving DecidableEq, Repr

/-- 申请再审程序核定结论。 -/
inductive RetrialApplicationStatus where
  | barredByArt213
  | mediationGroundNotMet
  | excludedStartOrPrior
  | timely
  | expired
  deriving DecidableEq, Repr

/-- 根据第二百一十六条选取再审六个月期限的法定起算日：
    “当事人申请再审，应当在判决、裁定发生法律效力后六个月内提出；有本法第二百一十一条第一项、第三项、第十二项、第十三项规定情形的，自知道或者应当知道之日起六个月内提出。” -/
def retrialStartDay (inp : RetrialApplicationInput) : Option Nat :=
  match inp.specialGround with
  | none => inp.effectiveDay
  | some _ => inp.knowledgeDay

/-- 当事人申请再审核心核定函数（第二百一十二条、第二百一十三条、第二百一十六条）。
    - 第二百一十三条：“当事人对已经发生法律效力的解除婚姻关系的判决、调解书，不得申请再审。”
    - 第二百一十二条：“当事人对已经发生法律效力的调解书，提出证据证明调解违反自愿原则或者调解协议的内容违反法律的，可以申请再审。经人民法院审查属实的，应当再审。”
    - 缺失法定起算日或申请日时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalRetrialApplication (inp : RetrialApplicationInput) : Option RetrialApplicationStatus :=
  match inp.instrumentKind with
  | .divorceJudgmentOrMediation => some .barredByArt213
  | .mediationStatement =>
    if !inp.mediationViolatedVoluntariness && !inp.mediationContentViolatedLaw then
      some .mediationGroundNotMet
    else
      match retrialStartDay inp, inp.applicationDay with
      | some sDay, some aDay =>
        if aDay ≤ sDay then
          some .excludedStartOrPrior
        else if aDay ≤ sDay + inp.sixMonthDays + inp.holidayExtensionDays then
          some .timely
        else
          some .expired
      | _, _ => none
  | .judgmentOrRuling =>
    match retrialStartDay inp, inp.applicationDay with
    | some sDay, some aDay =>
      if aDay ≤ sDay then
        some .excludedStartOrPrior
      else if aDay ≤ sDay + inp.sixMonthDays + inp.holidayExtensionDays then
        some .timely
      else
        some .expired
    | _, _ => none

/-! ## 三、人民法院三个月审查期限（第二百一十五条） -/

/-- 人民法院再审审查期限输入参数（第二百一十五条）：“人民法院应当自收到再审申请书之日起三个月内审查，符合本法规定的，裁定再审；不符合本法规定的，裁定驳回申请。有特殊情况需要延长的，由本院院长批准。” -/
structure RetrialReviewInput where
  /-- 人民法院收到再审申请书之日；缺失时为 `none`。 -/
  receiptDay : Option Nat
  /-- 作出再审或驳回裁定之日；缺失时为 `none`。 -/
  decisionDay : Option Nat
  /-- 三个月折算天数（默认 90 日，平年整日算术近似）。 -/
  threeMonthDays : Nat := defaultThreeMonthDays
  /-- 经本院院长批准延长的天数（未批准时为 0）。 -/
  presidentApprovedExtensionDays : Nat := 0
  deriving DecidableEq, Repr

/-- 再审审查期限核定结论。 -/
inductive RetrialReviewStatus where
  | excludedStartOrPrior
  | withinReviewPeriod
  | overdueReviewPeriod
  deriving DecidableEq, Repr

/-- 核定人民法院再审审查是否位于三个月法定审查期（含院长批准延长）内（第二百一十五条）。 -/
def evalRetrialReviewPeriod (inp : RetrialReviewInput) : Option RetrialReviewStatus :=
  match inp.receiptDay, inp.decisionDay with
  | some rDay, some dDay =>
    if dDay ≤ rDay then
      some .excludedStartOrPrior
    else if dDay ≤ rDay + inp.threeMonthDays + inp.presidentApprovedExtensionDays then
      some .withinReviewPeriod
    else
      some .overdueReviewPeriod
  | _, _ => none

/-! ## 四、核心规范定理、核验定理与具体算例 -/

/-- 第二百一十六条四类特殊事由总数核验（具体核验）：总数恒为 4，法定项号为 `[1, 3, 12, 13]`。 -/
theorem art216_four_special_grounds_conserved :
    allSpecialKnowledgeGrounds.length = 4 ∧
    allSpecialKnowledgeGrounds.map specialGroundItemNumber = [1, 3, 12, 13] := by
  decide

/-- 第二百一十六条四类特殊事由项号单射性。 -/
theorem art216_special_ground_number_injective (a b : SpecialKnowledgeGround)
    (h : specialGroundItemNumber a = specialGroundItemNumber b) : a = b := by
  cases a <;> cases b <;> simp [specialGroundItemNumber] at h ⊢

/-- 第二百一十三条解除婚姻关系裁判绝对禁止申请再审定理：无论日期或事由如何，一律判定为 `.barredByArt213`。 -/
theorem art213_divorce_always_barred (inp : RetrialApplicationInput)
    (h : inp.instrumentKind = .divorceJudgmentOrMediation) :
    evalRetrialApplication inp = some .barredByArt213 := by
  simp [evalRetrialApplication, h]

/-- 第二百一十二条调解书再审要件定理：调解既未违反自愿原则、协议内容亦未违反法律时，不符合调解书申请再审要件。 -/
theorem art212_mediation_requires_statutory_defect (inp : RetrialApplicationInput)
    (hKind : inp.instrumentKind = .mediationStatement)
    (hVol : inp.mediationViolatedVoluntariness = false)
    (hLaw : inp.mediationContentViolatedLaw = false) :
    evalRetrialApplication inp = some .mediationGroundNotMet := by
  simp [evalRetrialApplication, hKind, hVol, hLaw]

/-- 第二百一十二条调解书具备法定缺陷且在期内有效定理：调解违反自愿原则或内容违法且在六个月内提出的，核定为 `.timely`。 -/
theorem art212_mediation_timely_with_defect (inp : RetrialApplicationInput) (sDay aDay : Nat)
    (hKind : inp.instrumentKind = .mediationStatement)
    (hDef : inp.mediationViolatedVoluntariness = true ∨ inp.mediationContentViolatedLaw = true)
    (hStart : retrialStartDay inp = some sDay)
    (hApp : inp.applicationDay = some aDay)
    (hgt : sDay < aDay)
    (hle : aDay ≤ sDay + inp.sixMonthDays + inp.holidayExtensionDays) :
    evalRetrialApplication inp = some .timely := by
  have hnotle : ¬(aDay ≤ sDay) := by omega
  cases hDef with
  | inl h1 =>
    simp [evalRetrialApplication, hKind, h1, hStart, hApp, hnotle, hle]
  | inr h2 =>
    simp [evalRetrialApplication, hKind, h2, hStart, hApp, hnotle, hle]

/-- 第二百一十六条缺失法定起算日不作推定定理：判决裁定再审申请缺失起算日时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art216_missing_start_day_returns_none (inp : RetrialApplicationInput)
    (hKind : inp.instrumentKind = .judgmentOrRuling)
    (hStart : retrialStartDay inp = none) :
    evalRetrialApplication inp = none := by
  simp [evalRetrialApplication, hKind, hStart]

/-- 第二百一十六条缺失申请日不作推定定理：判决裁定再审申请缺失申请日时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art216_missing_application_day_returns_none (inp : RetrialApplicationInput)
    (hKind : inp.instrumentKind = .judgmentOrRuling)
    (hApp : inp.applicationDay = none) :
    evalRetrialApplication inp = none := by
  cases hs : retrialStartDay inp <;> simp [evalRetrialApplication, hKind, hs, hApp]

/-- 第二百一十六条始日不计入定理：在生效当日（一般事由）提出再审申请不计入期间内。 -/
theorem art216_general_start_day_excluded (eDay : Nat) (ext : Nat) :
    evalRetrialApplication
      { instrumentKind := .judgmentOrRuling
      , mediationViolatedVoluntariness := false
      , mediationContentViolatedLaw := false
      , specialGround := none
      , effectiveDay := some eDay
      , knowledgeDay := none
      , applicationDay := some eDay
      , sixMonthDays := defaultSixMonthDays
      , holidayExtensionDays := ext } = some .excludedStartOrPrior := by
  simp [evalRetrialApplication, retrialStartDay]

/-- 第二百一十六条次日起算定理：生效次日（`eDay + 1`）提出再审申请属有效期内。 -/
theorem art216_general_next_day_timely (eDay ext : Nat) :
    evalRetrialApplication
      { instrumentKind := .judgmentOrRuling
      , mediationViolatedVoluntariness := false
      , mediationContentViolatedLaw := false
      , specialGround := none
      , effectiveDay := some eDay
      , knowledgeDay := none
      , applicationDay := some (eDay + 1)
      , sixMonthDays := defaultSixMonthDays
      , holidayExtensionDays := ext } = some .timely := by
  have h1 : ¬(eDay + 1 ≤ eDay) := by omega
  have h2 : eDay + 1 ≤ eDay + defaultSixMonthDays + ext := by
    simp [defaultSixMonthDays]
    omega
  simp [evalRetrialApplication, retrialStartDay, h1, h2]

/-- 第二百一十六条届满当日有效与次日逾期定理：生效后第 180 日（平年整日近似，无顺延）仍有效，第 181 日即逾期。 -/
theorem art216_general_deadline_and_after (eDay : Nat) :
    let mk (a : Nat) : RetrialApplicationInput :=
      { instrumentKind := .judgmentOrRuling
      , mediationViolatedVoluntariness := false
      , mediationContentViolatedLaw := false
      , specialGround := none
      , effectiveDay := some eDay
      , knowledgeDay := none
      , applicationDay := some a
      , sixMonthDays := defaultSixMonthDays
      , holidayExtensionDays := 0 }
    evalRetrialApplication (mk (eDay + 180)) = some .timely ∧
    evalRetrialApplication (mk (eDay + 181)) = some .expired := by
  simp [evalRetrialApplication, retrialStartDay, defaultSixMonthDays]

/-- 第二百一十六条特殊事由独立起算定理：具备第二百一十一条第一、三、十二、十三项事由之一时，即使距离原裁判生效已超过六个月，只要自知道或者应当知道之日起六个月内提出，仍属有效。 -/
theorem art216_special_ground_uses_knowledge_day (g : SpecialKnowledgeGround)
    (eDay kDay aDay : Nat)
    (hgt : kDay < aDay) (hle : aDay ≤ kDay + defaultSixMonthDays) :
    evalRetrialApplication
      { instrumentKind := .judgmentOrRuling
      , mediationViolatedVoluntariness := false
      , mediationContentViolatedLaw := false
      , specialGround := some g
      , effectiveDay := some eDay
      , knowledgeDay := some kDay
      , applicationDay := some aDay
      , sixMonthDays := defaultSixMonthDays
      , holidayExtensionDays := 0 } = some .timely := by
  have h1 : ¬(aDay ≤ kDay) := by omega
  simp [evalRetrialApplication, retrialStartDay, h1, hle]

/-- 第二百一十五条缺失审查日期不作推定定理。 -/
theorem art215_missing_review_dates_returns_none (inp : RetrialReviewInput)
    (h : inp.receiptDay = none ∨ inp.decisionDay = none) :
    evalRetrialReviewPeriod inp = none := by
  cases h with
  | inl h1 => simp [evalRetrialReviewPeriod, h1]
  | inr h2 => cases hr : inp.receiptDay <;> simp [evalRetrialReviewPeriod, hr, h2]

/-- 第二百一十五条三个月审查期起止日定理：收案当日不计入，第 90 日仍在审查期内，无批准时第 91 日超期。 -/
theorem art215_review_start_and_deadline (rDay : Nat) :
    let mk (d : Nat) : RetrialReviewInput :=
      { receiptDay := some rDay, decisionDay := some d
      , threeMonthDays := defaultThreeMonthDays, presidentApprovedExtensionDays := 0 }
    evalRetrialReviewPeriod (mk rDay) = some .excludedStartOrPrior ∧
    evalRetrialReviewPeriod (mk (rDay + 90)) = some .withinReviewPeriod ∧
    evalRetrialReviewPeriod (mk (rDay + 91)) = some .overdueReviewPeriod := by
  simp [evalRetrialReviewPeriod, defaultThreeMonthDays]

/-- 第二百一十五条本院院长批准延长效力定理：经院长批准延长 `ext > 0` 日后，原超期的 `rDay + 90 + ext` 日转为审查期内。 -/
theorem art215_president_extension_extends_review (rDay ext : Nat) (hext : 0 < ext) :
    let d := rDay + defaultThreeMonthDays + ext
    evalRetrialReviewPeriod
      { receiptDay := some rDay, decisionDay := some d
      , threeMonthDays := defaultThreeMonthDays, presidentApprovedExtensionDays := 0 } =
        some .overdueReviewPeriod ∧
    evalRetrialReviewPeriod
      { receiptDay := some rDay, decisionDay := some d
      , threeMonthDays := defaultThreeMonthDays, presidentApprovedExtensionDays := ext } =
        some .withinReviewPeriod := by
  have h1 : ¬(rDay + defaultThreeMonthDays + ext ≤ rDay) := by
    simp [defaultThreeMonthDays]; omega
  simp [evalRetrialReviewPeriod, h1, hext]

/-- 具体算例一（第二百一十二条、第二百一十三条、第二百一十六条）：一般判决 180 日起止、第 211 条第 1 项新证据知悉日起算、离婚判决禁止再审、调解书要件及缺失日期核验。 -/
theorem art216_art213_art212_window_concrete :
    let general (a : Option Nat) : RetrialApplicationInput :=
      { instrumentKind := .judgmentOrRuling
      , mediationViolatedVoluntariness := false, mediationContentViolatedLaw := false
      , specialGround := none, effectiveDay := some 100, knowledgeDay := none
      , applicationDay := a }
    let special (a : Nat) : RetrialApplicationInput :=
      { instrumentKind := .judgmentOrRuling
      , mediationViolatedVoluntariness := false, mediationContentViolatedLaw := false
      , specialGround := some .art211Item1NewEvidence
      , effectiveDay := some 100, knowledgeDay := some 500, applicationDay := some a }
    let divorce : RetrialApplicationInput :=
      { general (some 120) with instrumentKind := .divorceJudgmentOrMediation }
    let medNoDefect : RetrialApplicationInput :=
      { general (some 120) with instrumentKind := .mediationStatement }
    let medDefect : RetrialApplicationInput :=
      { medNoDefect with mediationViolatedVoluntariness := true }
    evalRetrialApplication (general (some 100)) = some .excludedStartOrPrior ∧
    evalRetrialApplication (general (some 101)) = some .timely ∧
    evalRetrialApplication (general (some 280)) = some .timely ∧
    evalRetrialApplication (general (some 281)) = some .expired ∧
    evalRetrialApplication (general none) = none ∧
    evalRetrialApplication (special 680) = some .timely ∧
    evalRetrialApplication (special 681) = some .expired ∧
    evalRetrialApplication divorce = some .barredByArt213 ∧
    evalRetrialApplication medNoDefect = some .mediationGroundNotMet ∧
    evalRetrialApplication medDefect = some .timely := by
  decide

/-- 具体算例二（第二百一十五条）：收案第 200 日时，第 200 日不计入、第 201 与 290 日有效、第 291 日无批准超期、院长批准延长 30 日后第 320 日有效且第 321 日超期。 -/
theorem art215_review_period_concrete :
    let mk (d : Option Nat) (ext : Nat) : RetrialReviewInput :=
      { receiptDay := some 200, decisionDay := d
      , threeMonthDays := 90, presidentApprovedExtensionDays := ext }
    evalRetrialReviewPeriod (mk (some 200) 0) = some .excludedStartOrPrior ∧
    evalRetrialReviewPeriod (mk (some 201) 0) = some .withinReviewPeriod ∧
    evalRetrialReviewPeriod (mk (some 290) 0) = some .withinReviewPeriod ∧
    evalRetrialReviewPeriod (mk (some 291) 0) = some .overdueReviewPeriod ∧
    evalRetrialReviewPeriod (mk (some 320) 30) = some .withinReviewPeriod ∧
    evalRetrialReviewPeriod (mk (some 321) 30) = some .overdueReviewPeriod ∧
    evalRetrialReviewPeriod (mk none 0) = none := by
  decide

/-- Main.lean 演示输出入口：展示民事再审六个月申请期与三个月审查期算例。 -/
def demoOutput : IO Unit := do
  let g280 : RetrialApplicationInput :=
    { instrumentKind := .judgmentOrRuling
    , mediationViolatedVoluntariness := false, mediationContentViolatedLaw := false
    , specialGround := none, effectiveDay := some 100, knowledgeDay := none
    , applicationDay := some 280 }
  let g281 : RetrialApplicationInput := { g280 with applicationDay := some 281 }
  let sp680 : RetrialApplicationInput :=
    { g280 with specialGround := some .art211Item1NewEvidence, knowledgeDay := some 500, applicationDay := some 680 }
  IO.println ""
  IO.println "《中华人民共和国民事诉讼法（2023修正）》第216条申请再审期限与第212、213、215条"
  IO.println s!"    - 生效第100日、第280日/第281日申请: {repr (evalRetrialApplication g280)} / {repr (evalRetrialApplication g281)}"
  IO.println s!"    - 第211条第1项新证据第500日知悉、第680日申请: {repr (evalRetrialApplication sp680)}"

end CnLaw.Semantics.CivilRetrialWindow
