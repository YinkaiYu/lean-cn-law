import Init

/-!
# CnLaw.Semantics.CivilAppealPeriods — 《中华人民共和国民事诉讼法》第一审判决与裁定上诉期间及期间计算语义建模

## 版本、外部官本声明与计量口径

- **外部官本声明**：本模块依据《中华人民共和国民事诉讼法（2023 修正）》（中华人民共和国主席令第 11 号，2023 年 9 月 1 日修正，2024 年 1 月 1 日施行），经聚法现行有效版本核对（官本全文来源 `batch5_fulltexts/civil_procedure_law.txt`）；该法暂未收录于仓库 `corpus/`，待后续统一并入语料库后再回链至 `corpus/` 路径。
- **计量口径**：日期以自然数“日序号”表示；期间计算严格遵循第八十五条第二款“期间开始的时和日，不计算在期间内”，自送达次日（`serviceDay + 1`）起算至届满日闭区间（`serviceDay < d ∧ d ≤ effectiveDeadline`）；法定休假日顺延天数以外置参数 `holidayExtensionDays` 传入。送达日与提起上诉（或交邮）日以 `Option Nat` 承载，`none` 不作静默归零。

## 核验要点

1. **一审判决 15 日与一审裁定 10 日上诉期间**（第一百七十一条）：当事人不服地方人民法院第一审判决的，有权在判决书送达之日起十五日内向上一级人民法院提起上诉；不服第一审裁定的，有权在裁定书送达之日起十日内提起上诉。经证明判决上诉期恒为 15 日、裁定上诉期恒为 10 日，二者相差 5 日；无节假日顺延时，送达后第 11 日至第 15 日对判决仍属期内、对裁定已届满逾期。
2. **期间始日不计入与届满日包含规则**（第八十五条第二款）：期间以日计算时，开始的日不计算在期间内。经证明送达当日（`serviceDay`）不计入上诉期间，次日（`serviceDay + 1`）起计入，届满当日（`effectiveDeadline`）仍属期内，届满次日（`effectiveDeadline + 1`）即属逾期；缺失送达日或提起日返回 `none`。
3. **法定休假日顺延外置核验**（第八十五条第三款）：期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期。经证明外置顺延天数 `holidayExtensionDays` 使实际届满日不早于基准届满日，且总计入期间天数恒等于法定期间与顺延天数之和。
4. **交邮不算过期与在途时间扣除**（第八十五条第四款）：期间不包括在途时间，诉讼文书在期满前交邮的，不算过期。经证明交邮日在实际届满日当日或之前时，无论邮政在途到达法院之日是否晚于届满日，均不构成逾期。
5. **具体算例**：以第 100 日送达为例，一审判决基准届满日为第 115 日（第 100 日不计入、第 101 日与第 115 日有效、第 116 日逾期），一审裁定基准届满日为第 110 日（第 100 日不计入、第 101 日与第 110 日有效、第 111 日逾期）；若裁定第 110 日适逢法定休假日顺延 3 日，则第 113 日提起上诉仍有效、第 114 日逾期；若第 110 日交邮并于第 118 日到达法院，仍不算过期。

## 建模边界

建模边界：本模块与仓库既有 `CnLaw/Semantics/Procedural/CivilProcedure/AppealPanel.lean`（民事诉讼法第四十一条至第四十三条二审合议庭组成与独任制适用）正交互补、条文不重叠。本模块不建模涉外民事诉讼三十日上诉期间、送达方式及送达效力争议、具体年度法定休假日历表核定，亦不建模不可抗拒事由或正当理由耽误期限后的顺延申请审查——上述个案事实由审理法院认定。
-/

namespace CnLaw.Semantics.CivilAppealPeriods

/-! ## 一、第一审裁判文书类型与法定上诉期间（第一百七十一条） -/

/-- 地方人民法院第一审裁判文书类型（第一百七十一条）：区分第一审判决与第一审裁定。 -/
inductive FirstInstanceDocumentKind where
  | judgment
  | ruling
  deriving DecidableEq, Repr

/-- 法定上诉期间天数（第一百七十一条）：
    - 第一款：“当事人不服地方人民法院第一审判决的，有权在判决书送达之日起十五日内向上一级人民法院提起上诉。”
    - 第二款：“当事人不服地方人民法院第一审裁定的，有权在裁定书送达之日起十日内向上一级人民法院提起上诉。” -/
def statutoryAppealDays : FirstInstanceDocumentKind → Nat
  | .judgment => 15
  | .ruling => 10

/-! ## 二、期间计算规则、休假日顺延与交邮在途排除（第八十五条） -/

/-- 上诉期间核验输入参数（第八十五条、第一百七十一条）。 -/
structure AppealPeriodInput where
  documentKind : FirstInstanceDocumentKind
  /-- 裁判文书送达日（日序号）；缺失时为 `none`。 -/
  serviceDay : Option Nat
  /-- 当事人提起上诉或交邮上诉状之日（日序号）；缺失时为 `none`。 -/
  filingOrMailingDay : Option Nat
  /-- 若通过邮寄提交，实际到达法院之日（可选，仅用于核验第八十五条第四款在途时间不计入）。 -/
  courtArrivalDay : Option Nat
  /-- 第八十五条第三款法定休假日顺延天数（末日非法定休假日时为 0；为法定休假日时为顺延至休假日后第一日的天数）。 -/
  holidayExtensionDays : Nat
  deriving DecidableEq, Repr

/-- 上诉期间核验结论。 -/
inductive AppealTimeliness where
  | excludedStartOrPrior
  | timely
  | expired
  deriving DecidableEq, Repr

/-- 基准届满日（未计法定休假日顺延）：`serviceDay + statutoryAppealDays kind`。 -/
def baseDeadline (kind : FirstInstanceDocumentKind) (serviceDay : Nat) : Nat :=
  serviceDay + statutoryAppealDays kind

/-- 实际届满日（第八十五条第三款）：“期间届满的最后一日是法定休假日的，以法定休假日后的第一日为期间届满的日期。” -/
def effectiveDeadline (kind : FirstInstanceDocumentKind) (serviceDay holidayExtensionDays : Nat) : Nat :=
  baseDeadline kind serviceDay + holidayExtensionDays

/-- 判定给定日期是否落入上诉期间闭区间（第八十五条第二款、第三款）：“期间以时、日、月、年计算。期间开始的时和日，不计算在期间内。”
    即 `serviceDay < d ∧ d ≤ effectiveDeadline kind serviceDay holidayExtensionDays`。 -/
def isWithinAppealPeriod (kind : FirstInstanceDocumentKind)
    (serviceDay holidayExtensionDays d : Nat) : Bool :=
  serviceDay < d && d ≤ effectiveDeadline kind serviceDay holidayExtensionDays

/-- 上诉期间核心核定函数（第八十五条、第一百七十一条）。
    - 送达日或提起/交邮日为 `none` 时返回 `none`，不作静默归零；
    - 依据第八十五条第四款“期间不包括在途时间，诉讼文书在期满前交邮的，不算过期”，时效判断以 `filingOrMailingDay` 为准，不受 `courtArrivalDay` 在途延迟影响。 -/
def evalAppealTimeliness (inp : AppealPeriodInput) : Option AppealTimeliness :=
  match inp.serviceDay, inp.filingOrMailingDay with
  | some sDay, some fDay =>
    if fDay ≤ sDay then
      some .excludedStartOrPrior
    else if fDay ≤ effectiveDeadline inp.documentKind sDay inp.holidayExtensionDays then
      some .timely
    else
      some .expired
  | _, _ => none

/-! ## 三、核心规范定理、期间守恒与具体算例 -/

/-- 第一百七十一条第一款定理：第一审判决法定上诉期间为 15 日。 -/
theorem art171_judgment_days_eq_15 :
    statutoryAppealDays .judgment = 15 := by
  rfl

/-- 第一百七十一条第二款定理：第一审裁定法定上诉期间为 10 日。 -/
theorem art171_ruling_days_eq_10 :
    statutoryAppealDays .ruling = 10 := by
  rfl

/-- 第一百七十一条判决与裁定上诉期差值定理：判决上诉期较裁定上诉期多 5 日。 -/
theorem art171_judgment_minus_ruling_eq_5 :
    statutoryAppealDays .judgment = statutoryAppealDays .ruling + 5 := by
  decide

/-- 第八十五条第三款届满日单调定理：法定休假日顺延后的实际届满日不早于基准届满日。 -/
theorem art85_effective_deadline_ge_base (kind : FirstInstanceDocumentKind) (sDay ext : Nat) :
    baseDeadline kind sDay ≤ effectiveDeadline kind sDay ext := by
  simp [effectiveDeadline]

/-- 第八十五条有效上诉天数守恒定理：自送达次日至实际届满日（闭区间）的总天数恒等于法定期间加休假日顺延天数。 -/
theorem art85_window_length_conserved (kind : FirstInstanceDocumentKind) (sDay ext : Nat) :
    effectiveDeadline kind sDay ext - sDay = statutoryAppealDays kind + ext := by
  simp [effectiveDeadline, baseDeadline]
  omega

/-- 第八十五条缺失送达日不作静默归零定理：送达日为 `none` 时返回 `none`。 -/
theorem art85_missing_service_day_returns_none (inp : AppealPeriodInput)
    (h : inp.serviceDay = none) :
    evalAppealTimeliness inp = none := by
  simp [evalAppealTimeliness, h]

/-- 第八十五条缺失提起日不作静默归零定理：提起/交邮日为 `none` 时返回 `none`。 -/
theorem art85_missing_filing_day_returns_none (inp : AppealPeriodInput)
    (h : inp.filingOrMailingDay = none) :
    evalAppealTimeliness inp = none := by
  cases hs : inp.serviceDay <;> simp [evalAppealTimeliness, hs, h]

/-- 第八十五条第二款始日不计入定理：送达当日不计入上诉期间，`isWithinAppealPeriod` 为 `false` 且核定为 `.excludedStartOrPrior`。 -/
theorem art85_start_day_excluded (kind : FirstInstanceDocumentKind) (sDay ext : Nat)
    (arr : Option Nat) :
    isWithinAppealPeriod kind sDay ext sDay = false ∧
    evalAppealTimeliness
      { documentKind := kind, serviceDay := some sDay, filingOrMailingDay := some sDay
      , courtArrivalDay := arr, holidayExtensionDays := ext } = some .excludedStartOrPrior := by
  simp [isWithinAppealPeriod, evalAppealTimeliness]

/-- 第八十五条第二款次日起算定理：送达次日（`sDay + 1`）必在法定上诉期间内。 -/
theorem art85_next_day_included (kind : FirstInstanceDocumentKind) (sDay ext : Nat)
    (arr : Option Nat) :
    isWithinAppealPeriod kind sDay ext (sDay + 1) = true ∧
    evalAppealTimeliness
      { documentKind := kind, serviceDay := some sDay, filingOrMailingDay := some (sDay + 1)
      , courtArrivalDay := arr, holidayExtensionDays := ext } = some .timely := by
  have hpos : 1 ≤ statutoryAppealDays kind := by cases kind <;> decide
  have hle : sDay + 1 ≤ effectiveDeadline kind sDay ext := by
    simp [effectiveDeadline, baseDeadline]
    omega
  have hnotle : ¬(sDay + 1 ≤ sDay) := by omega
  simp [isWithinAppealPeriod, evalAppealTimeliness, hle, hnotle]

/-- 第八十五条届满当日包含定理：实际届满日当日提起上诉仍属期内。 -/
theorem art85_last_day_included (kind : FirstInstanceDocumentKind) (sDay ext : Nat)
    (arr : Option Nat) :
    let ddl := effectiveDeadline kind sDay ext
    isWithinAppealPeriod kind sDay ext ddl = true ∧
    evalAppealTimeliness
      { documentKind := kind, serviceDay := some sDay, filingOrMailingDay := some ddl
      , courtArrivalDay := arr, holidayExtensionDays := ext } = some .timely := by
  have hpos : 1 ≤ statutoryAppealDays kind := by cases kind <;> decide
  have hlt : sDay < effectiveDeadline kind sDay ext := by
    simp [effectiveDeadline, baseDeadline]
    omega
  have hnotle : ¬(effectiveDeadline kind sDay ext ≤ sDay) := by omega
  simp [isWithinAppealPeriod, evalAppealTimeliness, hlt, hnotle]

/-- 第八十五条届满次日逾期定理：实际届满后次日提起上诉即属逾期。 -/
theorem art85_day_after_deadline_expired (kind : FirstInstanceDocumentKind) (sDay ext : Nat)
    (arr : Option Nat) :
    let ddl := effectiveDeadline kind sDay ext
    isWithinAppealPeriod kind sDay ext (ddl + 1) = false ∧
    evalAppealTimeliness
      { documentKind := kind, serviceDay := some sDay, filingOrMailingDay := some (ddl + 1)
      , courtArrivalDay := arr, holidayExtensionDays := ext } = some .expired := by
  have hpos : 1 ≤ statutoryAppealDays kind := by cases kind <;> decide
  have hnotle1 : ¬(effectiveDeadline kind sDay ext + 1 ≤ sDay) := by
    simp [effectiveDeadline, baseDeadline]
    omega
  have hnotle2 : ¬(effectiveDeadline kind sDay ext + 1 ≤ effectiveDeadline kind sDay ext) := by
    omega
  simp [isWithinAppealPeriod, evalAppealTimeliness, hnotle1, hnotle2]

/-- 第八十五条第四款交邮在途时间不计入定理：只要交邮日在期间内，无论邮件到达法院之日多晚，均不改变有效上诉结论。 -/
theorem art85_mailing_excludes_transit_time (inp : AppealPeriodInput) (arr1 arr2 : Option Nat) :
    evalAppealTimeliness { inp with courtArrivalDay := arr1 } =
    evalAppealTimeliness { inp with courtArrivalDay := arr2 } := by
  simp [evalAppealTimeliness]

/-- 第一百七十一条第 11 至 15 日判决与裁定分流定理：无休假日顺延时，送达后第 11 至 15 日对一审判决有效、对一审裁定已逾期。 -/
theorem art171_days_11_to_15_judgment_timely_ruling_expired (sDay d : Nat)
    (hlo : sDay + 11 ≤ d) (hhi : d ≤ sDay + 15) :
    isWithinAppealPeriod .judgment sDay 0 d = true ∧
    isWithinAppealPeriod .ruling sDay 0 d = false := by
  have hj : sDay < d ∧ d ≤ effectiveDeadline .judgment sDay 0 := by
    simp [effectiveDeadline, baseDeadline, statutoryAppealDays]
    omega
  have hr : ¬(d ≤ effectiveDeadline .ruling sDay 0) := by
    simp [effectiveDeadline, baseDeadline, statutoryAppealDays]
    omega
  simp [isWithinAppealPeriod, hj.1, hj.2, hr]

/-- 第八十五条第三款休假日顺延救济定理：若法定休假日顺延 `ext > 0` 日，则在基准届满日之后、顺延届满日当日提起仍属有效。 -/
theorem art85_holiday_extension_cures_base_deadline (kind : FirstInstanceDocumentKind)
    (sDay ext : Nat) (hext : 0 < ext) :
    let d := baseDeadline kind sDay + ext
    isWithinAppealPeriod kind sDay 0 d = false ∧
    isWithinAppealPeriod kind sDay ext d = true := by
  have hpos : 1 ≤ statutoryAppealDays kind := by cases kind <;> decide
  have h1 : ¬(baseDeadline kind sDay + ext ≤ effectiveDeadline kind sDay 0) := by
    simp [effectiveDeadline]
    omega
  have h2 : sDay < baseDeadline kind sDay + ext := by
    simp [baseDeadline]
    omega
  have h3 : baseDeadline kind sDay + ext ≤ effectiveDeadline kind sDay ext := by
    simp [effectiveDeadline]
  simp [isWithinAppealPeriod, h1, h2, h3]

/-- 具体算例一（第一百七十一条、第八十五条）：第 100 日送达时，判决 15 日与裁定 10 日起止日及缺失日期核验。 -/
theorem art171_art85_judgment_and_ruling_concrete :
    let mk (k : FirstInstanceDocumentKind) (s f : Option Nat) : AppealPeriodInput :=
      { documentKind := k, serviceDay := s, filingOrMailingDay := f
      , courtArrivalDay := none, holidayExtensionDays := 0 }
    evalAppealTimeliness (mk .judgment (some 100) (some 100)) = some .excludedStartOrPrior ∧
    evalAppealTimeliness (mk .judgment (some 100) (some 101)) = some .timely ∧
    evalAppealTimeliness (mk .judgment (some 100) (some 115)) = some .timely ∧
    evalAppealTimeliness (mk .judgment (some 100) (some 116)) = some .expired ∧
    evalAppealTimeliness (mk .ruling (some 100) (some 100)) = some .excludedStartOrPrior ∧
    evalAppealTimeliness (mk .ruling (some 100) (some 101)) = some .timely ∧
    evalAppealTimeliness (mk .ruling (some 100) (some 110)) = some .timely ∧
    evalAppealTimeliness (mk .ruling (some 100) (some 111)) = some .expired ∧
    evalAppealTimeliness (mk .judgment none (some 105)) = none ∧
    evalAppealTimeliness (mk .ruling (some 100) none) = none := by
  decide

/-- 具体算例二（第八十五条第三款、第四款）：裁定末日逢法定休假日顺延 3 日，以及第 110 日交邮、第 118 日到达法院不算过期。 -/
theorem art85_holiday_and_mailing_concrete :
    let holidayRuling (f : Nat) : AppealPeriodInput :=
      { documentKind := .ruling, serviceDay := some 100, filingOrMailingDay := some f
      , courtArrivalDay := none, holidayExtensionDays := 3 }
    let mailedRuling : AppealPeriodInput :=
      { documentKind := .ruling, serviceDay := some 100, filingOrMailingDay := some 110
      , courtArrivalDay := some 118, holidayExtensionDays := 0 }
    evalAppealTimeliness (holidayRuling 113) = some .timely ∧
    evalAppealTimeliness (holidayRuling 114) = some .expired ∧
    evalAppealTimeliness mailedRuling = some .timely := by
  decide

/-- Main.lean 演示输出入口：展示民事一审判决与裁定上诉期间及节假日顺延算例。 -/
def demoOutput : IO Unit := do
  let j15 : AppealPeriodInput :=
    { documentKind := .judgment, serviceDay := some 100, filingOrMailingDay := some 115
    , courtArrivalDay := none, holidayExtensionDays := 0 }
  let r11 : AppealPeriodInput :=
    { documentKind := .ruling, serviceDay := some 100, filingOrMailingDay := some 111
    , courtArrivalDay := none, holidayExtensionDays := 0 }
  let rHol : AppealPeriodInput :=
    { documentKind := .ruling, serviceDay := some 100, filingOrMailingDay := some 113
    , courtArrivalDay := none, holidayExtensionDays := 3 }
  IO.println ""
  IO.println "《中华人民共和国民事诉讼法（2023修正）》第171条、第85条上诉期间"
  IO.println s!"    - 判决第100日送达、第115日提起: {repr (evalAppealTimeliness j15)}"
  IO.println s!"    - 裁定第100日送达、第111日提起(无顺延): {repr (evalAppealTimeliness r11)}"
  IO.println s!"    - 裁定第100日送达、休假日顺延3日、第113日提起: {repr (evalAppealTimeliness rHol)}"

end CnLaw.Semantics.CivilAppealPeriods
