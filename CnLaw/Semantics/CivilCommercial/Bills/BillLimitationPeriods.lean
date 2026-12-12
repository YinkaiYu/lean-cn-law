import Init

/-!
# CnLaw.Semantics.BillLimitationPeriods — 《票据法》票据权利时效与利益返还请求权语义建模与守恒证明

版本与外部官本声明：本模块依据《中华人民共和国票据法（2004）》（中华人民共和国主席令第 22 号，
2004 年 8 月 28 日起施行；经聚法现行有效版本核对，暂未收录于仓库 `corpus/`，原文取自第五批交接包
`batch5_fulltexts/negotiable_instruments_law.txt`）第十七条与第十八条，对四项五档票据权利消灭时效
及丧失票据权利后的票据利益返还请求权进行 Lean 4 正面核验。注释中所有法条引文均已剔除非官本编者方括号标题，
仅逐字引用正式条文原文。

计量口径：货币金额统一以分（fen）为计量单位（1 元 = 100 分）；日期以日序号自然数表示，起算日、行使日
与票据金额均以 `Option Nat` 承载缺失情形（`none` 表示未核定或尚未发生，不静默归零）。期间起算口径与
`CivilTimeLimits.lean` 一致（依《民法典》第 201 条第 1 款，开始的当日不计入，自次日起算至届满日闭区间，
即 `startDay < d ∧ d ≤ startDay + periodDays`）；二年按 730 日、六个月按 180 日、三个月按 90 日作平年整日
算术近似，个案跨月跨年及法定节假日末日顺延须依实际日历另行核定。

1. **四项五档票据权利消灭时效**（第 17 条）：“票据权利在下列期限内不行使而消灭：
   （一） 持票人对票据的出票人和承兑人的权利，自票据到期日起二年。见票即付的汇票、本票，自出票日起二年；
   （二） 持票人对支票出票人的权利，自出票日起六个月；
   （三） 持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月；
   （四） 持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。”
   经证明：五类权利情形法定月数依次为 24、24、6、6、3 个月，平年整日近似依次为 730、730、180、180、90 日，
   且呈现严格的递减序关系（`art17_five_categories_months_and_days`、`art17_limitation_hierarchy`）；
   起算日当日不计入期间、起算次日落入期间、届满当日仍在期间内、届满次日即因超过时效而消灭
   （`art17_start_day_excluded`、`art17_next_day_timely`、`art17_expiry_day_timely`、`art17_after_expiry_extinguished`）；
   起算日或行使日缺失（`none`）时返回 `none` 不静默归零（`art17_missing_start_returns_none`、`art17_missing_exercise_returns_none`）。

2. **票据利益返还请求权衔接与金额守恒**（第 18 条）：“持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，
   仍享有民事权利，可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益。”
   经证明：未支付票据金额与已支付票据金额之和在已支付不超过票面金额时恒等于票面金额（`art18_payment_conservation`）；
   因时效届满或记载事项欠缺丧失票据权利且存在未支付金额时，持票人对出票人或承兑人成立民事利益返还请求权，
   且可请求返还数额等于未支付票据金额（`art18_expired_right_triggers_restitution`、`art18_defective_record_triggers_restitution`）；
   票据权利仍在时效内有效、已全额获付或向非出票人且非承兑人的前手主张时，不成立第 18 条票据利益返还请求权
   （`art18_active_bill_right_no_restitution`、`art18_fully_paid_no_restitution`、`art18_non_drawer_acceptor_no_restitution`）。

3. **具体算例**（第 17 条、第 18 条）：以到期日第 100 日、票面 100,000 元（10,000,000 分）商业汇票为例，
   第 100 日当日不计入、第 101 日起算有效、第 830 日（+730 日）仍有效、第 831 日（+731 日）票据权利消灭；
   同日起算的支票（第 280 日有效、第 281 日消灭）与再追索权（第 190 日有效、第 191 日消灭）同步验证
   （`art17_five_categories_concrete`）；票面 100,000 元已付 40,000 元的汇票在第 831 日超过时效后，
   对承兑人成立 60,000 元（6,000,000 分）利益返还请求权，而第 830 日仍在时效内或已全额付清时不触发第 18 条
   （`art18_restitution_concrete`）。

建模边界：本模块不建模票据签章形式要件与基础交易关系，亦不建模时效中止、中断与跨月跨年具体公历日数换算。
与仓库既有 `LostBillNotice.lean`（《民事诉讼法》公示催告程序）及 `CivilTimeLimits.lean`（《民法典》期间通则）
条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.BillLimitationPeriods

/-! ## 一、票据权利类型与四项五档法定期间（第 17 条） -/

/-- 第 17 条：票据权利消灭时效适用的五类法定情形（四项五档）。 -/
inductive BillRightCategory where
  /-- 第 17 条第 1 项前段：持票人对非见票即付汇票、本票的出票人和承兑人的权利，自到期日起二年。 -/
  | drawerOrAcceptorMaturity
  /-- 第 17 条第 1 项后段：见票即付的汇票、本票，自出票日起二年。 -/
  | sightDraftOrNoteIssue
  /-- 第 17 条第 2 项：持票人对支票出票人的权利，自出票日起六个月。 -/
  | checkDrawerIssue
  /-- 第 17 条第 3 项：持票人对前手的追索权，自被拒绝承兑或者被拒绝付款之日起六个月。 -/
  | recourseAgainstPrior
  /-- 第 17 条第 4 项：持票人对前手的再追索权，自清偿日或者被提起诉讼之日起三个月。 -/
  | reRecourseAgainstPrior
  deriving Repr, DecidableEq

/-- 第 17 条：各类票据权利的起算事件法定口径。 -/
inductive LimitationStartBasis where
  | maturityDate
  | issueDate
  | dishonorDate
  | settlementOrSuitDate
  deriving Repr, DecidableEq

/-- 第 17 条：各类票据权利对应的法定期限月数（二年 = 24 个月，六个月 = 6 个月，三个月 = 3 个月）。 -/
def limitationMonths : BillRightCategory → Nat
  | .drawerOrAcceptorMaturity => 24
  | .sightDraftOrNoteIssue    => 24
  | .checkDrawerIssue         => 6
  | .recourseAgainstPrior     => 6
  | .reRecourseAgainstPrior   => 3

/-- 第 17 条：各类票据权利期限的平年整日算术近似（二年 730 日、六个月 180 日、三个月 90 日）。 -/
def limitationDaysApprox : BillRightCategory → Nat
  | .drawerOrAcceptorMaturity => 730
  | .sightDraftOrNoteIssue    => 730
  | .checkDrawerIssue         => 180
  | .recourseAgainstPrior     => 180
  | .reRecourseAgainstPrior   => 90

/-- 第 17 条：各类票据权利的法定起算基准日类型。 -/
def startBasisOf : BillRightCategory → LimitationStartBasis
  | .drawerOrAcceptorMaturity => .maturityDate
  | .sightDraftOrNoteIssue    => .issueDate
  | .checkDrawerIssue         => .issueDate
  | .recourseAgainstPrior     => .dishonorDate
  | .reRecourseAgainstPrior   => .settlementOrSuitDate

/-- 第 17 条：五类法定情形的完整列举。 -/
def allBillRightCategories : List BillRightCategory :=
  [ .drawerOrAcceptorMaturity
  , .sightDraftOrNoteIssue
  , .checkDrawerIssue
  , .recourseAgainstPrior
  , .reRecourseAgainstPrior
  ]

/-! ## 二、票据权利时效判定（第 17 条，含次日起算与缺失值保留） -/

/-- 第 17 条：票据权利时效状态判定结果。 -/
inductive BillLimitationStatus where
  /-- 行使日早于或等于起算日，尚未进入起算次日开始的期间。 -/
  | notYetStarted
  /-- 行使日落于起算次日至届满日闭区间内，票据权利仍在时效内有效。 -/
  | activeWithinPeriod
  /-- 行使日超过届满日，票据权利因在法定期限内不行使而消灭。 -/
  | extinguishedByLimitation
  deriving Repr, DecidableEq

/-- 第 17 条：票据权利时效核验输入；起算日与行使日均为 `Option Nat`，缺失时不静默归零。 -/
structure BillLimitationInput where
  category : BillRightCategory
  startDay : Option Nat
  exerciseDay : Option Nat
  deriving Repr, DecidableEq

/-- 第 17 条：依《民法典》第 201 条第 1 款次日起算闭区间规则判定票据权利时效状态。 -/
def evalBillLimitation (inp : BillLimitationInput) : Option BillLimitationStatus :=
  match inp.startDay, inp.exerciseDay with
  | some s, some d =>
    let span := limitationDaysApprox inp.category
    if d ≤ s then
      some .notYetStarted
    else if d ≤ s + span then
      some .activeWithinPeriod
    else
      some .extinguishedByLimitation
  | _, _ => none

/-! ## 三、票据利益返还请求权衔接（第 18 条） -/

/-- 第 18 条：票据权利丧失事由（超过票据权利时效或票据记载事项欠缺）。 -/
inductive BillRightLossReason where
  | limitationExpired
  | defectiveParticulars
  deriving Repr, DecidableEq

/-- 第 18 条：被请求主体身份（仅出票人或者承兑人负第 18 条利益返还义务）。 -/
inductive RestitutionTargetRole where
  | drawer
  | acceptor
  | otherPriorParty
  deriving Repr, DecidableEq

/-- 第 18 条：票据利益返还请求权核验输入；金额统一以分为单位。 -/
structure RestitutionClaimInput where
  faceAmountFen : Option Nat
  paidAmountFen : Nat
  targetRole : RestitutionTargetRole
  lossReason : Option BillRightLossReason
  billRightStillActive : Bool
  deriving Repr, DecidableEq

/-- 第 18 条：票据利益返还请求权判定结果。 -/
inductive RestitutionOutcome where
  /-- 成立民事利益返还请求权，并给出与未支付票据金额相当的法定请求上限（分）。 -/
  | civilRestitutionClaim (unpaidAmountFen : Nat)
  /-- 票据权利尚未丧失，应行使票据权利而非第 18 条利益返还请求权。 -/
  | billRightStillActive
  /-- 未具备第 18 条法定丧失事由。 -/
  | noStatutoryLossReason
  /-- 票据金额已全额支付，无未支付票据金额。 -/
  | noUnpaidAmount
  /-- 被请求人非出票人且非承兑人，不负第 18 条利益返还义务。 -/
  | ineligibleTarget
  deriving Repr, DecidableEq

/-- 第 18 条：计算未支付的票据金额（分）。 -/
def unpaidBillAmountFen (faceAmountFen paidAmountFen : Nat) : Nat :=
  faceAmountFen - paidAmountFen

/-- 第 18 条：依“持票人因超过票据权利时效或者因票据记载事项欠缺而丧失票据权利的，仍享有民事权利，
可以请求出票人或者承兑人返还其与未支付的票据金额相当的利益”判定返还请求权。 -/
def evalRestitutionClaim (inp : RestitutionClaimInput) : Option RestitutionOutcome :=
  match inp.faceAmountFen with
  | none => none
  | some face =>
    if inp.billRightStillActive then
      some .billRightStillActive
    else
      match inp.lossReason with
      | none => some .noStatutoryLossReason
      | some _ =>
        match inp.targetRole with
        | .otherPriorParty => some .ineligibleTarget
        | .drawer | .acceptor =>
          let unpaid := unpaidBillAmountFen face inp.paidAmountFen
          if unpaid == 0 then
            some .noUnpaidAmount
          else
            some (.civilRestitutionClaim unpaid)

/-- 第 17–18 条联动入口：由第 17 条时效判定直接衔接第 18 条利益返还请求权。 -/
def evalBillLifecycle (lim : BillLimitationInput)
    (faceAmountFen : Option Nat) (paidAmountFen : Nat)
    (targetRole : RestitutionTargetRole) (hasDefectiveParticulars : Bool)
    : Option (BillLimitationStatus × RestitutionOutcome) :=
  match evalBillLimitation lim with
  | none => none
  | some status =>
    let active := status == .activeWithinPeriod || status == .notYetStarted
    let reason : Option BillRightLossReason :=
      if status == .extinguishedByLimitation then
        some .limitationExpired
      else if hasDefectiveParticulars then
        some .defectiveParticulars
      else
        none
    let restInput : RestitutionClaimInput :=
      { faceAmountFen := faceAmountFen
      , paidAmountFen := paidAmountFen
      , targetRole := targetRole
      , lossReason := reason
      , billRightStillActive := active && !hasDefectiveParticulars
      }
    match evalRestitutionClaim restInput with
    | none => none
    | some outcome => some (status, outcome)

/-! ## 四、全称定理、守恒定理与具体算例（第 17–18 条） -/

/-- 第 17 条：四项五档法定情形总数守恒为 5，且月数与平年整日近似严格对应。 -/
theorem art17_five_categories_months_and_days :
    allBillRightCategories.length = 5 ∧
    limitationMonths .drawerOrAcceptorMaturity = 24 ∧
    limitationMonths .sightDraftOrNoteIssue = 24 ∧
    limitationMonths .checkDrawerIssue = 6 ∧
    limitationMonths .recourseAgainstPrior = 6 ∧
    limitationMonths .reRecourseAgainstPrior = 3 ∧
    limitationDaysApprox .drawerOrAcceptorMaturity = 730 ∧
    limitationDaysApprox .sightDraftOrNoteIssue = 730 ∧
    limitationDaysApprox .checkDrawerIssue = 180 ∧
    limitationDaysApprox .recourseAgainstPrior = 180 ∧
    limitationDaysApprox .reRecourseAgainstPrior = 90 := by
  decide

/-- 第 17 条：五档票据权利时效呈现递减序关系（2 年 > 6 个月 > 3 个月）。 -/
theorem art17_limitation_hierarchy :
    limitationMonths .reRecourseAgainstPrior < limitationMonths .recourseAgainstPrior ∧
    limitationMonths .recourseAgainstPrior = limitationMonths .checkDrawerIssue ∧
    limitationMonths .checkDrawerIssue < limitationMonths .sightDraftOrNoteIssue ∧
    limitationMonths .sightDraftOrNoteIssue = limitationMonths .drawerOrAcceptorMaturity ∧
    limitationDaysApprox .reRecourseAgainstPrior < limitationDaysApprox .recourseAgainstPrior ∧
    limitationDaysApprox .checkDrawerIssue < limitationDaysApprox .drawerOrAcceptorMaturity := by
  decide

/-- 第 17 条：起算日缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art17_missing_start_returns_none (cat : BillRightCategory) (ex : Option Nat) :
    evalBillLimitation { category := cat, startDay := none, exerciseDay := ex } = none := by
  rfl

/-- 第 17 条：行使日缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art17_missing_exercise_returns_none (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation { category := cat, startDay := some s, exerciseDay := none } = none := by
  rfl

/-- 第 17 条：依期间次日起算规则，起算日当日不计入期间，状态为尚未进入期间。 -/
theorem art17_start_day_excluded (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation { category := cat, startDay := some s, exerciseDay := some s } =
      some .notYetStarted := by
  simp [evalBillLimitation]

/-- 第 17 条：起算次日（`s + 1`）对全部五类票据权利均落入有效期间内。 -/
theorem art17_next_day_timely (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation { category := cat, startDay := some s, exerciseDay := some (s + 1) } =
      some .activeWithinPeriod := by
  cases cat <;> simp [evalBillLimitation, limitationDaysApprox] <;> omega

/-- 第 17 条：届满当日（`s + span`）行使权利仍属有效。 -/
theorem art17_expiry_day_timely (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation
      { category := cat, startDay := some s, exerciseDay := some (s + limitationDaysApprox cat) } =
      some .activeWithinPeriod := by
  cases cat <;> simp [evalBillLimitation, limitationDaysApprox]

/-- 第 17 条：届满次日（`s + span + 1`）起票据权利因超过法定期限而消灭。 -/
theorem art17_after_expiry_extinguished (cat : BillRightCategory) (s : Nat) :
    evalBillLimitation
      { category := cat, startDay := some s, exerciseDay := some (s + limitationDaysApprox cat + 1) } =
      some .extinguishedByLimitation := by
  cases cat <;> simp [evalBillLimitation, limitationDaysApprox] <;> omega

/-- 第 17 条：任意落入 `(s, s + span]` 的行使日均判定有效，任意 `d > s + span` 均判定消灭。 -/
theorem art17_period_partition (cat : BillRightCategory) (s d : Nat) :
    (s < d ∧ d ≤ s + limitationDaysApprox cat →
      evalBillLimitation { category := cat, startDay := some s, exerciseDay := some d } =
        some .activeWithinPeriod) ∧
    (s + limitationDaysApprox cat < d →
      evalBillLimitation { category := cat, startDay := some s, exerciseDay := some d } =
        some .extinguishedByLimitation) := by
  constructor
  · intro h
    have h1 : ¬ d ≤ s := by omega
    have h2 : d ≤ s + limitationDaysApprox cat := h.2
    simp [evalBillLimitation, h1, h2]
  · intro h
    have h1 : ¬ d ≤ s := by
      cases cat <;> simp [limitationDaysApprox] at h ⊢ <;> omega
    have h2 : ¬ d ≤ s + limitationDaysApprox cat := by omega
    simp [evalBillLimitation, h1, h2]

/-- 第 18 条金额守恒：已支付票据金额不超过票面金额时，已支付与未支付金额之和恒等于票面金额。 -/
theorem art18_payment_conservation (face paid : Nat) (h : paid ≤ face) :
    paid + unpaidBillAmountFen face paid = face := by
  simp [unpaidBillAmountFen]
  omega

/-- 第 18 条：票面金额缺失（`none`）时返回 `none`，不静默归零。 -/
theorem art18_missing_face_returns_none (paid : Nat) (role : RestitutionTargetRole)
    (reason : Option BillRightLossReason) (active : Bool) :
    evalRestitutionClaim
      { faceAmountFen := none, paidAmountFen := paid, targetRole := role
      , lossReason := reason, billRightStillActive := active } = none := by
  rfl

/-- 第 18 条：票据权利仍在时效内有效时，不触发第 18 条民事利益返还请求权。 -/
theorem art18_active_bill_right_no_restitution (face paid : Nat) (role : RestitutionTargetRole)
    (reason : Option BillRightLossReason) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := reason, billRightStillActive := true } = some .billRightStillActive := by
  rfl

/-- 第 18 条：因超过票据权利时效丧失权利且存在未支付金额时，对出票人或承兑人成立利益返还请求权。 -/
theorem art18_expired_right_triggers_restitution (face paid : Nat) (h : paid < face)
    (role : RestitutionTargetRole) (hrole : role = .drawer ∨ role = .acceptor) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := some .limitationExpired, billRightStillActive := false } =
      some (.civilRestitutionClaim (face - paid)) := by
  rcases hrole with rfl | rfl <;>
    simp [evalRestitutionClaim, unpaidBillAmountFen] <;>
    omega

/-- 第 18 条：因票据记载事项欠缺丧失权利且存在未支付金额时，对出票人或承兑人同样成立利益返还请求权。 -/
theorem art18_defective_record_triggers_restitution (face paid : Nat) (h : paid < face)
    (role : RestitutionTargetRole) (hrole : role = .drawer ∨ role = .acceptor) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := some .defectiveParticulars, billRightStillActive := false } =
      some (.civilRestitutionClaim (face - paid)) := by
  rcases hrole with rfl | rfl <;>
    simp [evalRestitutionClaim, unpaidBillAmountFen] <;>
    omega

/-- 第 18 条：票据金额已全额支付时，无未支付票据金额，不成立利益返还请求权。 -/
theorem art18_fully_paid_no_restitution (face paid : Nat) (h : face ≤ paid)
    (role : RestitutionTargetRole) (hrole : role = .drawer ∨ role = .acceptor)
    (reason : BillRightLossReason) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := role
      , lossReason := some reason, billRightStillActive := false } =
      some .noUnpaidAmount := by
  rcases hrole with rfl | rfl <;>
    simp [evalRestitutionClaim, unpaidBillAmountFen] <;>
    omega

/-- 第 18 条：被请求人既非出票人亦非承兑人时，不负第 18 条利益返还义务。 -/
theorem art18_non_drawer_acceptor_no_restitution (face paid : Nat) (reason : BillRightLossReason) :
    evalRestitutionClaim
      { faceAmountFen := some face, paidAmountFen := paid, targetRole := .otherPriorParty
      , lossReason := some reason, billRightStillActive := false } =
      some .ineligibleTarget := by
  rfl

/-- 第 17 条具体算例：起算日为第 100 日时，汇票 2 年（730 日）、支票 6 个月（180 日）、
再追索权 3 个月（90 日）的起算当日、起算次日、届满当日与届满次日及缺失分支完整核验。 -/
theorem art17_five_categories_concrete :
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 100 } =
      some .notYetStarted ∧
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 101 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 830 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 } =
      some .extinguishedByLimitation ∧
    evalBillLimitation { category := .checkDrawerIssue, startDay := some 100, exerciseDay := some 280 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .checkDrawerIssue, startDay := some 100, exerciseDay := some 281 } =
      some .extinguishedByLimitation ∧
    evalBillLimitation { category := .reRecourseAgainstPrior, startDay := some 100, exerciseDay := some 190 } =
      some .activeWithinPeriod ∧
    evalBillLimitation { category := .reRecourseAgainstPrior, startDay := some 100, exerciseDay := some 191 } =
      some .extinguishedByLimitation ∧
    evalBillLimitation { category := .recourseAgainstPrior, startDay := none, exerciseDay := some 200 } =
      none := by
  decide

/-- 第 17–18 条联动具体算例：票面 100,000 元（10,000,000 分）已付 40,000 元的汇票，
第 830 日仍在时效内不触发第 18 条，第 831 日超过时效后对承兑人成立 60,000 元（6,000,000 分）利益返还请求权，
而对非出票人非承兑人的前手不成立。 -/
theorem art18_restitution_concrete :
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 830 }
      (some 10000000) 4000000 .acceptor false =
      some (.activeWithinPeriod, .billRightStillActive) ∧
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
      (some 10000000) 4000000 .acceptor false =
      some (.extinguishedByLimitation, .civilRestitutionClaim 6000000) ∧
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
      (some 10000000) 4000000 .otherPriorParty false =
      some (.extinguishedByLimitation, .ineligibleTarget) ∧
    evalBillLifecycle
      { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
      (some 10000000) 10000000 .drawer false =
      some (.extinguishedByLimitation, .noUnpaidAmount) := by
  decide

/-- Main.lean 演示输出入口：展示《票据法》第 17–18 条票据权利时效与利益返还算例。 -/
def demoOutput : IO Unit := do
  let day830 := evalBillLifecycle
    { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 830 }
    (some 10000000) 4000000 .acceptor false
  let day831 := evalBillLifecycle
    { category := .drawerOrAcceptorMaturity, startDay := some 100, exerciseDay := some 831 }
    (some 10000000) 4000000 .acceptor false
  IO.println ""
  IO.println "《票据法》第17-18条票据权利时效与利益返还请求权"
  IO.println s!"    - 四项五档法定情形数: {allBillRightCategories.length}"
  IO.println s!"    - 到期第100日汇票第830日(届满当日): {repr day830}"
  IO.println s!"    - 到期第100日汇票第831日(届满次日衔接第18条): {repr day831}"

end CnLaw.Semantics.BillLimitationPeriods
