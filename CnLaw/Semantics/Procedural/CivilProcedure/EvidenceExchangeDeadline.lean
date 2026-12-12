import Init

/-!
# CnLaw.Semantics.EvidenceExchangeDeadline — 《民事诉讼法》举证期限、延期申请与逾期提供证据程序分支语义建模

版本与口径：本模块依据外部官本《中华人民共和国民事诉讼法（2023 修正）》（中华人民共和国主席令第 11 号，2023 年 9 月 1 日通过，2024 年 1 月 1 日起施行，经聚法现行有效版本核对，暂未收录于仓库 `corpus/`，核对底本为 `batch5_fulltexts/civil_procedure_law.txt`）第六十八条，对法院确定举证期限、期限内确有困难申请适当延长以及逾期提供证据后责令说明理由、不予采纳或采纳并予以训诫/罚款的法定程序分支进行 Lean 4 正面核验。汉字条号在本模块注释中以阿拉伯数字第 68 条简称指代。

计量口径：本模块不涉货币金额；日期以日序号自然数表示，初始举证期限届满日、延期申请日、法院批准延长天数与当事人实际提交证据日均以 `Option Nat` 承载（`none` 表示尚未确定或未提交，不作推定）。期间计算口径与第 85 条及 `CivilTimeLimits.lean` 一致，本模块仅对既定届满日、批准延长天数与提交日作闭区间比较。

1. **法院确定举证期限与期限内延期申请**（第 68 条）：“人民法院根据当事人的主张和案件审理情况，确定当事人应当提供的证据及其期限。当事人在该期限内提供证据确有困难的，可以向人民法院申请延长期限，人民法院根据当事人的申请适当延长。”经证明：初始期限届满日或实际提交日缺失（`none`）时，不作推定，留待有权机关核定或者当事人另行主张后认定（`art68_missing_initial_deadline_returns_none`、`art68_missing_submission_day_returns_none`）；提出延期申请但申请日为 `none` 时，不作推定，留待有权机关核定或者当事人另行主张后认定（`art68_missing_extension_request_day_returns_none`）；在期限内确有困难并获法院批准延长时，有效举证期限单调不减（`art68_extension_monotonic`）；超过初始期限才申请延长的不产生延长效力（`art68_late_extension_request_no_effect`）；在有效举证期限内按期提交证据的，直接按期成立且不触发逾期说明或处罚程序（`art68_timely_submission_accepted`、`art68_timely_never_sanctioned`）。

2. **逾期提供证据的强制责令说明理由与三类法定说明状态**（第 68 条）：“当事人逾期提供证据的，人民法院应当责令其说明理由；拒不说明理由或者理由不成立的，人民法院根据不同情形可以不予采纳该证据，或者采纳该证据但予以训诫、罚款。”以 `OverdueExplanationStatus` 列举理由成立、拒不说明理由与理由不成立三种法定状态，证明编号覆盖 1 至 3 且彼此互斥（`art68_three_explanation_statuses_conserved`、`art68_explanation_status_number_injective`）；逾期提供证据且法院尚未责令说明理由或说明结果尚未核定时，均处于待责令说明状态，不得径行排除或处罚（`art68_overdue_requires_explanation_order`、`art68_overdue_missing_explanation_pending`）。

3. **理由成立与拒不说明/理由不成立的程序分流与互斥关系**（第 68 条）：经证明，逾期提供证据但理由成立的，予以采纳且不触发本条后段训诫或罚款（`art68_justified_overdue_no_sanction`）；拒不说明理由或者理由不成立的，触发本条后段处置分支，法院可不予采纳该证据（`art68_refused_or_unjustified_exclude`），或者采纳该证据但予以训诫、罚款（`art68_refused_or_unjustified_accept_with_sanction`）；且不予采纳与采纳并予以训诫/罚款彼此互斥，不予采纳不叠加本条后段采纳并处罚后果（`art68_excluded_never_imposes_sanction`）。

4. **具体算例**（第 68 条）：以法院确定初始举证期限于第 30 日届满为例，第 30 日提交按期成立，第 31 日提交即属逾期；以第 25 日提出确有困难的延长申请并获批 15 日为例，有效期限延至第 45 日，第 45 日提交按期成立，第 46 日提交即属逾期；第 31 日逾期才提出延期申请的不产生延长效力，第 35 日提交仍属逾期（`art68_deadline_and_extension_concrete`）。以逾期提交为例，未责令说明理由时处于待说明状态；经责令说明且理由成立则采纳无处罚；拒不说明理由而选择不予采纳则排除证据；理由不成立而选择采纳并罚款则采纳且触发罚款处置，并核验 `none` 情形（`art68_overdue_sanction_branches_concrete`）。

建模边界：仅建模第 68 条法定程序分支，不建模证据能力与证明力实体审查；不建模「确有困难」「适当延长」「理由成立」「不同情形」及具体训诫方式、罚款数额幅度的个案裁量，亦不建模司法解释中举证期限具体天数或失权细则，上述裁量事实由审理者认定。与仓库既有 `CnLaw/Semantics/Procedural/CivilProcedure/` 下各模块条文不重叠、分工互补。
-/

namespace CnLaw.Semantics.EvidenceExchangeDeadline

/-! ## 一、延期申请、说明理由状态与处置分支类型（第 68 条） -/

/-- 第 68 条：当事人在举证期限内提出延长期限申请的记录。 -/
structure ExtensionRequest where
  requestDay : Option Nat
  genuineDifficulty : Bool
  courtApprovedDays : Option Nat
  deriving Repr, DecidableEq

/-- 第 68 条：逾期提供证据后经人民法院责令说明理由的三种法定状态。 -/
inductive OverdueExplanationStatus where
  | justified
  | refusedToExplain
  | reasonNotEstablished
  deriving Repr, DecidableEq

/-- 三种说明理由状态编号（1 至 3）。 -/
def explanationStatusNumber : OverdueExplanationStatus → Nat
  | .justified => 1
  | .refusedToExplain => 2
  | .reasonNotEstablished => 3

/-- 三种说明理由状态全集。 -/
def allExplanationStatuses : List OverdueExplanationStatus :=
  [.justified, .refusedToExplain, .reasonNotEstablished]

/-- 第 68 条后段：拒不说明理由或者理由不成立时法院可选的法定处置分支。 -/
inductive SanctionChoice where
  | excludeEvidence
  | acceptWithAdmonition
  | acceptWithFine
  | acceptWithAdmonitionAndFine
  deriving Repr, DecidableEq

/-- 第 68 条：举证提交与逾期处置的法定程序结果。 -/
inductive EvidenceSubmissionOutcome where
  | timelySubmitted
  | overdueMustExplainPending
  | overdueAcceptedNoSanction
  | overdueExcluded
  | overdueAcceptedWithSanction (sanction : SanctionChoice)
  deriving Repr, DecidableEq

/-- 第 68 条：举证期限与逾期处置核验输入（关键日期均以 `Option Nat` 承载）。 -/
structure EvidenceSubmissionInput where
  initialDeadlineDay : Option Nat
  extension : Option ExtensionRequest
  submissionDay : Option Nat
  courtOrderedExplanation : Bool
  explanationStatus : Option OverdueExplanationStatus
  courtSanctionChoice : Option SanctionChoice
  deriving Repr, DecidableEq

/-! ## 二、有效举证期限计算与程序分支判定（第 68 条） -/

/-- 第 68 条：“当事人在该期限内提供证据确有困难的，可以向人民法院申请延长期限，人民法院根据当事人的申请适当延长。”
在初始期限内申请且确有困难并获法院批准延长天数时，有效期限为 `initialDeadline + ext`；提出申请但申请日缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def effectiveDeadline (initialDeadline : Nat) (extReq : Option ExtensionRequest) : Option Nat :=
  match extReq with
  | none => some initialDeadline
  | some req =>
    match req.requestDay with
    | none => none
    | some rd =>
      if rd ≤ initialDeadline && req.genuineDifficulty then
        match req.courtApprovedDays with
        | some ext => some (initialDeadline + ext)
        | none => some initialDeadline
      else
        some initialDeadline

/-- 第 68 条后段：判定说明理由状态是否触发“拒不说明理由或者理由不成立”处置分支。 -/
def triggersSanctionBranch : OverdueExplanationStatus → Bool
  | .justified => false
  | .refusedToExplain => true
  | .reasonNotEstablished => true

/-- 判定程序结果是否包含第 68 条后段训诫或罚款处置。 -/
def outcomeImposesSanction : EvidenceSubmissionOutcome → Bool
  | .overdueAcceptedWithSanction _ => true
  | _ => false

/-- 第 68 条：举证期限与逾期提供证据程序分支判定；关键日期或待定处置缺失时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
def evalEvidenceSubmission (inp : EvidenceSubmissionInput) : Option EvidenceSubmissionOutcome :=
  match inp.initialDeadlineDay, inp.submissionDay with
  | some initD, some subD =>
    match effectiveDeadline initD inp.extension with
    | none => none
    | some effD =>
      if subD ≤ effD then
        some .timelySubmitted
      else if !inp.courtOrderedExplanation then
        some .overdueMustExplainPending
      else
        match inp.explanationStatus with
        | none => some .overdueMustExplainPending
        | some .justified => some .overdueAcceptedNoSanction
        | some .refusedToExplain | some .reasonNotEstablished =>
          match inp.courtSanctionChoice with
          | none => none
          | some .excludeEvidence => some .overdueExcluded
          | some s => some (.overdueAcceptedWithSanction s)
  | _, _ => none

/-! ## 三、状态计数定理、程序互斥关系与具体算例（第 68 条） -/

/-- 状态计数算例（第 68 条）：逾期说明理由状态共 3 类，编号严格对应 1 至 3。 -/
theorem art68_three_explanation_statuses_conserved :
    allExplanationStatuses.length = 3 ∧
    allExplanationStatuses.map explanationStatusNumber = [1, 2, 3] := by
  decide

/-- 互斥定理（第 68 条）：不同说明理由状态的编号互不相同。 -/
theorem art68_explanation_status_number_injective (s1 s2 : OverdueExplanationStatus)
    (h : explanationStatusNumber s1 = explanationStatusNumber s2) : s1 = s2 := by
  cases s1 <;> cases s2 <;> simp [explanationStatusNumber] at h <;> rfl

/-- 缺失保留定理（第 68 条）：初始举证期限届满日缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art68_missing_initial_deadline_returns_none (inp : EvidenceSubmissionInput)
    (h : inp.initialDeadlineDay = none) :
    evalEvidenceSubmission inp = none := by
  simp [evalEvidenceSubmission, h]

/-- 缺失保留定理（第 68 条）：当事人实际提交证据日缺失（`none`）时不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art68_missing_submission_day_returns_none (inp : EvidenceSubmissionInput)
    (h : inp.submissionDay = none) :
    evalEvidenceSubmission inp = none := by
  cases hi : inp.initialDeadlineDay <;> simp [evalEvidenceSubmission, hi, h]

/-- 缺失保留定理（第 68 条）：提出延期申请但申请日为 `none` 时，有效期限不作推定，留待有权机关核定或者当事人另行主张后认定。 -/
theorem art68_missing_extension_request_day_returns_none (initD : Nat) (req : ExtensionRequest)
    (h : req.requestDay = none) :
    effectiveDeadline initD (some req) = none := by
  simp [effectiveDeadline, h]

/-- 单调性定理（第 68 条）：任意已核定的有效举证期限均不早于初始举证期限。 -/
theorem art68_extension_monotonic (initD effD : Nat) (extReq : Option ExtensionRequest)
    (h : effectiveDeadline initD extReq = some effD) :
    initD ≤ effD := by
  cases extReq with
  | none =>
    simp [effectiveDeadline] at h
    omega
  | some req =>
    cases hrd : req.requestDay with
    | none => simp [effectiveDeadline, hrd] at h
    | some rd =>
      simp only [effectiveDeadline, hrd] at h
      by_cases hcond : (decide (rd ≤ initD) && req.genuineDifficulty) = true
      · simp only [hcond, ↓reduceIte] at h
        cases happ : req.courtApprovedDays with
        | none =>
          simp [happ] at h
          omega
        | some ext =>
          simp [happ] at h
          omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        injection h with heq
        omega

/-- 规则定理（第 68 条）：超过初始举证期限才提出延期申请的，不产生延长效力。 -/
theorem art68_late_extension_request_no_effect (initD rd : Nat) (req : ExtensionRequest)
    (hrd : req.requestDay = some rd) (hlate : initD < rd) :
    effectiveDeadline initD (some req) = some initD := by
  have hnot : ¬ (rd ≤ initD) := by omega
  simp [effectiveDeadline, hrd, hnot]

/-- 规则定理（第 68 条）：在有效举证期限内提交证据的，按期成立。 -/
theorem art68_timely_submission_accepted (inp : EvidenceSubmissionInput) (initD effD subD : Nat)
    (hi : inp.initialDeadlineDay = some initD) (hs : inp.submissionDay = some subD)
    (heff : effectiveDeadline initD inp.extension = some effD) (hle : subD ≤ effD) :
    evalEvidenceSubmission inp = some .timelySubmitted := by
  simp [evalEvidenceSubmission, hi, hs, heff, hle]

/-- 程序互斥定理（第 68 条）：按期提供证据永不触发第 68 条后段训诫或罚款处置。 -/
theorem art68_timely_never_sanctioned :
    outcomeImposesSanction .timelySubmitted = false := by
  decide

/-- 规则定理（第 68 条）：逾期提供证据但法院尚未责令说明理由时，处于待责令说明状态。 -/
theorem art68_overdue_requires_explanation_order (inp : EvidenceSubmissionInput)
    (initD effD subD : Nat)
    (hi : inp.initialDeadlineDay = some initD) (hs : inp.submissionDay = some subD)
    (heff : effectiveDeadline initD inp.extension = some effD) (hgt : effD < subD)
    (hord : inp.courtOrderedExplanation = false) :
    evalEvidenceSubmission inp = some .overdueMustExplainPending := by
  have hnot : ¬ (subD ≤ effD) := by omega
  simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord]

/-- 规则定理（第 68 条）：已责令说明理由但说明结果尚未核定时，维持待说明状态。 -/
theorem art68_overdue_missing_explanation_pending (inp : EvidenceSubmissionInput)
    (initD effD subD : Nat)
    (hi : inp.initialDeadlineDay = some initD) (hs : inp.submissionDay = some subD)
    (heff : effectiveDeadline initD inp.extension = some effD) (hgt : effD < subD)
    (hord : inp.courtOrderedExplanation = true) (hexp : inp.explanationStatus = none) :
    evalEvidenceSubmission inp = some .overdueMustExplainPending := by
  have hnot : ¬ (subD ≤ effD) := by omega
  simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp]

/-- 规则定理（第 68 条）：逾期提供证据经责令说明且理由成立的，予以采纳且不触发本条后段处罚。 -/
theorem art68_justified_overdue_no_sanction (inp : EvidenceSubmissionInput)
    (initD effD subD : Nat)
    (hi : inp.initialDeadlineDay = some initD) (hs : inp.submissionDay = some subD)
    (heff : effectiveDeadline initD inp.extension = some effD) (hgt : effD < subD)
    (hord : inp.courtOrderedExplanation = true) (hexp : inp.explanationStatus = some .justified) :
    evalEvidenceSubmission inp = some .overdueAcceptedNoSanction := by
  have hnot : ¬ (subD ≤ effD) := by omega
  simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp]

/-- 规则定理（第 68 条）：拒不说明理由或者理由不成立且法院选择不予采纳时，该证据不予采纳。 -/
theorem art68_refused_or_unjustified_exclude (inp : EvidenceSubmissionInput)
    (initD effD subD : Nat) (st : OverdueExplanationStatus)
    (hi : inp.initialDeadlineDay = some initD) (hs : inp.submissionDay = some subD)
    (heff : effectiveDeadline initD inp.extension = some effD) (hgt : effD < subD)
    (hord : inp.courtOrderedExplanation = true) (hexp : inp.explanationStatus = some st)
    (htrig : triggersSanctionBranch st = true)
    (hch : inp.courtSanctionChoice = some .excludeEvidence) :
    evalEvidenceSubmission inp = some .overdueExcluded := by
  have hnot : ¬ (subD ≤ effD) := by omega
  cases st with
  | justified => simp [triggersSanctionBranch] at htrig
  | refusedToExplain => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]
  | reasonNotEstablished => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]

/-- 规则定理（第 68 条）：拒不说明理由或者理由不成立且法院选择采纳并处罚时，采纳该证据并予以训诫或罚款。 -/
theorem art68_refused_or_unjustified_accept_with_sanction (inp : EvidenceSubmissionInput)
    (initD effD subD : Nat) (st : OverdueExplanationStatus) (sc : SanctionChoice)
    (hi : inp.initialDeadlineDay = some initD) (hs : inp.submissionDay = some subD)
    (heff : effectiveDeadline initD inp.extension = some effD) (hgt : effD < subD)
    (hord : inp.courtOrderedExplanation = true) (hexp : inp.explanationStatus = some st)
    (htrig : triggersSanctionBranch st = true)
    (hch : inp.courtSanctionChoice = some sc) (hne : sc ≠ .excludeEvidence) :
    evalEvidenceSubmission inp = some (.overdueAcceptedWithSanction sc) := by
  have hnot : ¬ (subD ≤ effD) := by omega
  cases st with
  | justified => simp [triggersSanctionBranch] at htrig
  | refusedToExplain =>
    cases sc with
    | excludeEvidence => exact absurd rfl hne
    | acceptWithAdmonition => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]
    | acceptWithFine => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]
    | acceptWithAdmonitionAndFine => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]
  | reasonNotEstablished =>
    cases sc with
    | excludeEvidence => exact absurd rfl hne
    | acceptWithAdmonition => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]
    | acceptWithFine => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]
    | acceptWithAdmonitionAndFine => simp [evalEvidenceSubmission, hi, hs, heff, hnot, hord, hexp, hch]

/-- 互斥关系（第 68 条）：不予采纳该证据与采纳并予以训诫/罚款彼此互斥，不予采纳不叠加采纳并处罚后果。 -/
theorem art68_excluded_never_imposes_sanction :
    outcomeImposesSanction .overdueExcluded = false ∧
    outcomeImposesSanction (.overdueAcceptedWithSanction .acceptWithAdmonition) = true ∧
    outcomeImposesSanction (.overdueAcceptedWithSanction .acceptWithFine) = true := by
  decide

/-- 具体算例（第 68 条）：初始期限第 30 日届满、第 25 日合规获批延长 15 日至第 45 日以及第 31 日逾期申请延期无效的两态核验。 -/
theorem art68_deadline_and_extension_concrete :
    let validExt : ExtensionRequest :=
      { requestDay := some 25, genuineDifficulty := true, courtApprovedDays := some 15 }
    let lateExt : ExtensionRequest :=
      { requestDay := some 31, genuineDifficulty := true, courtApprovedDays := some 15 }
    effectiveDeadline 30 none = some 30 ∧
    effectiveDeadline 30 (some validExt) = some 45 ∧
    effectiveDeadline 30 (some lateExt) = some 30 ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := none, submissionDay := some 30
      , courtOrderedExplanation := false, explanationStatus := none, courtSanctionChoice := none }
      = some .timelySubmitted ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := none, submissionDay := some 31
      , courtOrderedExplanation := false, explanationStatus := none, courtSanctionChoice := none }
      = some .overdueMustExplainPending ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := some validExt, submissionDay := some 45
      , courtOrderedExplanation := false, explanationStatus := none, courtSanctionChoice := none }
      = some .timelySubmitted ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := some validExt, submissionDay := some 46
      , courtOrderedExplanation := false, explanationStatus := none, courtSanctionChoice := none }
      = some .overdueMustExplainPending ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := some lateExt, submissionDay := some 35
      , courtOrderedExplanation := false, explanationStatus := none, courtSanctionChoice := none }
      = some .overdueMustExplainPending := by
  decide

/-- 具体算例（第 68 条）：逾期提交后责令说明理由、理由成立无处罚、拒不说明不予采纳、理由不成立采纳并罚款及 `none` 分支核验。 -/
theorem art68_overdue_sanction_branches_concrete :
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := none, submissionDay := some 31
      , courtOrderedExplanation := true, explanationStatus := some .justified
      , courtSanctionChoice := none }
      = some .overdueAcceptedNoSanction ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := none, submissionDay := some 31
      , courtOrderedExplanation := true, explanationStatus := some .refusedToExplain
      , courtSanctionChoice := some .excludeEvidence }
      = some .overdueExcluded ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := none, submissionDay := some 31
      , courtOrderedExplanation := true, explanationStatus := some .reasonNotEstablished
      , courtSanctionChoice := some .acceptWithFine }
      = some (.overdueAcceptedWithSanction .acceptWithFine) ∧
    evalEvidenceSubmission
      { initialDeadlineDay := some 30, extension := none, submissionDay := some 31
      , courtOrderedExplanation := true, explanationStatus := some .refusedToExplain
      , courtSanctionChoice := none }
      = none ∧
    evalEvidenceSubmission
      { initialDeadlineDay := none, extension := none, submissionDay := some 31
      , courtOrderedExplanation := false, explanationStatus := none
      , courtSanctionChoice := none }
      = none := by
  decide

/-- Main.lean 演示输出入口：展示第 68 条举证期限延长与逾期提供证据程序分支算例。 -/
def demoOutput : IO Unit := do
  let validExt : ExtensionRequest :=
    { requestDay := some 25, genuineDifficulty := true, courtApprovedDays := some 15 }
  let overdueFine : EvidenceSubmissionInput :=
    { initialDeadlineDay := some 30, extension := none, submissionDay := some 31
    , courtOrderedExplanation := true, explanationStatus := some .reasonNotEstablished
    , courtSanctionChoice := some .acceptWithFine }
  IO.println ""
  IO.println "《民事诉讼法（2023修正）》第68条举证期限与逾期提供证据程序分支"
  IO.println s!"    - 初始第30日获批延长15日后有效期限: {repr (effectiveDeadline 30 (some validExt))}"
  IO.println s!"    - 第31日逾期提交且理由不成立(采纳并罚款): {repr (evalEvidenceSubmission overdueFine)}"

end CnLaw.Semantics.EvidenceExchangeDeadline
