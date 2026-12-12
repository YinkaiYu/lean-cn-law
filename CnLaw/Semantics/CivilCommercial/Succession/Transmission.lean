import CnLaw.Generated.CivilCommercial.CivilCodeSuccession
import CnLaw.Generated.CivilCommercial.CivilCodeSuccessionInterp1

/-!
# 转继承与受遗赠权利转移

民法典第1152条、继承编解释（一）第38条。
分别判断应继承遗产的转移与已经接受遗赠的权利转移。
接受表示的法律效力、继承资格及遗嘱安排由外部核定。
不计算第1124条期限，不处理代位继承、遗嘱效力及份额。
-/

namespace CnLaw.Semantics.SuccessionTransmission

/-- 事件先后关系。same 指已确定同时发生，而非仅发生于同日。
undetermined 指事件已确认但先后未明；missing 指必要事实缺证。 -/
inductive EventOrder where
  | before
  | same
  | after
  | undetermined
  | missing
  deriving DecidableEq, Repr

/-- 原继承开始相对于中间继受人死亡的时间关系。 -/
inductive OpeningDeath where
  | comparison (openingToDeath : EventOrder)
  | notOpened
  | beneficiaryAlive
  deriving DecidableEq, Repr

/-- 以中间继受人死亡时为判断节点。
recorded 比较死亡与相关遗产分割的先后。
undividedAtDeath 为已经确认死亡时尚未分割，不是分割事实缺证。 -/
inductive DivisionEvidence where
  | undividedAtDeath
  | recorded (deathToDivision : EventOrder)
  | missing
  deriving DecidableEq, Repr

/-- 继承人截至死亡时是否已经有效放弃继承。 -/
inductive WaiverEvidence where
  | notWaived
  | waived
  | missing
  deriving DecidableEq, Repr

/-- 仅用于第1152条，指已经核定的适用性遗嘱安排。 -/
inductive Arrangement where
  | noneApplicable
  | otherArrangement
  | missing
  deriving DecidableEq, Repr

/-- 已记录的接受表示须由外部核定其法律效力要件，
本模块另行核对表示与继承开始、死亡的先后。
noEffectiveAcceptance 是已确认无有效接受表示，不是单纯缺证。 -/
inductive AcceptanceEvidence where
  | acceptanceRecorded (openingToAcceptance acceptanceToDeath : EventOrder)
  | noEffectiveAcceptance
  | missing
  deriving DecidableEq, Repr

inductive Gate where
  | met
  | notMet
  | orderUnclear
  | missing
  deriving DecidableEq, Repr

/-- 两条规范路径的不同转移对象。
notTriggered 仅表示本专题相应规范路径不成立。 -/
inductive Outcome where
  | estateToHeirs
  | acceptedLegacyRightToHeirs
  | testamentaryException
  | notTriggered
  | orderUnclear
  | needsEvidence
  deriving DecidableEq, Repr

def strictlyBefore : EventOrder → Gate
  | .before => .met
  | .same | .after => .notMet
  | .undetermined => .orderUnclear
  | .missing => .missing

/-- 合取条件：确定不满足优先；其次缺证，再次顺序未明。 -/
def both : Gate → Gate → Gate
  | .notMet, _ => .notMet
  | _, .notMet => .notMet
  | .missing, _ => .missing
  | _, .missing => .missing
  | .orderUnclear, _ => .orderUnclear
  | _, .orderUnclear => .orderUnclear
  | .met, .met => .met

def openingGate : OpeningDeath → Gate
  | .comparison r => strictlyBefore r
  | .notOpened | .beneficiaryAlive => .notMet

def divisionGate : DivisionEvidence → Gate
  | .undividedAtDeath => .met
  | .recorded r => strictlyBefore r
  | .missing => .missing

/-- 两条路径共用的时间窗口：继承开始后、遗产分割前死亡。 -/
def window (o : OpeningDeath) (d : DivisionEvidence) : Gate :=
  both (openingGate o) (divisionGate d)

def waiverGate : WaiverEvidence → Gate
  | .notWaived => .met
  | .waived => .notMet
  | .missing => .missing

def acceptanceGate : AcceptanceEvidence → Gate
  | .acceptanceRecorded x y => both (strictlyBefore x) (strictlyBefore y)
  | .noEffectiveAcceptance => .notMet
  | .missing => .missing

def heirOutcome : Gate → Arrangement → Outcome
  | .notMet, _ => .notTriggered
  | .missing, _ => .needsEvidence
  | .orderUnclear, _ => .orderUnclear
  | .met, .noneApplicable => .estateToHeirs
  | .met, .otherArrangement => .testamentaryException
  | .met, .missing => .needsEvidence

def legacyOutcome : Gate → Outcome
  | .met => .acceptedLegacyRightToHeirs
  | .notMet => .notTriggered
  | .orderUnclear => .orderUnclear
  | .missing => .needsEvidence

/-- 民法典第1152条：中间继承人应当继承的遗产转给其继承人。
遗嘱另有安排时排除本条默认转移，不进一步决定归属。 -/
def heirTransmission (o : OpeningDeath) (d : DivisionEvidence)
    (w : WaiverEvidence) (a : Arrangement) : Outcome :=
  heirOutcome (both (window o d) (waiverGate w)) a

/-- 继承编解释（一）第38条：中间受遗赠人接受遗赠的权利
转移给其继承人，不机械引入第1152条遗嘱例外。 -/
def legacyTransmission (o : OpeningDeath) (d : DivisionEvidence)
    (a : AcceptanceEvidence) : Outcome :=
  legacyOutcome (both (window o d) (acceptanceGate a))

/-! ## 全称定理：证据与时间条件 -/

theorem strictly_before_iff (r : EventOrder) :
    strictlyBefore r = .met ↔ r = .before := by
  cases r <;> decide

theorem both_met_iff (a b : Gate) :
    both a b = .met ↔ a = .met ∧ b = .met := by
  cases a <;> cases b <;> decide

theorem both_not_met_iff (a b : Gate) :
    both a b = .notMet ↔ a = .notMet ∨ b = .notMet := by
  cases a <;> cases b <;> decide

theorem both_comm (a b : Gate) :
    both a b = both b a := by
  cases a <;> cases b <;> rfl

theorem both_pending_priority (g : Gate) :
    both .missing g =
      (if g = .notMet then .notMet else .missing) ∧
    both .orderUnclear g =
      (if g = .notMet then .notMet
       else if g = .missing then .missing else .orderUnclear) := by
  cases g <;> decide

theorem opening_met_iff (o : OpeningDeath) :
    openingGate o = .met ↔ o = .comparison .before := by
  cases o with
  | comparison r => cases r <;> decide
  | notOpened => decide
  | beneficiaryAlive => decide

theorem division_met_iff (d : DivisionEvidence) :
    divisionGate d = .met ↔
      d = .undividedAtDeath ∨ d = .recorded .before := by
  cases d with
  | undividedAtDeath => decide
  | recorded r => cases r <;> decide
  | missing => decide

theorem window_met_iff (o : OpeningDeath) (d : DivisionEvidence) :
    window o d = .met ↔
      o = .comparison .before ∧
      (d = .undividedAtDeath ∨ d = .recorded .before) := by
  simp only [window, both_met_iff, opening_met_iff, division_met_iff]

theorem waiver_met_iff (w : WaiverEvidence) :
    waiverGate w = .met ↔ w = .notWaived := by
  cases w <;> decide

theorem acceptance_met_iff (a : AcceptanceEvidence) :
    acceptanceGate a = .met ↔
      a = .acceptanceRecorded .before .before := by
  cases a with
  | acceptanceRecorded x y => cases x <;> cases y <;> decide
  | noEffectiveAcceptance => decide
  | missing => decide

/-! ## 全称定理：规范效果 -/

theorem heir_outcome_transfer_iff (g : Gate) (a : Arrangement) :
    heirOutcome g a = .estateToHeirs ↔
      g = .met ∧ a = .noneApplicable := by
  cases g <;> cases a <;> decide

theorem heir_outcome_exception_iff (g : Gate) (a : Arrangement) :
    heirOutcome g a = .testamentaryException ↔
      g = .met ∧ a = .otherArrangement := by
  cases g <;> cases a <;> decide

theorem legacy_outcome_transfer_iff (g : Gate) :
    legacyOutcome g = .acceptedLegacyRightToHeirs ↔
      g = .met := by
  cases g <;> decide

/-- 第1152条默认转移的完整充要条件。 -/
theorem heir_transfer_iff (o : OpeningDeath) (d : DivisionEvidence)
    (w : WaiverEvidence) (a : Arrangement) :
    heirTransmission o d w a = .estateToHeirs ↔
      o = .comparison .before ∧
      (d = .undividedAtDeath ∨ d = .recorded .before) ∧
      w = .notWaived ∧ a = .noneApplicable := by
  simp only [heirTransmission, heir_outcome_transfer_iff, both_met_iff,
    window_met_iff, waiver_met_iff, and_assoc]

/-- 第1152条遗嘱例外须建立在其他转移条件满足的基础上。 -/
theorem heir_exception_iff (o : OpeningDeath) (d : DivisionEvidence)
    (w : WaiverEvidence) (a : Arrangement) :
    heirTransmission o d w a = .testamentaryException ↔
      o = .comparison .before ∧
      (d = .undividedAtDeath ∨ d = .recorded .before) ∧
      w = .notWaived ∧ a = .otherArrangement := by
  simp only [heirTransmission, heir_outcome_exception_iff, both_met_iff,
    window_met_iff, waiver_met_iff, and_assoc]

/-- 解释（一）第38条转移接受遗赠的权利的完整充要条件。 -/
theorem legacy_transfer_iff (o : OpeningDeath) (d : DivisionEvidence)
    (a : AcceptanceEvidence) :
    legacyTransmission o d a = .acceptedLegacyRightToHeirs ↔
      o = .comparison .before ∧
      (d = .undividedAtDeath ∨ d = .recorded .before) ∧
      a = .acceptanceRecorded .before .before := by
  simp only [legacyTransmission, legacy_outcome_transfer_iff,
    both_met_iff, window_met_iff, acceptance_met_iff, and_assoc]

/-- 尚未分割与已经核实分割发生于死亡之后，
对两条路径的死亡时点判断等价。 -/
theorem division_representations_equivalent
    (o : OpeningDeath) (w : WaiverEvidence) (a : Arrangement)
    (l : AcceptanceEvidence) :
    heirTransmission o .undividedAtDeath w a =
      heirTransmission o (.recorded .before) w a ∧
    legacyTransmission o .undividedAtDeath l =
      legacyTransmission o (.recorded .before) l := by
  exact ⟨rfl, rfl⟩

theorem heir_never_legacy (o : OpeningDeath) (d : DivisionEvidence)
    (w : WaiverEvidence) (a : Arrangement) :
    heirTransmission o d w a ≠ .acceptedLegacyRightToHeirs := by
  unfold heirTransmission
  generalize both (window o d) (waiverGate w) = g
  cases g <;> cases a <;> decide

theorem legacy_never_heir_outcome (o : OpeningDeath)
    (d : DivisionEvidence) (a : AcceptanceEvidence) :
    legacyTransmission o d a ≠ .estateToHeirs ∧
    legacyTransmission o d a ≠ .testamentaryException := by
  unfold legacyTransmission
  generalize both (window o d) (acceptanceGate a) = g
  cases g <;> decide

/-! ## 可执行边界反例 -/

/-- 先亡、同时死亡、未开始、仍生存及分割顺序边界。 -/
theorem chronology_boundaries :
    window (.comparison .after) .undividedAtDeath = .notMet ∧
    window (.comparison .same) .undividedAtDeath = .notMet ∧
    window .notOpened .undividedAtDeath = .notMet ∧
    window .beneficiaryAlive .undividedAtDeath = .notMet ∧
    window (.comparison .before) (.recorded .after) = .notMet ∧
    window (.comparison .before) (.recorded .same) = .notMet ∧
    window (.comparison .before) (.recorded .before) = .met ∧
    window (.comparison .before) .undividedAtDeath = .met := by
  decide

/-- 接受表示必须发生于原继承开始之后、中间受遗赠人死亡之前。 -/
theorem acceptance_chronology_boundaries :
    let o := OpeningDeath.comparison .before
    let d := DivisionEvidence.undividedAtDeath
    legacyTransmission o d (.acceptanceRecorded .after .before) =
      .notTriggered ∧
    legacyTransmission o d (.acceptanceRecorded .same .before) =
      .notTriggered ∧
    legacyTransmission o d (.acceptanceRecorded .before .same) =
      .notTriggered ∧
    legacyTransmission o d (.acceptanceRecorded .before .after) =
      .notTriggered ∧
    legacyTransmission o d (.acceptanceRecorded .before .before) =
      .acceptedLegacyRightToHeirs := by
  decide

/-- 未知顺序和缺证不能直接推导转移，亦不等于已确认不满足。 -/
theorem evidence_boundaries :
    let o := OpeningDeath.comparison .before
    let d := DivisionEvidence.undividedAtDeath
    let l := AcceptanceEvidence.acceptanceRecorded .before .before
    heirTransmission (.comparison .undetermined) d .notWaived .noneApplicable =
      .orderUnclear ∧
    heirTransmission (.comparison .missing) d .notWaived .noneApplicable =
      .needsEvidence ∧
    heirTransmission o d .missing .noneApplicable = .needsEvidence ∧
    heirTransmission o d .notWaived .missing = .needsEvidence ∧
    legacyTransmission o (.recorded .undetermined) l = .orderUnclear ∧
    legacyTransmission o .missing l = .needsEvidence ∧
    legacyTransmission o d .missing = .needsEvidence ∧
    legacyTransmission o d (.acceptanceRecorded .before .undetermined) =
      .orderUnclear ∧
    legacyTransmission o d (.acceptanceRecorded .missing .before) =
      .needsEvidence ∧
    heirTransmission (.comparison .undetermined) d .waived .missing =
      .notTriggered ∧
    legacyTransmission o .missing .noEffectiveAcceptance =
      .notTriggered := by
  decide

/-- 分别改变放弃事实、接受事实和遗嘱安排，
不得将继承人的未放弃替换为受遗赠人的积极接受，反之亦然。 -/
theorem role_and_exception_boundaries :
    let o := OpeningDeath.comparison .before
    let d := DivisionEvidence.undividedAtDeath
    let l := AcceptanceEvidence.acceptanceRecorded .before .before
    heirTransmission o d .notWaived .noneApplicable = .estateToHeirs ∧
    legacyTransmission o d .noEffectiveAcceptance = .notTriggered ∧
    heirTransmission o d .waived .noneApplicable = .notTriggered ∧
    legacyTransmission o d l = .acceptedLegacyRightToHeirs ∧
    heirTransmission o d .notWaived .otherArrangement =
      .testamentaryException ∧
    heirTransmission o d .waived .otherArrangement = .notTriggered ∧
    heirTransmission o d .missing .otherArrangement = .needsEvidence := by
  decide

end CnLaw.Semantics.SuccessionTransmission
