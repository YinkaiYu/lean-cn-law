import CnLawNational.S.Administrative.S036

/-!
行政复议法第 30、31、88 条及实施条例第 28 条。限 2026-07-01 起通过指定互联网
渠道申请的案件。初次收件日取到达特定系统之日。日期为外部核定的工作日序号，
不计起算当日。同日事件顺序、送达与补正提交日期已核实。仅建模一轮补正。
-/
namespace CnLaw.Semantics.ReconsiderationCorrection
open CnLawNational.S.Administrative.S036

theorem sources_live :
    ([⟨s_30, "1", some 0⟩, ⟨s_30, "2", some 1⟩, ⟨s_30, "3", some 2⟩,
      ⟨s_31, "1", some 0⟩, ⟨s_31, "2", some 1⟩, ⟨s_31, "3", some 2⟩,
      ⟨s_88, "1", some 0⟩, ⟨s_88, "2", some 1⟩] : List Loc).all Loc.inForce = true := by
  decide

/-- 仅检查实施条例第 28 条第 2 款禁止另索纸质材料的情形。 -/
def paperViolation (meetsRequirements demandsPaper : Bool) : Bool :=
  meetsRequirements && demandsPaper

theorem paper_iff (qualified request) :
    paperViolation qualified request = true ↔ qualified = true ∧ request = true := by
  simp [paperViolation]

structure Materials where
  incomplete : Bool
  unclear : Bool
  /-- 无法判断是否符合第 30 条第 1 款。 -/
  blocked : Bool

def requiresCorrection (m : Materials) : Bool :=
  (m.incomplete || m.unclear) && m.blocked

theorem trigger_iff (m) : requiresCorrection m = true ↔
    (m.incomplete = true ∨ m.unclear = true) ∧ m.blocked = true := by
  simp [requiresCorrection]

/-- 已能判断受理条件时，分别录入第 30 条第 1 款七项核定结果。 -/
structure Criteria where
  parties : Bool
  interest : Bool
  requestAndReasons : Bool
  timely : Bool
  inScope : Bool
  jurisdiction : Bool
  noPriorAcceptance : Bool

inductive Duty where
  | accept | refuseWithReasons | refuseWithReasonsAndIdentifyAuthority
  deriving DecidableEq

def duty (c : Criteria) : Duty :=
  if !c.jurisdiction then .refuseWithReasonsAndIdentifyAuthority
  else if c.parties && c.interest && c.requestAndReasons && c.timely && c.inScope &&
      c.noPriorAcceptance then .accept
  else .refuseWithReasons

theorem accept_iff (c) : duty c = .accept ↔
    c.parties = true ∧ c.interest = true ∧ c.requestAndReasons = true ∧ c.timely = true ∧
    c.inScope = true ∧ c.jurisdiction = true ∧ c.noPriorAcceptance = true := by
  simp [duty]
  grind

theorem must_identify (c) :
    duty c = .refuseWithReasonsAndIdentifyAuthority ↔ c.jurisdiction = false := by
  simp [duty]
  grind

structure Notice where
  /-- 依法核定的机关通知日，与申请人实际收件日分列。 -/
  notified : Nat
  written : Bool
  allItemsAtOnce : Bool
  delivered : Nat

def noticeOK (arrival : Nat) (n : Notice) : Bool :=
  n.written && n.allItemsAtOnce &&
    decide (arrival ≤ n.notified ∧ n.notified ≤ arrival + 5 ∧ n.notified ≤ n.delivered)

theorem notice_iff (a n) : noticeOK a n = true ↔
    n.written = true ∧ n.allItemsAtOnce = true ∧ a ≤ n.notified ∧
    n.notified ≤ a + 5 ∧ n.notified ≤ n.delivered := by simp [noticeOK, and_assoc]

theorem notice_edge (a lag) :
    noticeOK a ⟨a + 5,true,true,a + 5 + lag⟩ = true ∧
    noticeOK a ⟨a + 6,true,true,a + 6 + lag⟩ = false := by
  simp [noticeOK]

inductive Cause where
  | noGoodCause
  /-- 已有正当理由不能按期补正，但未确定获准延期。 -/
  | goodCause
  | unknown
  /-- 有正当理由且已获准的合理延长期限，输入核定后的新末日。 -/
  | extended (through : Nat)
  deriving DecidableEq

def due (delivered : Nat) : Cause → Option Nat
  | .extended d => if delivered + 10 < d then some d else none
  | _ => some (delivered + 10)

theorem bad_extension_iff (r c) :
    due r c = none ↔ ∃ d, c = .extended d ∧ d ≤ r + 10 := by
  cases c <;> simp [due]

inductive Progress where
  | outstanding (asOf : Nat)
  | submitted (day : Nat) (agencyReceipt : Option Nat)

def chronological (r : Nat) : Progress → Bool
  | .outstanding t => decide (r ≤ t)
  | .submitted s received => decide (r ≤ s) && received.all (fun d => decide (s ≤ d))

inductive Stage where
  | ordinaryReview (endDay : Nat)
  | checkMaterials | checkNotice | checkDates | checkExtension
  | stillOpen (endDay : Nat)
  | abandonmentAndRecord | checkOverdue
  | inTransit
  | renewedReview (endDay : Nat)
  deriving DecidableEq, Repr

/-- 仅对已送达合规通知、期间和时序已核定的进度分流。 -/
private def progressAt (d : Nat) (c : Cause) : Progress → Stage
  | .outstanding t =>
    if t ≤ d then .stillOpen d
    else if c = .noGoodCause then .abandonmentAndRecord else .checkOverdue
  | .submitted s received =>
    if s ≤ d then
      match received with
      | none => .inTransit
      | some r => .renewedReview (r + 5)
    else .checkOverdue

def assess (arrival : Nat) (m : Materials) (n : Notice) (c : Cause) (p : Progress) : Stage :=
  if !requiresCorrection m then
    if m.blocked then .checkMaterials else .ordinaryReview (arrival + 5)
  else if !noticeOK arrival n then .checkNotice
  else if !chronological n.delivered p then .checkDates
  else match due n.delivered c with
    | none => .checkExtension
    | some d => progressAt d c p

theorem ordinary (arrival m n c p) (clear : m.blocked = false) :
    assess arrival m n c p = .ordinaryReview (arrival + 5) := by
  simp [assess, requiresCorrection, clear]

theorem notice_defect (a m n c p) (req : requiresCorrection m = true)
    (bad : noticeOK a n = false) : assess a m n c p = .checkNotice := by
  simp [assess, req, bad]

theorem reversed_receipt (a m n c s r) (req : requiresCorrection m = true)
    (ok : noticeOK a n = true) (bad : r < s) :
    assess a m n c (.submitted s (some r)) = .checkDates := by
  simp [assess, req, ok, chronological, Nat.not_le.mpr bad]

theorem abandonment_iff (a m n c t) :
    assess a m n c (.outstanding t) = .abandonmentAndRecord ↔
      requiresCorrection m = true ∧ noticeOK a n = true ∧
      c = .noGoodCause ∧ n.delivered + 10 < t := by
  cases c <;> simp [assess, chronological, due, progressAt] <;> grind

theorem receipt_starts_review (a m n c d s r) (req : requiresCorrection m = true)
    (ok : noticeOK a n = true) (term : due n.delivered c = some d)
    (starts : n.delivered ≤ s) (timely : s ≤ d) (ordered : s ≤ r) :
    assess a m n c (.submitted s (some r)) = .renewedReview (r + 5) := by
  simp [assess, req, ok, chronological, term, starts, ordered, progressAt, timely]

theorem last_day_in_transit (a m n) (req : requiresCorrection m = true)
    (ok : noticeOK a n = true) :
    assess a m n .noGoodCause (.submitted (n.delivered + 10) none) = .inTransit := by
  simp [assess, req, ok, chronological, due, progressAt]

theorem submitted_never_automatically_abandoned (a m n c s r) :
    assess a m n c (.submitted s r) ≠ .abandonmentAndRecord := by
  cases r <;> cases h : due n.delivered c <;> simp [assess, h, progressAt] <;> grind

theorem approved_extension (a m n d) (req : requiresCorrection m = true)
    (ok : noticeOK a n = true) (longer : n.delivered + 10 < d) :
    assess a m n (.extended d) (.outstanding d) = .stillOpen d := by
  have h : n.delivered ≤ d := by omega
  simp [assess, req, ok, chronological, h, due, longer, progressAt]

/-- 限未明示受理的案件。观察点在所标工作日结束时。只在明确进入第 30 条
审查期时核验视为受理，补正通知有瑕疵或补正仍在途的后果留待另核。 -/
def deemedAt (stage : Stage) (asOf : Nat) (refusedByExpiry : Bool) : Option Nat :=
  match stage with
  | .ordinaryReview d | .renewedReview d =>
    if d ≤ asOf ∧ refusedByExpiry = false then some d else none
  | _ => none

theorem deemed_iff (stage t refused d) : deemedAt stage t refused = some d ↔
    (stage = .ordinaryReview d ∨ stage = .renewedReview d) ∧ d ≤ t ∧ refused = false := by
  cases stage <;> simp [deemedAt] <;> grind

theorem deemed_none_iff (stage t refused) : deemedAt stage t refused = none ↔
    ∀ d, stage = .ordinaryReview d ∨ stage = .renewedReview d → t < d ∨ refused = true := by
  cases stage <;> simp [deemedAt] <;> grind

private def sample := assess 10 ⟨true,false,true⟩ ⟨15,true,true,17⟩

theorem example_dates :
    sample .noGoodCause (.outstanding 27) = .stillOpen 27 ∧
    sample .noGoodCause (.outstanding 28) = .abandonmentAndRecord ∧
    sample .goodCause (.outstanding 28) = .checkOverdue ∧
    sample (.extended 29) (.outstanding 28) = .stillOpen 29 ∧
    sample .noGoodCause (.submitted 27 (some 28)) = .renewedReview 33 ∧
    deemedAt (sample .noGoodCause (.submitted 27 (some 28))) 33 false = some 33 ∧
    paperViolation true true = true := by decide

def demoOutput : IO Unit := do
  IO.println "行政复议补正：工作日序号 10 到达指定系统，15 通知，17 送达，27 提交，28 收件"
  match sample .noGoodCause (.submitted 27 (some 28)) with
  | .renewedReview d => IO.println s!"    - 机关收到补正材料后，重新审查末日序号为 {d}"
  | _ => IO.println "    - 另核"
  let late := sample .noGoodCause (.outstanding 28)
  IO.println s!"    - 若到 28 仍未补正且无正当理由，视为放弃并记录：{late == .abandonmentAndRecord}"

end CnLaw.Semantics.ReconsiderationCorrection
