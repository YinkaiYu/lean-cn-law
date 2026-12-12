import CnLawNational.S.Administrative.S057
import CnLawNational.S.CivilCommercial.S008

/-!
行政强制法第 29、30、32、33、69 条。期限核验限依法冻结的存款、汇款，无特别期限。
商业银行存款另核商业银行法第 29、30 条的拒绝权例外，不将其推及所有汇款。
冻结日为 0，各日期为已核定的期间日序。观察点在所标日期结束时，已含当日决定。
模型区分解除义务的触发点与实际履行，不推定金融机构已经解冻。
-/
namespace CnLaw.Semantics.FreezeRelease
open CnLawNational.S.Administrative.S057

theorem sources_live :
    ([⟨s_32, "1", some 0⟩, ⟨s_32, "2", some 1⟩, ⟨s_33, "1", some 0⟩,
      ⟨s_33, "2", some 1⟩, ⟨s_33, "3", some 2⟩, ⟨s_69, "1", some 0⟩] :
      List Loc).all Loc.inForce = true := by decide

structure Notice where
  timely : Bool
  written : Bool
  reasons : Bool

/-- 延期仅指在原期内作出的单次延期。天数为实际获准的期间长度。 -/
inductive Extension where
  | ordinary
  | claimed (complex headApproved : Bool) (days : Nat) (notice : Notice)

/-- 第 32 条第 2 款的告知义务独立核验。 -/
def noticeSatisfied : Extension → Bool
  | .ordinary => true
  | .claimed _ _ _ n => n.timely && n.written && n.reasons

def deadline : Extension → Option Nat
  | .ordinary => some 30
  | .claimed c a n _ =>
    if c = true ∧ a = true ∧ 0 < n ∧ n ≤ 30 then some (30 + n) else none

theorem notice_iff (c a n t w r) :
    noticeSatisfied (.claimed c a n ⟨t,w,r⟩) = true ↔ t = true ∧ w = true ∧ r = true := by
  simp [noticeSatisfied, and_assoc]

theorem needs_review (c a n msg) :
    deadline (.claimed c a n msg) = none ↔ c = false ∨ a = false ∨ n = 0 ∨ 30 < n := by
  cases c <;> cases a <;> simp [deadline] <;> omega

theorem valid_extension (c a n msg d) :
    deadline (.claimed c a n msg) = some d ↔
      c = true ∧ a = true ∧ 0 < n ∧ n ≤ 30 ∧ d = 30 + n := by
  unfold deadline
  split <;> simp_all <;> grind

theorem capped (ext d) (h : deadline ext = some d) : 30 ≤ d ∧ d ≤ 60 := by
  cases ext with
  | ordinary => simp [deadline] at h; omega
  | claimed => rw [valid_extension] at h; omega

theorem zero_days (c a msg) : deadline (.claimed c a 0 msg) = none := by
  simp [needs_review]

theorem upper_edge (msg) :
    deadline (.claimed true true 30 msg) = some 60 ∧
    deadline (.claimed true true 31 msg) = none := by
  simp [deadline]

structure Grounds where
  noViolation : Bool
  unrelatedFunds : Bool
  otherNoNeed : Bool

structure Processing where
  day : Nat
  noLongerNeeded : Bool

structure Release where
  decision : Nat
  /-- 金融机构实际接到解除通知的日期。 -/
  received : Option Nat

structure History where
  asOf : Nat
  processed : Option Processing
  released : Option Release

/-- 各项仅录入首次决定。无解除决定时，类型上不能填入解除通知。 -/
def History.valid (h : History) : Bool :=
  h.processed.all (fun p => decide (p.day ≤ h.asOf)) &&
    h.released.all (fun r => decide (r.decision ≤ h.asOf) &&
      r.received.all (fun n => decide (r.decision ≤ n ∧ n ≤ h.asOf)))

def History.decidedBy (h : History) (d : Nat) : Bool :=
  h.processed.any (fun p => decide (p.day ≤ d)) ||
    h.released.any (fun r => decide (r.decision ≤ d))

inductive Agency where
  | releasePromptly | notifyBankAndParty | noGroundYet | verifyExpiry
  deriving DecidableEq, Repr

inductive Bank where
  | fromExpiry (day : Nat) | immediatelyOnReceipt (day : Nat) | noTriggerYet | verifyExpiry
  deriving DecidableEq, Repr

def agency (g : Grounds) (h : History) (endDay : Option Nat) : Agency :=
  if h.released.isSome then .notifyBankAndParty
  else if g.noViolation || g.unrelatedFunds || g.otherNoNeed ||
      h.processed.any Processing.noLongerNeeded then .releasePromptly
  else match endDay with
    | none => .verifyExpiry
    | some d => if d ≤ h.asOf then .releasePromptly else .noGroundYet

def bank (h : History) (endDay : Option Nat) : Bank :=
  match endDay with
  | some d =>
    if d ≤ h.asOf ∧ h.decidedBy d = false then .fromExpiry d
    else match h.released.bind Release.received with
      | some n => .immediatelyOnReceipt n
      | none => .noTriggerYet
  | none =>
    match h.released.bind Release.received with
    | some n => .immediatelyOnReceipt n
    | none => .verifyExpiry

/-- 只在时序合法时出具两方义务。 -/
def assess (ext : Extension) (g : Grounds) (h : History) : Option (Agency × Bank) :=
  if h.valid then some (agency g h (deadline ext), bank h (deadline ext)) else none

theorem invalid_iff (ext g h) :
    assess ext g h = none ↔ h.valid = false := by simp [assess]

theorem bad_receipt (ext g t p r n) (bad : n < r ∨ t < n) :
    assess ext g ⟨t,p,some ⟨r,some n⟩⟩ = none := by
  rw [invalid_iff]
  simp [History.valid]
  grind

theorem agency_release_iff (g t p d) :
    agency g ⟨t,p,none⟩ (some d) = .releasePromptly ↔
      g.noViolation = true ∨ g.unrelatedFunds = true ∨ g.otherNoNeed = true ∨
        p.any Processing.noLongerNeeded = true ∨ d ≤ t := by
  simp [agency]
  grind

theorem processing_alone (p : Processing) (t d) (before : t < d) :
    agency ⟨false,false,false⟩ ⟨t,some p,none⟩ (some d) = .releasePromptly ↔
      p.noLongerNeeded = true := by
  simp [agency, Nat.not_le.mpr before]

theorem release_requires_notice (g t p r d) :
    agency g ⟨t,p,some r⟩ d = .notifyBankAndParty := by simp [agency]

theorem bank_expiry_iff (h d) : bank h (some d) = .fromExpiry d ↔
    d ≤ h.asOf ∧ h.decidedBy d = false := by
  unfold bank
  split <;> simp_all <;> split <;> simp

theorem late_decisions (t p r n d) (elapsed : d ≤ t) (hp : d < p.day) (hr : d < r) :
    bank ⟨t,some p,some ⟨r,n⟩⟩ (some d) = .fromExpiry d := by
  rw [bank_expiry_iff]
  simp [elapsed, History.decidedBy, Nat.not_le.mpr hp, Nat.not_le.mpr hr]

theorem timely_release (t p r n d) (onTime : r ≤ d) :
    bank ⟨t,p,some ⟨r,some n⟩⟩ (some d) = .immediatelyOnReceipt n := by
  simp [bank, History.decidedBy, onTime]

theorem unresolved_period_notice (t p r n) :
    bank ⟨t,p,some ⟨r,some n⟩⟩ none = .immediatelyOnReceipt n := by rfl

theorem last_day_processing (t d need) :
    bank ⟨t,some ⟨d,need⟩,none⟩ (some d) = .noTriggerYet := by
  simp [bank, History.decidedBy]

theorem no_decisions (ext g t d) (due : deadline ext = some d) (elapsed : d ≤ t) :
    assess ext g ⟨t,none,none⟩ = some (.releasePromptly,.fromExpiry d) := by
  simp [assess, History.valid, due, agency, bank, History.decidedBy, elapsed]

/-- 《商业银行法》第 29 条第 2 款、第 30 条与《行政强制法》第 29、30 条。 -/
theorem bank_sources_live :
    ([⟨CnLawNational.S.CivilCommercial.S008.s_29, "2", some 1⟩,
      ⟨CnLawNational.S.CivilCommercial.S008.s_30, "1", some 0⟩,
      ⟨s_29, "1", some 0⟩, ⟨s_29, "2", some 1⟩, ⟨s_30, "1", some 0⟩,
      ⟨s_30, "2", some 1⟩, ⟨s_30, "3", some 2⟩] : List Loc).all Loc.inForce = true := by decide

inductive Deposit where
  | personalSavings | organization
  deriving DecidableEq

inductive Operation where
  | inquiry | freeze | debit
  deriving DecidableEq

/-- 仅指对特定主体和特定操作已核实的授权层级。待核不能填为无授权。 -/
inductive Basis where
  | statute | regulationOnly | absent | unresolved
  deriving DecidableEq

/-- 是否落入商业银行法的拒绝权例外。例外本身不等于必须执行。 -/
def exceptionApplies (a : Deposit) (op : Operation) : Basis → Option Bool
  | .statute => some true
  | .regulationOnly => some (decide (a = .organization ∧ op = .inquiry))
  | .absent => some false
  | .unresolved => none

theorem exception_iff (a op b) :
    exceptionApplies a op b = some true ↔
      b = .statute ∨ (b = .regulationOnly ∧ a = .organization ∧ op = .inquiry) := by
  cases b <;> simp [exceptionApplies]

theorem freeze_exception_iff (a b) :
    exceptionApplies a .freeze b = some true ↔ b = .statute := by
  simp [exception_iff]

inductive Response where
  | refuse | freezeImmediately | review
  deriving DecidableEq

/-- 仅限行政冻结。无权主体（含仅受委托者）应拒绝。法定职权、其他条件
及依法作出的冻结通知书均核实后，收到通知即应冻结。其他情况交回核查。 -/
def response (a : Deposit) (b : Basis) (lawfulNoticeReceived : Bool) : Response :=
  match exceptionApplies a .freeze b with
  | some false => .refuse
  | some true => if lawfulNoticeReceived then .freezeImmediately else .review
  | none => .review

theorem refuse_iff (a b r) :
    response a b r = .refuse ↔ b = .regulationOnly ∨ b = .absent := by
  cases b <;> cases r <;> simp [response, exceptionApplies]

theorem immediate_iff (a b r) :
    response a b r = .freezeImmediately ↔ b = .statute ∧ r = true := by
  cases b <;> cases r <;> simp [response, exceptionApplies]

theorem review_iff (a b r) :
    response a b r = .review ↔ b = .unresolved ∨ (b = .statute ∧ r = false) := by
  cases b <;> cases r <;> simp [response, exceptionApplies]

/-- 另须确认冻结已实际实施，方可从实际冻结日起核验期限。 -/
def assessDeposit (a : Deposit) (b : Basis) (received frozen : Bool)
    (ext : Extension) (g : Grounds) (h : History) : Option (Agency × Bank) :=
  if response a b received = .freezeImmediately ∧ frozen = true then assess ext g h
  else none

theorem deposit_assessment_iff (a b received frozen ext g h result) :
    assessDeposit a b received frozen ext g h = some result ↔
      b = .statute ∧ received = true ∧ frozen = true ∧ assess ext g h = some result := by
  unfold assessDeposit
  split <;> simp_all [immediate_iff] <;> grind

example :
    exceptionApplies .organization .inquiry .regulationOnly = some true ∧
    exceptionApplies .personalSavings .inquiry .regulationOnly = some false ∧
    response .organization .regulationOnly true = .refuse ∧
    response .personalSavings .unresolved true = .review ∧
    response .organization .statute false = .review := by decide

example (g : Grounds) :
    assessDeposit .organization .statute true false .ordinary g ⟨30,none,none⟩ = none ∧
    assessDeposit .personalSavings .statute true true .ordinary g ⟨30,none,none⟩ =
      some (.releasePromptly, .fromExpiry 30) := by
  exact ⟨rfl, no_decisions .ordinary g 30 30 rfl (Nat.le_refl _)⟩

private def five := Extension.claimed true true 5 ⟨true,true,true⟩
private def neutral : Grounds := ⟨false,false,false⟩

theorem example_cases :
    assess five neutral ⟨34,none,none⟩ = some (.noGroundYet,.noTriggerYet) ∧
    assess five neutral ⟨35,none,none⟩ = some (.releasePromptly,.fromExpiry 35) ∧
    assess five neutral ⟨34,some ⟨33,true⟩,none⟩ = some (.releasePromptly,.noTriggerYet) ∧
    assess five neutral ⟨37,none,some ⟨35,some 37⟩⟩ =
      some (.notifyBankAndParty,.immediatelyOnReceipt 37) := by decide

def demoOutput : IO Unit := do
  IO.println "存款冻结获准延长 5 日，期满仍无处理或解除决定"
  match assess five neutral ⟨36,none,none⟩ with
  | some (.releasePromptly, .fromExpiry d) =>
    IO.println s!"    - 行政机关应及时解除，金融机构自第 {d} 日起解除冻结"
  | _ => IO.println "    - 需另核"

end CnLaw.Semantics.FreezeRelease
