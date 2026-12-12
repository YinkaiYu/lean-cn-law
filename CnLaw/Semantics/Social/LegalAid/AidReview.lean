import CnLaw.Generated.Social.LegalAidLaw
import Init.Omega

/-!
《法律援助法》第 43、44、49 条与《办理法律援助案件程序规定》
（司法部令第 148 号修订）第 13、17、19、21–24、39、44 条。
限 2023 年 9 月 1 日起的普通依申请案件。各环节传入自身的实际起算事件。
-/

namespace CnLaw.Semantics.AidReview

open CnLaw.Generated.LegalAidLaw

theorem source_paths :
    [sec_43, sec_44, sec_49].all (fun s => s.live "1" && s.live "2") = true ∧
    sec_49.live "3" = true ∧
    [1, 2, 3].all (fun i => sec_44.hasPath [1, i]) = true := by decide

/-- 当事人补充材料或说明所需时间、机构请求异地协作核查时间逐日核定。 -/
structure Day where
  supplementation : Bool := false
  cooperation : Bool := false
  holiday : Bool := false
  deriving Repr

abbrev Calendar := Nat → Day

/-- 各环节的起点依次为收到申请、作出给予决定、收到不予或终止决定、收到异议。 -/
inductive Stage where
  | decision | assignment | objection | response
  deriving DecidableEq, Repr

def quota : Stage → Nat
  | .decision => 7
  | .assignment => 3
  | .objection => 15
  | .response => 5

def credited (s : Stage) (d : Day) : Bool :=
  s != .decision || !(d.supplementation || d.cooperation)

/-- 从起日的次日开始计。节假日一般计入，届满日另核。 -/
def elapsed (cal : Calendar) (s : Stage) (start span : Nat) : Nat :=
  (List.range span).countP fun i => credited s (cal (start + i + 1))

theorem elapsed_step (cal : Calendar) (s : Stage) (start span : Nat) :
    elapsed cal s start (span + 1) = elapsed cal s start span +
      if credited s (cal (start + span + 1)) then 1 else 0 := by
  simp [elapsed, List.range_succ, List.countP_append]

theorem skip_once_iff (cal : Calendar) (s : Stage) (start span : Nat) :
    elapsed cal s start (span + 1) = elapsed cal s start span ↔
      s = .decision ∧
      ((cal (start + span + 1)).supplementation = true ∨
       (cal (start + span + 1)).cooperation = true) := by
  rw [elapsed_step]
  simp [credited]
  grind

theorem no_other_pauses (cal : Calendar) (s : Stage) (start span : Nat)
    (hs : s ≠ .decision) : elapsed cal s start span = span := by
  induction span with
  | zero => simp [elapsed]
  | succ n ih => simp [elapsed_step, ih, credited, hs]

def eligible (cal : Calendar) (s : Stage) (start span : Nat) : Bool :=
  decide (quota s ≤ elapsed cal s start span) && !(cal (start + span)).holiday

/-- horizon 为自起日向后可核实的天数。无结果表示日历范围内未找到届满日。 -/
def deadline (cal : Calendar) (s : Stage) (start horizon : Nat) : Option Nat :=
  ((List.range (horizon + 1)).find? (eligible cal s start)).map (start + ·)

theorem deadline_iff (cal : Calendar) (s : Stage) (start horizon due : Nat) :
    deadline cal s start horizon = some due ↔
      ∃ n, n ≤ horizon ∧ due = start + n ∧ eligible cal s start n = true ∧
        ∀ i, i < n → eligible cal s start i = false := by
  unfold deadline
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨n, h, rfl⟩
    obtain ⟨ok, i, hi, heq, first⟩ := List.find?_eq_some_iff_getElem.mp h
    rw [List.getElem_range] at heq
    subst i
    simp only [List.length_range] at hi
    refine ⟨n, by omega, rfl, ok, ?_⟩
    intro j hj
    simpa using first j hj
  · rintro ⟨n, hn, rfl, ok, first⟩
    refine ⟨n, List.find?_eq_some_iff_getElem.mpr ⟨ok, n, by simpa using Nat.lt_succ_of_le hn, ?_, ?_⟩, rfl⟩
    · exact List.getElem_range _
    · intro i hi
      simp [first i hi]

theorem insufficient_calendar_iff (cal : Calendar) (s : Stage) (start horizon : Nat) :
    deadline cal s start horizon = none ↔
      ∀ n, n ≤ horizon → elapsed cal s start n < quota s ∨
        (cal (start + n)).holiday = true := by
  simp [deadline, List.find?_eq_none, eligible, Nat.lt_succ_iff]
  grind

theorem deadline_bounds (cal : Calendar) (s : Stage) (start horizon due : Nat)
    (h : deadline cal s start horizon = some due) :
    start + quota s ≤ due ∧ due ≤ start + horizon ∧ (cal due).holiday = false := by
  obtain ⟨n, hn, rfl, ok, _⟩ := (deadline_iff ..).mp h
  simp [eligible] at ok
  have upper : elapsed cal s start n ≤ n := by
    unfold elapsed
    exact Nat.le_trans List.countP_le_length (by simp)
  exact ⟨by omega, by omega, ok.2⟩

theorem longer_calendar (cal : Calendar) (s : Stage) (start horizon extra due : Nat)
    (h : deadline cal s start horizon = some due) :
    deadline cal s start (horizon + extra) = some due := by
  obtain ⟨n, hn, rest⟩ := (deadline_iff ..).mp h
  exact (deadline_iff ..).mpr ⟨n, by omega, rest⟩

theorem ordinary_deadline (s : Stage) (start horizon : Nat) (h : quota s ≤ horizon) :
    deadline (fun _ => {}) s start horizon = some (start + quota s) := by
  have plain : ∀ n, elapsed (fun _ => {}) s start n = n := by
    intro n
    induction n with
    | zero => simp [elapsed]
    | succ n ih => simp [elapsed_step, ih, credited]
  refine (deadline_iff ..).mpr ⟨quota s, h, rfl, ?_, ?_⟩
  · simp [eligible, plain]
  · intro n hn
    simp [eligible, plain, hn]

inductive Timing where
  | reversed | unresolved | within | late
  deriving Repr, DecidableEq

/-- 在同一日序上核对实际行为。日期倒置、日历不够与超过期限分开。 -/
def compareDay (cal : Calendar) (s : Stage) (start horizon actual : Nat) : Timing :=
  if actual < start then .reversed
  else match deadline cal s start horizon with
    | none => .unresolved
    | some due => if actual ≤ due then .within else .late

theorem within_iff (cal : Calendar) (s : Stage) (start horizon actual : Nat) :
    compareDay cal s start horizon actual = .within ↔ start ≤ actual ∧
      ∃ due, deadline cal s start horizon = some due ∧ actual ≤ due := by
  by_cases before : actual < start
  · simp [compareDay, before, Nat.not_le.mpr before]
  · cases h : deadline cal s start horizon <;> simp [compareDay, before, h, Nat.le_of_not_gt before]

theorem cutoff (cal : Calendar) (s : Stage) (start horizon due : Nat)
    (h : deadline cal s start horizon = some due) :
    compareDay cal s start horizon due = .within ∧
    compareDay cal s start horizon (due + 1) = .late := by
  have bound := deadline_bounds cal s start horizon due h
  simp [compareDay, h, show ¬due < start by omega, show ¬due + 1 < start by omega]

inductive Filing where
  | litigation | arbitration | reconsideration
  deriving Repr

/-- 仅在确需及时起诉或申请时提供该项。运行中可剩零个整日，已经届满单列。 -/
inductive Limit where
  | running (daysLeft : Nat) | expired | pending
  deriving Repr

structure Urgency where
  timelyFiling : Option (Filing × Limit) := none
  immediatePropertyPreservation : Bool := false
  immediateEvidencePreservation : Bool := false
  immediateAdvanceExecution : Bool := false
  otherPrescribed : Bool := false
  deriving Repr

def independent (u : Urgency) : Bool :=
  u.immediatePropertyPreservation || u.immediateEvidencePreservation ||
    u.immediateAdvanceExecution || u.otherPrescribed

/-- 第 44 条。只检验先行援助许可，无须等到普通审查期末。 -/
def mayAssistEarly (u : Urgency) : Option Bool :=
  if independent u then some true
  else match u.timelyFiling with
    | some (_, .running n) => some (decide (n < 7))
    | some (_, .pending) => none
    | _ => some false

theorem early_iff (u : Urgency) :
    mayAssistEarly u = some true ↔ independent u = true ∨
      ∃ f n, u.timelyFiling = some (f, .running n) ∧ n < 7 := by
  unfold mayAssistEarly
  split
  · simp_all
  · rcases h : u.timelyFiling with _ | ⟨_, _ | _ | _⟩ <;> simp_all [and_assoc]

theorem early_pending_iff (u : Urgency) :
    mayAssistEarly u = none ↔ independent u = false ∧
      ∃ f, u.timelyFiling = some (f, .pending) := by
  unfold mayAssistEarly
  split
  · simp_all
  · rcases h : u.timelyFiling with _ | ⟨_, _ | _ | _⟩ <;> simp_all

theorem early_cutoff (f : Filing) :
    mayAssistEarly { timelyFiling := some (f, .running 6) } = some true ∧
    mayAssistEarly { timelyFiling := some (f, .running 7) } = some false ∧
    mayAssistEarly { timelyFiling := some (f, .expired) } = some false ∧
    mayAssistEarly { timelyFiling := some (f, .pending), immediateEvidencePreservation := true } = some true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- 许可与实际先行提供分开，后者触发限期补手续与材料的义务。 -/
def earlyPlan (u : Urgency) (provided : Bool) : Option Bool × Bool :=
  (mayAssistEarly u, provided)

theorem permission_not_performance (u : Urgency) (ok : mayAssistEarly u = some true) :
    earlyPlan u false = (some true, false) ∧ earlyPlan u true = (some true, true) := by
  simp [earlyPlan, ok]

inductive Application where
  | missingBeforeNotice
  | awaitingResponse
  | requiredResponseFailed
  | ready (meetsConditions : Option Bool)
  deriving Repr

inductive Action where
  | requestAllOrExplanation | awaitResponse | deemedWithdrawn | assess
  | grantInWriting | denyInWritingWithReasonsAndReviewInstructions
  deriving Repr, DecidableEq

/-- 限属本机构受理范围的申请。区分尚待补正与已核定未按要求补正。 -/
def nextAction : Application → Action
  | .missingBeforeNotice => .requestAllOrExplanation
  | .awaitingResponse => .awaitResponse
  | .requiredResponseFailed => .deemedWithdrawn
  | .ready none => .assess
  | .ready (some true) => .grantInWriting
  | .ready (some false) => .denyInWritingWithReasonsAndReviewInstructions

theorem disposition_iff (a : Application) :
    (nextAction a = .deemedWithdrawn ↔ a = .requiredResponseFailed) ∧
    (nextAction a = .grantInWriting ↔ a = .ready (some true)) ∧
    (nextAction a = .denyInWritingWithReasonsAndReviewInstructions ↔
      a = .ready (some false)) := by
  rcases a with _ | _ | _ | (_ | (_ | _)) <;> simp [nextAction]

/-- 后续阶段按实际事件启动。收到不予决定的是申请人，收到终止决定的是受援人。 -/
inductive Event where
  | applicationReceived (day : Nat)
  | grantMade (day : Nat)
  | denialReceived (day : Nat)
  | terminationReceived (day : Nat)
  | objectionReceived (day : Nat)
  deriving Repr

def dueFor (cal : Calendar) (horizon : Nat) : Event → Option Nat
  | .applicationReceived d => deadline cal .decision d horizon
  | .grantMade d => deadline cal .assignment d horizon
  | .denialReceived d | .terminationReceived d => deadline cal .objection d horizon
  | .objectionReceived d => deadline cal .response d horizon

theorem same_objection_window (cal : Calendar) (horizon d : Nat) :
    dueFor cal horizon (.denialReceived d) = dueFor cal horizon (.terminationReceived d) := rfl

theorem separate_clocks (received granted notified objection : Nat) :
    let due := dueFor (fun _ => {}) 15
    due (.applicationReceived received) = some (received + 7) ∧
    due (.grantMade granted) = some (granted + 3) ∧
    due (.denialReceived notified) = some (notified + 15) ∧
    due (.objectionReceived objection) = some (objection + 5) := by
  exact ⟨ordinary_deadline .decision _ _ (by decide), ordinary_deadline .assignment _ _ (by decide),
    ordinary_deadline .objection _ _ (by decide), ordinary_deadline .response _ _ (by decide)⟩

inductive ObjectionResult where
  | pending | orderCorrection | upholdWithReasons
  deriving Repr, DecidableEq

/-- 司法行政机关复核认定，独立于原机构的判断。 -/
def reconsiderObjection : Option Bool → ObjectionResult
  | none => .pending
  | some true => .orderCorrection
  | some false => .upholdWithReasons

inductive Channel where
  | administrativeReconsideration | administrativeLitigation
  deriving Repr, DecidableEq

/-- 仅列第 49 条第 3 款的两项救济入口，具体受理条件另核。 -/
def channels (actual : ObjectionResult) (dissatisfied : Bool) : List Channel :=
  if actual == .upholdWithReasons && dissatisfied then
    [.administrativeReconsideration, .administrativeLitigation]
  else []

theorem channel_iff (actual : ObjectionResult) (dissatisfied : Bool) (c : Channel) :
    c ∈ channels actual dissatisfied ↔ actual = .upholdWithReasons ∧ dissatisfied = true := by
  cases actual <;> cases dissatisfied <;> cases c <;> decide

theorem reviewed_channels (qualifies : Option Bool) (dissatisfied : Bool) (c : Channel) :
    c ∈ channels (reconsiderObjection qualifies) dissatisfied ↔
      qualifies = some false ∧ dissatisfied = true := by
  rw [channel_iff]
  rcases qualifies with _ | (_ | _) <;> simp [reconsiderObjection]

private def sample : Calendar := fun d =>
  { supplementation := d == 2 || d == 3
    cooperation := d == 3 || d == 4
    holiday := d == 10 || d == 11 }

example : dueFor sample 11 (.applicationReceived 0) = none ∧
    dueFor sample 12 (.applicationReceived 0) = some 12 ∧
    dueFor sample 12 (.grantMade 7) = some 12 := by decide

example : compareDay sample .response 12 6 11 = .reversed ∧
    compareDay sample .response 12 6 17 = .within ∧
    compareDay sample .response 12 6 18 = .late := by decide

example : nextAction .requiredResponseFailed = .deemedWithdrawn ∧
    nextAction (.ready none) = .assess ∧
    channels (reconsiderObjection (some true)) true = [] := by decide

end CnLaw.Semantics.AidReview
