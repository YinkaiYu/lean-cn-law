import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part003

/-! 《民法典》第763–765、768条。
事实与适用口径由外部核定。限两保理人之间的纯保理竞合。 -/
namespace CnLaw.Semantics.FactoringPriority

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_763.live "" = true ∧ sec_764.live "" = true ∧
    sec_765.live "" = true ∧ sec_768.live "" = true := by
  decide

inductive Fact where
  | yes | no | unknown
  deriving DecidableEq, Repr

def both : Fact → Fact → Fact
  | .no, _ => .no
  | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def negate : Fact → Fact
  | .yes => .no
  | .no => .yes
  | .unknown => .unknown

theorem both_yes (a b : Fact) :
    both a b = .yes ↔ a = .yes ∧ b = .yes := by
  cases a <;> cases b <;> decide

/-- joint：债权人与债务人共同虚构应收账款作为转让标的，
并与保理人订立保理合同。knew：保理人明知虚构。
yes仅表示不得以应收账款不存在为由对抗。 -/
def defense763 (joint knew : Fact) : Fact :=
  both joint (negate knew)

theorem barred_iff (joint knew : Fact) :
    defense763 joint knew = .yes ↔
      joint = .yes ∧ knew = .no := by
  cases joint <;> cases knew <;> decide

theorem knowing_exception (joint : Fact) :
    defense763 joint .yes = .no := by
  cases joint <;> decide

theorem knowledge_pending :
    defense763 .yes .unknown = .unknown := rfl

inductive NoticeDuty where
  | outside | pending | compliant | deficient
  deriving DecidableEq, Repr

/-- sent：保理人向应收账款债务人发出转让通知。
identity：表明保理人身份。proofs：附有必要凭证。
不据本函数单独认定通知到达或转让效力。 -/
def notice764 (sent identity proofs : Fact) : NoticeDuty :=
  match sent with
  | .no => .outside
  | .unknown => .pending
  | .yes =>
    match both identity proofs with
    | .yes => .compliant
    | .no => .deficient
    | .unknown => .pending

theorem notice_compliant_iff (s i p : Fact) :
    notice764 s i p = .compliant ↔
      s = .yes ∧ i = .yes ∧ p = .yes := by
  cases s <;> cases i <;> cases p <;> decide

theorem notice_deficient_iff (s i p : Fact) :
    notice764 s i p = .deficient ↔
      s = .yes ∧ (i = .no ∨ p = .no) := by
  cases s <;> cases i <;> cases p <;> decide

theorem notice_outside (i p : Fact) :
    notice764 .no i p = .outside := rfl

/-- after：债务人接到转让通知之后。
jointChange：债权人与债务人协商变更或终止基础交易合同。
unjustified：无正当理由。adverse：对保理人产生不利影响。
yes表示仅对该保理人不发生效力。 -/
def change765 (after jointChange unjustified adverse : Fact) : Fact :=
  both after (both jointChange (both unjustified adverse))

theorem change_ineffective_iff (a c u d : Fact) :
    change765 a c u d = .yes ↔
      a = .yes ∧ c = .yes ∧ u = .yes ∧ d = .yes := by
  simp only [change765, both_yes]

theorem justified_change (a c d : Fact) :
    change765 a c .no d = .no := by
  cases a <;> cases c <;> cases d <;> decide

theorem prior_change (c u d : Fact) :
    change765 .no c u d = .no := rfl

/-- unknown：有无事件待核；absent：确认无事件；
undated：确认有事件但时间待核；at：已核定时间。
时间统一采用可比较的精确整数刻度。 -/
inductive Event where
  | unknown | absent | undated | at (time : Nat)
  deriving DecidableEq, Repr

inductive OrderingResult where
  | first | second | tie | pending | neither
  deriving DecidableEq, Repr

def compareEvents : Event → Event → OrderingResult
  | .unknown, _ => .pending
  | _, .unknown => .pending
  | .absent, .absent => .neither
  | .absent, _ => .second
  | _, .absent => .first
  | .at a, .at b =>
    if a < b then .first
    else if b < a then .second
    else .tie
  | _, _ => .pending

inductive Party where
  | first | second
  deriving DecidableEq, Repr

/-- 外部核定适用口径；金额采用同一整数货币单位。
不得将融资款与服务报酬直接混作权重。 -/
inductive Weight where
  | unknown
  | financing (amount : Nat)
  | service (amount : Nat)
  deriving DecidableEq, Repr

/-- 精确有理数分配：两个分子共享一个正分母。
无需约分，不舍入至整数货币单位。 -/
structure Split where
  firstNum : Nat
  secondNum : Nat
  denominator : Nat
  deriving DecidableEq, Repr

inductive Priority where
  | outside
  | pendingScope
  | registered (who : Party)
  | notified (who : Party)
  | registrationTie
  | noticeTie
  | pendingRegistration
  | pendingNotice
  | pendingWeight
  | incomparableWeight
  | zeroWeight
  | proportional (allocation : Split)
  deriving DecidableEq, Repr

def split (a b total : Nat) : Split :=
  ⟨total * a, total * b, a + b⟩

def allocate (a b total : Nat) : Priority :=
  if a + b = 0 then .zeroWeight
  else .proportional (split a b total)

def weightSplit (a b : Weight) (total : Nat) : Priority :=
  match a, b with
  | .unknown, _ => .pendingWeight
  | _, .unknown => .pendingWeight
  | .financing x, .financing y => allocate x y total
  | .service x, .service y => allocate x y total
  | _, _ => .incomparableWeight

/-- ra/rb：甲乙各自登记证据。
na/nb：债务人收到的、分别载明甲乙为保理人的
合格转让通知中最早到达者的证据；不按发送人或发送时间排序。
absent须经确认，不得将缺证或有争议的通知直接归为未通知。
total：待分配的同一应收账款金额，不是实际超额回款。 -/
def rank (ra rb na nb : Event) (a b : Weight)
    (total : Nat) : Priority :=
  match compareEvents ra rb with
  | .first => .registered .first
  | .second => .registered .second
  | .tie => .registrationTie
  | .pending => .pendingRegistration
  | .neither =>
    match compareEvents na nb with
    | .first => .notified .first
    | .second => .notified .second
    | .tie => .noticeTie
    | .pending => .pendingNotice
    | .neither => weightSplit a b total

/-- scope确认同一债权人就同一应收账款订立两个保理合同，
两名不同保理人主张权利，且属于本专题纯保理竞合范围。 -/
def assess (scope : Fact) (ra rb na nb : Event)
    (a b : Weight) (total : Nat) : Priority :=
  match scope with
  | .yes => rank ra rb na nb a b total
  | .no => .outside
  | .unknown => .pendingScope

theorem scope_gate (ra rb na nb : Event)
    (a b : Weight) (v : Nat) :
    assess .no ra rb na nb a b v = .outside ∧
    assess .unknown ra rb na nb a b v = .pendingScope ∧
    assess .yes ra rb na nb a b v = rank ra rb na nb a b v :=
  ⟨rfl, rfl, rfl⟩

theorem registered_precedes (t : Nat) (na nb : Event)
    (a b : Weight) (v : Nat) :
    rank (.at t) .absent na nb a b v = .registered .first ∧
    rank .absent (.at t) na nb a b v = .registered .second ∧
    rank .undated .absent na nb a b v = .registered .first ∧
    rank .absent .undated na nb a b v = .registered .second :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem registration_earlier (s t : Nat) (h : s < t)
    (na nb : Event) (a b : Weight) (v : Nat) :
    rank (.at s) (.at t) na nb a b v = .registered .first ∧
    rank (.at t) (.at s) na nb a b v = .registered .second := by
  have hn : ¬ t < s := Nat.not_lt_of_ge (Nat.le_of_lt h)
  simp [rank, compareEvents, h, hn]

theorem registration_tie (t : Nat) (na nb : Event)
    (a b : Weight) (v : Nat) :
    rank (.at t) (.at t) na nb a b v = .registrationTie := by
  simp [rank, compareEvents]

theorem registration_pending (r na nb : Event)
    (a b : Weight) (v : Nat) :
    rank .unknown r na nb a b v = .pendingRegistration ∧
    rank r .unknown na nb a b v = .pendingRegistration := by
  cases r <;> exact ⟨rfl, rfl⟩

theorem registration_undated (t : Nat) (na nb : Event)
    (a b : Weight) (v : Nat) :
    rank .undated (.at t) na nb a b v = .pendingRegistration ∧
    rank (.at t) .undated na nb a b v = .pendingRegistration ∧
    rank .undated .undated na nb a b v = .pendingRegistration :=
  ⟨rfl, rfl, rfl⟩

theorem notice_precedes (t : Nat) (a b : Weight) (v : Nat) :
    rank .absent .absent (.at t) .absent a b v = .notified .first ∧
    rank .absent .absent .absent (.at t) a b v = .notified .second ∧
    rank .absent .absent .undated .absent a b v = .notified .first ∧
    rank .absent .absent .absent .undated a b v = .notified .second :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem notice_earlier (s t : Nat) (h : s < t)
    (a b : Weight) (v : Nat) :
    rank .absent .absent (.at s) (.at t) a b v = .notified .first ∧
    rank .absent .absent (.at t) (.at s) a b v = .notified .second := by
  have hn : ¬ t < s := Nat.not_lt_of_ge (Nat.le_of_lt h)
  simp [rank, compareEvents, h, hn]

theorem notice_tie (t : Nat) (a b : Weight) (v : Nat) :
    rank .absent .absent (.at t) (.at t) a b v = .noticeTie := by
  simp [rank, compareEvents]

theorem notice_pending (n : Event) (a b : Weight) (v : Nat) :
    rank .absent .absent .unknown n a b v = .pendingNotice ∧
    rank .absent .absent n .unknown a b v = .pendingNotice := by
  cases n <;> exact ⟨rfl, rfl⟩

theorem notice_undated (t : Nat) (a b : Weight) (v : Nat) :
    rank .absent .absent .undated (.at t) a b v = .pendingNotice ∧
    rank .absent .absent (.at t) .undated a b v = .pendingNotice ∧
    rank .absent .absent .undated .undated a b v = .pendingNotice :=
  ⟨rfl, rfl, rfl⟩

theorem neither_iff (a b : Event) :
    compareEvents a b = .neither ↔
      a = .absent ∧ b = .absent := by
  cases a <;> cases b <;> simp [compareEvents]
  all_goals split <;> simp_all
  all_goals split <;> simp_all

theorem ratio_only_absent (ra rb na nb : Event)
    (a b : Weight) (v : Nat) (s : Split)
    (h : rank ra rb na nb a b v = .proportional s) :
    (ra = .absent ∧ rb = .absent) ∧
      (na = .absent ∧ nb = .absent) := by
  rw [← neither_iff ra rb, ← neither_iff na nb]
  cases hr : compareEvents ra rb <;>
    cases hn : compareEvents na nb <;>
    simp_all [rank]

theorem absent_route (a b : Weight) (v : Nat) :
    rank .absent .absent .absent .absent a b v =
      weightSplit a b v := rfl

theorem matching_weights (a b v : Nat) :
    weightSplit (.financing a) (.financing b) v = allocate a b v ∧
    weightSplit (.service a) (.service b) v = allocate a b v :=
  ⟨rfl, rfl⟩

theorem mixed_weights (a b v : Nat) :
    weightSplit (.financing a) (.service b) v = .incomparableWeight ∧
    weightSplit (.service a) (.financing b) v = .incomparableWeight :=
  ⟨rfl, rfl⟩

theorem missing_weights (a : Weight) (v : Nat) :
    weightSplit .unknown a v = .pendingWeight ∧
    weightSplit a .unknown v = .pendingWeight := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem zero_denominator (a b v : Nat) :
    allocate a b v = .zeroWeight ↔ a + b = 0 := by
  by_cases h : a + b = 0 <;> simp [allocate, h]

theorem allocation_positive (a b v : Nat) (h : 0 < a + b) :
    allocate a b v = .proportional (split a b v) := by
  unfold allocate
  rw [if_neg (Nat.ne_of_gt h)]

/-- 分子和等于原金额乘以共同分母。 -/
theorem conservation (a b v : Nat) :
    (split a b v).firstNum + (split a b v).secondNum =
      v * (split a b v).denominator := by
  change v * a + v * b = v * (a + b)
  exact (Nat.mul_add v a b).symm

/-- 实际输出比例结果必有正分母，且精确守恒。 -/
theorem allocation_sound (a b v : Nat) (s : Split)
    (h : allocate a b v = .proportional s) :
    s = split a b v ∧ 0 < s.denominator ∧
      s.firstNum + s.secondNum = v * s.denominator := by
  unfold allocate at h
  by_cases hz : a + b = 0
  · rw [if_pos hz] at h
    cases h
  · rw [if_neg hz] at h
    have hs : split a b v = s := Priority.proportional.inj h
    subst s
    exact ⟨rfl, Nat.pos_of_ne_zero hz, conservation a b v⟩

-- 登记顺序与通知到达顺序相反：登记控制。
example :
    rank (.at 1) (.at 2) (.at 9) (.at 3)
      (.financing 1) (.financing 2) 100 = .registered .first := by
  decide

-- 均未登记，最早到达且载明乙的通知控制。
example :
    rank .absent .absent (.at 9) (.at 3)
      (.financing 1) (.financing 2) 100 = .notified .second := by
  decide

example :
    rank (.at 1) (.at 1) (.at 9) (.at 3)
      .unknown .unknown 100 = .registrationTie ∧
    rank .absent .absent (.at 3) (.at 3)
      (.financing 1) (.financing 2) 100 = .noticeTie := by
  decide

example :
    rank .unknown .absent (.at 1) .absent
      .unknown .unknown 100 = .pendingRegistration ∧
    rank .absent .absent .absent .unknown
      (.service 1) (.service 2) 100 = .pendingNotice := by
  decide

example :
    rank .absent .absent .absent .absent
      (.financing 1) (.financing 2) 100 =
        .proportional ⟨100, 200, 3⟩ ∧
    rank .absent .absent .absent .absent
      (.service 0) (.service 3) 100 =
        .proportional ⟨0, 300, 3⟩ ∧
    rank .absent .absent .absent .absent
      (.service 0) (.service 0) 100 = .zeroWeight := by
  decide

example :
    defense763 .yes .no = .yes ∧
    defense763 .yes .yes = .no ∧
    notice764 .yes .yes .no = .deficient ∧
    notice764 .yes .yes .unknown = .pending ∧
    change765 .yes .yes .yes .yes = .yes ∧
    change765 .yes .yes .no .yes = .no ∧
    change765 .yes .yes .yes .no = .no := by
  decide

end CnLaw.Semantics.FactoringPriority
