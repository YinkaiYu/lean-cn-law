import Init

/-!
# 《民法典》第740条：融资租赁拒绝受领与独立通知义务

法源：2020年5月28日通过、2021年1月1日起施行的《中华人民共和国民法典》，
`corpus/civil_code_contracts.md` 第987–993行；官方全文：
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

第七百四十条 出卖人违反向承租人交付标的物的义务，有下列情形之一的，承租人可以拒绝受领出卖人向其交付的标的物：
（一）标的物严重不符合约定；
（二）未按照约定交付标的物，经承租人或者出租人催告后在合理期限内仍未交付。
承租人拒绝受领标的物的，应当及时通知出租人。

仅在融资租赁及上述版本适用已由外部核定的案件中使用。本模块核验拒收资格，
不推定已行使权利、解除、停止付租或损害赔偿。第740条没有金额计算，故不虚设金额。
严重性、催告效力、合理期限截止点、通知到达出租人与及时性均须外部核定。
时间使用同一时标的整数序号；截止点包含在履行窗口内，只有查询点严格越过截止点
才核验该窗口未交付。未写死任何法定宽限日数；跨日、节假日等应先核定截止点。

`missing` 是证据不足，`conflict` 是输入事实冲突，`reserved` 是待完成外部评价；
三者均不同于已经否定的 `refuted`。前提未成立时不借下游事实补足前提。
择一路径已经成立即可支持资格；另一条路径的未决状态仍保留在分项结果。
`Evidence.known none` 明确表示已核实截至查询点未交付/没有催告，不表示资料缺失。
已知交付时间表示实际交付履行的时间，不把仅发出、拟交付或物流预测当作实际交付。
期限之后的交付记录只核验此前窗口是否未履行，不判断后续受领、弃权等其他法律效果。
-/

namespace CnLaw.Semantics.FinanceLeaseRefusal

/-- 规则结论与三种不同的未决原因。 -/
inductive Check where
  | established | refuted | missing | conflict | reserved
  deriving Repr, DecidableEq

/-- 已核实的值与证据/评价未决严格分离。 -/
inductive Evidence (α : Type) where
  | known (value : α) | missing | conflict | reserved
  deriving Repr, DecidableEq

/-- 顺序前提：下游事实不能反向补足未证成的前提。 -/
def requireFact (premise consequence : Check) : Check :=
  match premise with
  | .established => consequence
  | .refuted => .refuted
  | .missing => .missing
  | .conflict => .conflict
  | .reserved => .reserved

/-- 两条充分路径：保留各分项；汇总优先成立，否则冲突、缺证、待评价、否定。 -/
def eitherRoute (a b : Check) : Check :=
  match a, b with
  | .established, _ | _, .established => .established
  | .conflict, _ | _, .conflict => .conflict
  | .missing, _ | _, .missing => .missing
  | .reserved, _ | _, .reserved => .reserved
  | .refuted, .refuted => .refuted

/-- 每一催告主体自己的催告时间与已核定的合理期限截止点，禁止跨主体拼接。 -/
structure Demand where
  occurredAt : Evidence (Option Nat)
  reasonableDeadline : Evidence Nat
  deriving Repr, DecidableEq

/-- 核验一个已核定的窗口。截止点未过时不宣告已穷尽合理期限。 -/
def elapsedNonDelivery (asOf demandAt deadline : Nat)
    (delivery : Evidence (Option Nat)) : Check :=
  if asOf < demandAt ∨ deadline ≤ demandAt then .conflict
  else if asOf ≤ deadline then .refuted
  else
    match delivery with
    | .known none => .established
    | .known (some deliveredAt) =>
        if asOf < deliveredAt then .conflict
        else if deliveredAt ≤ deadline then .refuted
        else .established
    | .missing => .missing
    | .conflict => .conflict
    | .reserved => .reserved

/-- 催告必须已核实有效。无催告、催告缺证、截止点待评价均不等同于逾期未交付。 -/
def afterDemand (asOf : Nat) (d : Demand) (delivery : Evidence (Option Nat)) : Check :=
  match d.occurredAt with
  | .known none => .refuted
  | .known (some demandAt) =>
      if asOf < demandAt then .conflict
      else
        match d.reasonableDeadline with
        | .known deadline => elapsedNonDelivery asOf demandAt deadline delivery
        | .missing => .missing
        | .conflict => .conflict
        | .reserved => .reserved
  | .missing => .missing
  | .conflict => .conflict
  | .reserved => .reserved

/-- 仅载入拒收权相关事实；不接收是否实际拒收或通知情况。 -/
structure RefusalInput where
  asOf : Nat
  sellerDeliveryBreach : Check
  seriousNonconformity : Check
  notDeliveredAsAgreed : Check
  lesseeDemand : Demand
  lessorDemand : Demand
  delivery : Evidence (Option Nat)
  deriving Repr, DecidableEq

def delayGround (c : RefusalInput) : Check :=
  requireFact c.notDeliveredAsAgreed
    (eitherRoute (afterDemand c.asOf c.lesseeDemand c.delivery)
      (afterDemand c.asOf c.lessorDemand c.delivery))

def refusalRight (c : RefusalInput) : Check :=
  requireFact c.sellerDeliveryBreach (eitherRoute c.seriousNonconformity (delayGround c))

/-- 汇总结论不覆盖两条法定路径及两个催告窗口的独立结果。 -/
structure RefusalAssessment where
  seriousRoute : Check
  lesseeWindow : Check
  lessorWindow : Check
  delayRoute : Check
  right : Check
  deriving Repr, DecidableEq

def assessRefusal (c : RefusalInput) : RefusalAssessment :=
  ⟨requireFact c.sellerDeliveryBreach c.seriousNonconformity,
   afterDemand c.asOf c.lesseeDemand c.delivery,
   afterDemand c.asOf c.lessorDemand c.delivery,
   requireFact c.sellerDeliveryBreach (delayGround c), refusalRight c⟩

/-- 实际拒收、确已通知出租人、及时性分别核定；不能用通知替代拒收权要件。 -/
structure NoticeInput where
  actuallyRefused : Check
  notifiedLessor : Check
  timely : Check
  /-- 尚未通知时，外部是否已核定及时通知机会经过；不自定法定日数。 -/
  timelyOpportunityExpired : Check
  deriving Repr, DecidableEq

inductive NoticeCompliance where
  | notTriggered | pending | satisfied | violated | missing | conflict | reserved
  deriving Repr, DecidableEq

def noticeDuty (n : NoticeInput) : Check := n.actuallyRefused

def noticeCompliance (n : NoticeInput) : NoticeCompliance :=
  match n.actuallyRefused with
  | .refuted => .notTriggered
  | .missing => .missing
  | .conflict => .conflict
  | .reserved => .reserved
  | .established =>
      match n.notifiedLessor with
      | .established =>
          match n.timely with
          | .established => .satisfied
          | .refuted => .violated
          | .missing => .missing
          | .conflict => .conflict
          | .reserved => .reserved
      | .refuted =>
          match n.timelyOpportunityExpired with
          | .established => .violated
          | .refuted => .pending
          | .missing => .missing
          | .conflict => .conflict
          | .reserved => .reserved
      | .missing => .missing
      | .conflict => .conflict
      | .reserved => .reserved

/-- 拒收资格、通知义务是否触发、通知履行情况三个输出分别保留。 -/
def assess (c : RefusalInput) (n : NoticeInput) :
    RefusalAssessment × Check × NoticeCompliance :=
  (assessRefusal c, noticeDuty n, noticeCompliance n)

/-! ## 全称定理：构成要件、时间边界及证据分离 -/

theorem require_established_iff (a b : Check) :
    requireFact a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem either_established_iff (a b : Check) :
    eitherRoute a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem either_commutes (a b : Check) : eitherRoute a b = eitherRoute b a := by
  cases a <;> cases b <;> rfl

theorem art740_window_invalid (q d e : Nat) (delivery : Evidence (Option Nat))
    (h : q < d ∨ e ≤ d) : elapsedNonDelivery q d e delivery = .conflict := by
  simp [elapsedNonDelivery, h]

theorem art740_window_not_expired (q d e : Nat) (delivery : Evidence (Option Nat))
    (hd : d ≤ q) (he : d < e) (hq : q ≤ e) :
    elapsedNonDelivery q d e delivery = .refuted := by
  simp [elapsedNonDelivery, show ¬ (q < d ∨ e ≤ d) by omega, hq]

theorem art740_no_delivery_after_window (q d e : Nat) (he : d < e) (hq : e < q) :
    elapsedNonDelivery q d e (.known none) = .established := by
  simp [elapsedNonDelivery, show ¬ (q < d ∨ e ≤ d) by omega, show ¬ q ≤ e by omega]

theorem art740_timely_delivery_blocks_delay (q d e delivered : Nat)
    (he : d < e) (hq : e < q) (ht : delivered ≤ e) :
    elapsedNonDelivery q d e (.known (some delivered)) = .refuted := by
  simp [elapsedNonDelivery, show ¬ (q < d ∨ e ≤ d) by omega,
    show ¬ q ≤ e by omega, show ¬ q < delivered by omega, ht]

theorem art740_late_delivery_preserves_window_failure (q d e delivered : Nat)
    (he : d < e) (ht : e < delivered) (hq : delivered ≤ q) :
    elapsedNonDelivery q d e (.known (some delivered)) = .established := by
  simp [elapsedNonDelivery, show ¬ (q < d ∨ e ≤ d) by omega,
    show ¬ q ≤ e by omega, show ¬ q < delivered by omega, show ¬ delivered ≤ e by omega]

theorem art740_future_delivery_conflicts (q d e delivered : Nat)
    (he : d < e) (hq : e < q) (ht : q < delivered) :
    elapsedNonDelivery q d e (.known (some delivered)) = .conflict := by
  simp [elapsedNonDelivery, show ¬ (q < d ∨ e ≤ d) by omega, show ¬ q ≤ e by omega, ht]

theorem art740_delivery_unresolved (q d e : Nat) (he : d < e) (hq : e < q) :
    elapsedNonDelivery q d e .missing = .missing ∧
    elapsedNonDelivery q d e .conflict = .conflict ∧
    elapsedNonDelivery q d e .reserved = .reserved := by
  simp [elapsedNonDelivery, show ¬ (q < d ∨ e ≤ d) by omega, show ¬ q ≤ e by omega]

theorem art740_no_demand (q : Nat) (deadline : Evidence Nat)
    (delivery : Evidence (Option Nat)) :
    afterDemand q ⟨.known none, deadline⟩ delivery = .refuted := by rfl

theorem art740_demand_unresolved (q : Nat) (deadline : Evidence Nat)
    (delivery : Evidence (Option Nat)) :
    afterDemand q ⟨.missing, deadline⟩ delivery = .missing ∧
    afterDemand q ⟨.conflict, deadline⟩ delivery = .conflict ∧
    afterDemand q ⟨.reserved, deadline⟩ delivery = .reserved := by
  exact ⟨rfl, rfl, rfl⟩

theorem art740_deadline_unresolved (q d : Nat) (delivery : Evidence (Option Nat))
    (hd : d ≤ q) :
    afterDemand q ⟨.known (some d), .missing⟩ delivery = .missing ∧
    afterDemand q ⟨.known (some d), .conflict⟩ delivery = .conflict ∧
    afterDemand q ⟨.known (some d), .reserved⟩ delivery = .reserved := by
  simp [afterDemand, show ¬ q < d by omega]

theorem art740_right_iff (c : RefusalInput) :
    refusalRight c = .established ↔
      c.sellerDeliveryBreach = .established ∧
      (c.seriousNonconformity = .established ∨
        (c.notDeliveredAsAgreed = .established ∧
          (afterDemand c.asOf c.lesseeDemand c.delivery = .established ∨
           afterDemand c.asOf c.lessorDemand c.delivery = .established))) := by
  simp only [refusalRight, delayGround, require_established_iff, either_established_iff]

theorem art740_breach_gates_both_routes (c : RefusalInput) (s : Check)
    (hs : s ≠ .established) :
    let c' := { c with sellerDeliveryBreach := s }
    (assessRefusal c').seriousRoute = s ∧
    (assessRefusal c').delayRoute = s ∧ refusalRight c' = s := by
  cases s <;> simp_all [assessRefusal, refusalRight, requireFact]

theorem art740_serious_sufficient (c : RefusalInput)
    (hb : c.sellerDeliveryBreach = .established)
    (hs : c.seriousNonconformity = .established) : refusalRight c = .established := by
  exact (art740_right_iff c).2 ⟨hb, Or.inl hs⟩

theorem art740_either_demander_sufficient (c : RefusalInput)
    (hb : c.sellerDeliveryBreach = .established)
    (hn : c.notDeliveredAsAgreed = .established)
    (hd : afterDemand c.asOf c.lesseeDemand c.delivery = .established ∨
      afterDemand c.asOf c.lessorDemand c.delivery = .established) :
    refusalRight c = .established := by
  exact (art740_right_iff c).2 ⟨hb, Or.inr ⟨hn, hd⟩⟩

theorem art740_agreed_delivery_blocks_delay (c : RefusalInput)
    (hn : c.notDeliveredAsAgreed = .refuted) : delayGround c = .refuted := by
  simp [delayGround, hn, requireFact]

theorem art740_demanders_symmetric (c : RefusalInput) :
    refusalRight { c with lesseeDemand := c.lessorDemand, lessorDemand := c.lesseeDemand } =
      refusalRight c := by
  simp only [refusalRight, delayGround]
  rw [either_commutes (afterDemand c.asOf c.lessorDemand c.delivery)]

theorem art740_notice_duty_iff (n : NoticeInput) :
    noticeDuty n = .established ↔ n.actuallyRefused = .established := by rfl

theorem art740_notice_satisfied_iff (n : NoticeInput) :
    noticeCompliance n = .satisfied ↔
      n.actuallyRefused = .established ∧ n.notifiedLessor = .established ∧
      n.timely = .established := by
  rcases n with ⟨a, l, t, w⟩
  cases a <;> cases l <;> simp [noticeCompliance]
  all_goals cases t <;> cases w <;> decide

theorem art740_notice_violated_iff (n : NoticeInput) :
    noticeCompliance n = .violated ↔
      n.actuallyRefused = .established ∧
      ((n.notifiedLessor = .established ∧ n.timely = .refuted) ∨
       (n.notifiedLessor = .refuted ∧ n.timelyOpportunityExpired = .established)) := by
  rcases n with ⟨a, l, t, w⟩
  cases a <;> cases l <;> simp [noticeCompliance]
  all_goals cases t <;> cases w <;> decide

theorem art740_no_actual_refusal (notified timely expired : Check) :
    noticeDuty ⟨.refuted, notified, timely, expired⟩ = .refuted ∧
    noticeCompliance ⟨.refuted, notified, timely, expired⟩ = .notTriggered := by
  exact ⟨rfl, rfl⟩

theorem art740_actual_refusal_unresolved (notified timely expired : Check) :
    noticeCompliance ⟨.missing, notified, timely, expired⟩ = .missing ∧
    noticeCompliance ⟨.conflict, notified, timely, expired⟩ = .conflict ∧
    noticeCompliance ⟨.reserved, notified, timely, expired⟩ = .reserved := by
  exact ⟨rfl, rfl, rfl⟩

theorem art740_notification_unresolved (timely expired : Check) :
    noticeCompliance ⟨.established, .missing, timely, expired⟩ = .missing ∧
    noticeCompliance ⟨.established, .conflict, timely, expired⟩ = .conflict ∧
    noticeCompliance ⟨.established, .reserved, timely, expired⟩ = .reserved := by
  exact ⟨rfl, rfl, rfl⟩

theorem art740_timeliness_unresolved (expired : Check) :
    noticeCompliance ⟨.established, .established, .missing, expired⟩ = .missing ∧
    noticeCompliance ⟨.established, .established, .conflict, expired⟩ = .conflict ∧
    noticeCompliance ⟨.established, .established, .reserved, expired⟩ = .reserved := by
  exact ⟨rfl, rfl, rfl⟩

theorem art740_no_notice_still_timely (timely : Check) :
    noticeCompliance ⟨.established, .refuted, timely, .refuted⟩ = .pending := by rfl

theorem art740_no_notice_expired (timely : Check) :
    noticeCompliance ⟨.established, .refuted, timely, .established⟩ = .violated := by rfl

theorem art740_notice_window_unresolved (timely : Check) :
    noticeCompliance ⟨.established, .refuted, timely, .missing⟩ = .missing ∧
    noticeCompliance ⟨.established, .refuted, timely, .conflict⟩ = .conflict ∧
    noticeCompliance ⟨.established, .refuted, timely, .reserved⟩ = .reserved := by
  exact ⟨rfl, rfl, rfl⟩

theorem art740_refusal_independent_of_notice (c : RefusalInput) (n₁ n₂ : NoticeInput) :
    (assess c n₁).1 = (assess c n₂).1 := by rfl

theorem art740_notice_independent_of_right (c₁ c₂ : RefusalInput) (n : NoticeInput) :
    (assess c₁ n).2 = (assess c₂ n).2 := by rfl

theorem art740_absent_notice_does_not_remove_right (c : RefusalInput)
    (timely : Check) (h : refusalRight c = .established) :
    (assess c ⟨.established, .refuted, timely, .established⟩).1.right = .established ∧
    (assess c ⟨.established, .refuted, timely, .established⟩).2 = (.established, .violated) := by
  exact ⟨h, rfl⟩

/-! ## 非空具体算例（假设事实夹具，不是真实裁判） -/

private def noDemand : Demand := ⟨.known none, .missing⟩
private def demand10to20 : Demand := ⟨.known (some 10), .known 20⟩
private def sample : RefusalInput :=
  ⟨21, .established, .refuted, .established, demand10to20, noDemand, .known none⟩

theorem art740_serious_examples :
    refusalRight { sample with seriousNonconformity := .established, lesseeDemand := noDemand, notDeliveredAsAgreed := .refuted } = .established ∧
    refusalRight { sample with seriousNonconformity := .established, sellerDeliveryBreach := .refuted } = .refuted ∧
    refusalRight { sample with lesseeDemand := noDemand } = .refuted := by decide

theorem art740_lessee_demand_example : refusalRight sample = .established := by decide

theorem art740_lessor_demand_example :
    refusalRight { sample with lesseeDemand := noDemand, lessorDemand := demand10to20 } =
      .established := by decide

theorem art740_window_examples :
    refusalRight { sample with asOf := 19 } = .refuted ∧
    refusalRight { sample with asOf := 20 } = .refuted ∧
    refusalRight sample = .established ∧
    refusalRight { sample with delivery := .known (some 20) } = .refuted ∧
    refusalRight { sample with delivery := .known (some 21) } = .established ∧
    refusalRight { sample with delivery := .known (some 22) } = .conflict := by decide

theorem art740_evidence_examples :
    refusalRight { sample with delivery := .missing } = .missing ∧
    refusalRight { sample with delivery := .conflict } = .conflict ∧
    refusalRight { sample with lesseeDemand := ⟨.known (some 10), .reserved⟩ } = .reserved ∧
    refusalRight { sample with lesseeDemand := ⟨.known (some 10), .known 10⟩ } = .conflict ∧
    refusalRight { sample with seriousNonconformity := .reserved, lesseeDemand := noDemand } = .reserved ∧
    refusalRight { sample with seriousNonconformity := .established, delivery := .conflict } = .established ∧
    (assessRefusal { sample with seriousNonconformity := .established, delivery := .conflict }).delayRoute = .conflict := by decide

theorem art740_notification_examples :
    noticeCompliance ⟨.established, .established, .established, .missing⟩ = .satisfied ∧
    noticeCompliance ⟨.established, .established, .refuted, .missing⟩ = .violated ∧
    noticeCompliance ⟨.established, .refuted, .reserved, .refuted⟩ = .pending ∧
    noticeCompliance ⟨.established, .refuted, .reserved, .reserved⟩ = .reserved ∧
    noticeCompliance ⟨.established, .refuted, .missing, .missing⟩ = .missing ∧
    noticeCompliance ⟨.established, .refuted, .missing, .conflict⟩ = .conflict ∧
    noticeCompliance ⟨.established, .refuted, .missing, .established⟩ = .violated ∧
    noticeCompliance ⟨.refuted, .established, .established, .missing⟩ = .notTriggered ∧
    noticeCompliance ⟨.missing, .established, .established, .missing⟩ = .missing ∧
    noticeCompliance ⟨.conflict, .established, .established, .missing⟩ = .conflict ∧
    (assess { sample with sellerDeliveryBreach := .refuted }
      ⟨.established, .established, .established, .missing⟩).1.right = .refuted ∧
    (assess { sample with sellerDeliveryBreach := .refuted }
      ⟨.established, .refuted, .missing, .established⟩).2 = (.established, .violated) := by decide

/-- 全称前提具有真实可构造见证：两名催告人各自独立充分，已过及时通知机会时，权利与通知违约可并存。 -/
theorem art740_nonempty_witnesses :
    ∃ c : RefusalInput,
      c.sellerDeliveryBreach = .established ∧ c.notDeliveredAsAgreed = .established ∧
      afterDemand c.asOf c.lesseeDemand c.delivery = .established ∧
      afterDemand c.asOf c.lessorDemand c.delivery = .refuted ∧
      refusalRight c = .established ∧
      refusalRight { c with lesseeDemand := c.lessorDemand, lessorDemand := c.lesseeDemand } = .established ∧
      (assess c ⟨.established, .refuted, .missing, .established⟩).2 = (.established, .violated) := by
  exact ⟨sample, by decide⟩

def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《民法典》第740条：融资租赁拒收与通知分别核验"
  IO.println s!"    - 承租人/出租人分别催告：{repr (refusalRight sample)} / {repr (refusalRight { sample with lesseeDemand := noDemand, lessorDemand := demand10to20 })}"
  IO.println s!"    - 第19/20/21时点：{repr (refusalRight { sample with asOf := 19 })} / {repr (refusalRight { sample with asOf := 20 })} / {repr (refusalRight sample)}"
  IO.println s!"    - 有拒收权但已逾及时通知时限仍未通知：{repr (assess sample ⟨.established, .refuted, .missing, .established⟩)}"

end CnLaw.Semantics.FinanceLeaseRefusal
