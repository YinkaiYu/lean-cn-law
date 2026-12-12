import CnLawNational.S.Economic.S064

/-!
《个人信息保护法》第 13、20–23、55–56、59 条（2021-11-01 起施行）。
核对境内一般个人信息处理链中的特定义务。每一环的角色、触发事实、证据和适法性
由外部审查。仅审查已届满的留存窗口，年数按实际完整保留的周年计。
-/
namespace CnLaw.Semantics.HandlingChain

open CnLawNational.S.Economic.S064 in
theorem source_locations :
    s_13.live "2" ∧ s_20.live "1" ∧ s_21.live "1" ∧ s_21.live "2" ∧
    s_21.live "3" ∧ s_22.live "1" ∧ s_23.live "1" ∧ s_55.hasPath [1, 3] = true ∧
    [[1, 1], [1, 2], [1, 3]].all s_56.hasPath = true ∧ s_56.live "2" ∧ s_59.live "1" := by
  decide

/-- 第 13 条。独立事由限第 1 款第 2 至 7 项，且已核实适用于这一次处理。 -/
inductive Basis where
  | consent | independent | unresolved
  deriving DecidableEq, Repr

inductive Result where
  | met | gap | review
  deriving DecidableEq, Repr

/-- 第 23 条提供时的单独同意，与第 22、23 条接收方改变目的或方式时的重新同意
分别调用。法律基础待核时不据同意证据单独判定。 -/
def permission (basis : Basis) (obtained : Bool) : Result :=
  match basis with
  | .independent => .met
  | .consent => if obtained then .met else .gap
  | .unresolved => .review

theorem permission_iff (b : Basis) (o : Bool) :
    permission b o = .met ↔ b = .independent ∨ (b = .consent ∧ o = true) := by
  cases b <;> cases o <;> decide

/-- 多项义务并查，已查实的缺项不能被另一个待核项目覆盖。 -/
def combine (a b : Result) : Result :=
  if a == .gap || b == .gap then .gap
  else if a == .review || b == .review then .review else .met

theorem combine_met (a b : Result) :
    combine a b = .met ↔ a = .met ∧ b = .met := by
  cases a <;> cases b <;> decide

theorem combine_gap (a b : Result) :
    combine a b = .gap ↔ a = .gap ∨ b = .gap := by
  cases a <;> cases b <;> decide

/-- 评估的三个内容项分别核对是否覆盖，不判断结论是否有利。 -/
structure Assessment where
  prior : Bool
  lawfulProperNecessary : Bool
  impactAndRisk : Bool
  safeguards : Bool
  recorded : Bool
  reportYears : Nat
  recordYears : Nat
  deriving Repr

def assessed (a : Assessment) : Bool :=
  a.prior && a.lawfulProperNecessary && a.impactAndRisk && a.safeguards &&
    a.recorded && decide (3 ≤ min a.reportYears a.recordYears)

theorem assessment_iff (a : Assessment) :
    assessed a = true ↔ a.prior = true ∧ a.lawfulProperNecessary = true ∧
      a.impactAndRisk = true ∧ a.safeguards = true ∧ a.recorded = true ∧
      3 ≤ a.reportYears ∧ 3 ≤ a.recordYears := by
  simp [assessed, and_assoc, Nat.le_min]

theorem short_retention (a : Assessment) (h : a.reportYears < 3 ∨ a.recordYears < 3) :
    assessed a = false := by
  apply Bool.eq_false_iff.mpr
  intro hyes
  have hboth := (assessment_iff a).mp hyes
  omega

/-- 第二十一条第二款四种退出原因共用一个返还或删除规则。 -/
inductive Exit where
  | inForce | neverEffective | invalid | revoked | terminated
  deriving DecidableEq, Repr

structure Mandate where
  termsComplete : Bool
  supervised : Bool
  withinTerms : Bool
  secured : Bool
  assisted : Bool
  subcontracted : Bool
  handlerAgreed : Bool
  status : Exit
  returned : Bool
  deleted : Bool
  retained : Bool
  deriving Repr

def mandateOK (m : Mandate) : Bool :=
  m.termsComplete && m.supervised && m.withinTerms && m.secured && m.assisted &&
    (!m.subcontracted || m.handlerAgreed) &&
    (m.status == .inForce || ((m.returned || m.deleted) && !m.retained))

theorem mandate_iff (m : Mandate) :
    mandateOK m = true ↔ m.termsComplete = true ∧ m.supervised = true ∧
      m.withinTerms = true ∧ m.secured = true ∧ m.assisted = true ∧
      (m.subcontracted = false ∨ m.handlerAgreed = true) ∧
      (m.status = .inForce ∨ ((m.returned = true ∨ m.deleted = true) ∧ m.retained = false)) := by
  simp [mandateOK, and_assoc]

theorem retained_copy (m : Mandate) (h : m.status ≠ .inForce) (copy : m.retained = true) :
    mandateOK m = false := by
  simp [mandateOK, h, copy]

theorem no_authority (m : Mandate) (sub : m.subcontracted = true) (h : m.handlerAgreed = false) :
    mandateOK m = false := by
  simp [mandateOK, sub, h]

/-- 变更检查只覆盖目的或方式变更，不把原提供方的单独同意当作重新同意。 -/
inductive Change where
  | unchanged
  | changed (basis : Basis) (renewed : Bool)
  deriving Repr

def renewal : Change → Result
  | .unchanged => .met
  | .changed b r => permission b r

structure Identity where
  name : Bool
  contact : Bool
  deriving Repr

structure Provision where
  recipient : Identity
  purpose : Bool
  method : Bool
  kinds : Bool
  withinScope : Bool
  basis : Basis
  separate : Bool
  change : Change
  deriving Repr

/-- 同一链上可有多环，每环只核对应条款。联合决定、承继转移如另有第 55 条事由，
须据实设置 otherTrigger。委托与提供直接命中第 55 条第 3 项。 -/
inductive Step where
  | joint (rightsDutiesAgreed : Bool) (otherTrigger : Bool)
  | entrust (m : Mandate)
  | succeed (recipient : Identity) (continued : Bool) (change : Change) (otherTrigger : Bool)
  | provide (p : Provision)
  deriving Repr

def needsAssessment : Step → Bool
  | .joint _ t | .succeed _ _ _ t => t
  | .entrust _ | .provide _ => true

def check (ok : Bool) : Result := if ok then .met else .gap

def specific : Step → Result
  | .joint agreed _ => check agreed
  | .entrust m => check (mandateOK m)
  | .succeed r continued c _ => combine (check (r.name && r.contact && continued)) (renewal c)
  | .provide p =>
    combine (check (p.recipient.name && p.recipient.contact && p.purpose && p.method &&
      p.kinds && p.withinScope)) (combine (permission p.basis p.separate) (renewal p.change))

def examine (s : Step) (a : Assessment) : Result :=
  combine (specific s) (check (!needsAssessment s || assessed a))

theorem check_iff (b : Bool) : check b = .met ↔ b = true := by cases b <;> decide

theorem examine_iff (s : Step) (a : Assessment) :
    examine s a = .met ↔ specific s = .met ∧
      (needsAssessment s = false ∨ assessed a = true) := by
  simp [examine, combine_met, check_iff]

theorem joint_iff (agreed other : Bool) (a : Assessment) :
    examine (.joint agreed other) a = .met ↔
      agreed = true ∧ (other = false ∨ assessed a = true) := by
  simp [examine_iff, specific, check_iff, needsAssessment]

theorem entrusted_iff (m : Mandate) (a : Assessment) :
    examine (.entrust m) a = .met ↔ mandateOK m = true ∧ assessed a = true := by
  simp [examine_iff, specific, check_iff, needsAssessment]

theorem succession_iff (r : Identity) (continued other : Bool) (c : Change) (a : Assessment) :
    examine (.succeed r continued c other) a = .met ↔
      r.name = true ∧ r.contact = true ∧ continued = true ∧ renewal c = .met ∧
      (other = false ∨ assessed a = true) := by
  simp [examine_iff, specific, combine_met, check_iff, needsAssessment, and_assoc]

theorem provision_iff (p : Provision) (a : Assessment) :
    examine (.provide p) a = .met ↔
      p.recipient.name = true ∧ p.recipient.contact = true ∧ p.purpose = true ∧
      p.method = true ∧ p.kinds = true ∧ p.withinScope = true ∧
      permission p.basis p.separate = .met ∧ renewal p.change = .met ∧ assessed a = true := by
  simp [examine_iff, specific, combine_met, check_iff, needsAssessment, and_assoc]

theorem assessment_gap (p : Provision) (a : Assessment) (h : assessed a = false) :
    examine (.provide p) a = .gap := by
  simp [examine, combine_gap, check, needsAssessment, h]

theorem separate_not_renewal (p : Provision) (a : Assessment) :
    examine (.provide {p with separate := true, change := .changed .consent false}) a = .gap := by
  simp [examine, specific, combine_gap, renewal, permission]

/-- 一条非空链，已核事实与各环的影响评估逐项配对。 -/
def chain (first : Step × Assessment) (rest : List (Step × Assessment)) : Result :=
  rest.foldr (fun e acc => combine (examine e.1 e.2) acc) (examine first.1 first.2)

theorem chain_iff (x : Step × Assessment) (xs : List (Step × Assessment)) :
    chain x xs = .met ↔ ∀ e ∈ x :: xs, examine e.1 e.2 = .met := by
  induction xs with
  | nil => simp [chain]
  | cons y ys ih =>
    change combine (examine y.1 y.2) (chain x ys) = .met ↔ _
    rw [combine_met, ih]
    simp only [List.forall_mem_cons, and_left_comm]

theorem chain_gap_iff (x : Step × Assessment) (xs : List (Step × Assessment)) :
    chain x xs = .gap ↔ ∃ e ∈ x :: xs, examine e.1 e.2 = .gap := by
  induction xs with
  | nil => simp [chain]
  | cons y ys ih =>
    change combine (examine y.1 y.2) (chain x ys) = .gap ↔ _
    rw [combine_gap, ih]
    simp [or_left_comm]

theorem chain_review_iff (x : Step × Assessment) (xs : List (Step × Assessment)) :
    chain x xs = .review ↔
      (∀ e ∈ x :: xs, examine e.1 e.2 ≠ .gap) ∧
      (∃ e ∈ x :: xs, examine e.1 e.2 = .review) := by
  have h : chain x xs = .review ↔ chain x xs ≠ .gap ∧ chain x xs ≠ .met := by
    cases chain x xs <;> decide
  rw [h, Ne, Ne, chain_gap_iff, chain_iff]
  constructor
  · rintro ⟨ng, nm⟩
    have good : ∀ e ∈ x :: xs, examine e.1 e.2 ≠ .gap := fun e he hg => ng ⟨e, he, hg⟩
    refine ⟨good, ?_⟩
    apply Classical.byContradiction
    intro nr
    apply nm
    intro e he
    cases hh : examine e.1 e.2 with
    | met => rfl
    | gap => exact (good e he hh).elim
    | review => exact (nr ⟨e, he, hh⟩).elim
  · rintro ⟨u, e, he, hr⟩
    constructor
    · rintro ⟨a, ha, hg⟩
      exact u a ha hg
    · intro allMet
      rw [allMet e he] at hr
      contradiction

private def full : Assessment := ⟨true, true, true, true, true, 3, 3⟩
private def exampleOffer : Provision :=
  ⟨⟨true, true⟩, true, true, true, true, .independent, false, .unchanged⟩

example : examine (.provide exampleOffer) full = .met := by decide
example : examine (.provide {exampleOffer with basis := .consent}) full = .gap := by decide
example : examine (.provide {exampleOffer with basis := .unresolved}) full = .review := by decide
example : chain (.joint true false, full)
    [(.provide exampleOffer, {full with reportYears := 2})] = .gap := by decide

end CnLaw.Semantics.HandlingChain
