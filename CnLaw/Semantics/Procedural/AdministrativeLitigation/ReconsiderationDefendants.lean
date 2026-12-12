import CnLawNational.S.Procedural.S002

/-!
行政诉讼法第 26 条第 2 款，行诉法解释第 22、133–135 条。
限同一原机关、同一复议机关作出且已送达的复议决定。按可区分的处理内容输入，
不处理复议机关逾期不决定、特殊主体资格及撤并承继。待核不表示没有适格被告。
-/
namespace CnLaw.Semantics.ReconsiderationDefendants
open CnLawNational.S.Procedural.S002

theorem sources_live : (⟨s_26, "2", some 1⟩ : Loc).inForce = true := by decide

/-- 处理结果不变时，认定依据的变化。 -/
inductive Revision where
  | unchanged | factsAndEvidence | legalBasis | both

inductive Object where
  | application | request

inductive Dismissal where
  | failsAdmission | otherEstablished | unknown

inductive Part where
  | sameResult (revision : Revision)
  | changedResult
  | declaredVoid
  /-- 仅因违反法定程序确认违法且处理结果不变。 -/
  | proceduralIllegalityOnly
  | otherIllegality
  | dismissed (what : Object) (ground : Dismissal)
  | nonAcceptance
  | unclear

inductive Kind where
  | kept | changed | nonAcceptance | unresolved
  deriving DecidableEq

/-- 因不符受理条件驳回与决定不予受理是两种输入。 -/
def classify : Part → Kind
  | .sameResult _ | .proceduralIllegalityOnly | .dismissed _ .otherEstablished => .kept
  | .changedResult | .declaredVoid | .otherIllegality => .changed
  | .nonAcceptance => .nonAcceptance
  | .dismissed _ .failsAdmission | .dismissed _ .unknown | .unclear => .unresolved

inductive Route where
  | upheld | mixed | changed | verify
  deriving DecidableEq

/-- 对同一份复议决定的全部处理内容汇总。仅以改变与不予受理组成的混合案另核。 -/
def combine (ks : List Kind) : Route :=
  if .unresolved ∈ ks then .verify
  else if .kept ∈ ks then
    if .changed ∈ ks ∨ .nonAcceptance ∈ ks then .mixed else .upheld
  else if .changed ∈ ks ∧ .nonAcceptance ∉ ks then .changed else .verify

def route (xs : List Part) : Route := combine (xs.map classify)

theorem order_independent {xs ys : List Part} (h : xs.Perm ys) : route xs = route ys := by
  have hm := h.map classify
  simp only [route, combine, hm.mem_iff]

theorem empty : route [] = .verify := by decide

theorem unresolved_part {xs : List Part} {p} (hp : p ∈ xs) (hc : classify p = .unresolved) :
    route xs = .verify := by
  have hu : Kind.unresolved ∈ xs.map classify := List.mem_map.mpr ⟨p, hp, hc⟩
  simp [route, combine, hu]

theorem dismissal_exception (o) :
    route [.dismissed o .failsAdmission] = .verify ∧
    route [.dismissed o .unknown] = .verify ∧
    route [.dismissed o .otherEstablished] = .upheld := by
  cases o <;> decide

theorem changed_iff (ks) : combine ks = .changed ↔
    .changed ∈ ks ∧ .kept ∉ ks ∧ .nonAcceptance ∉ ks ∧ .unresolved ∉ ks := by
  unfold combine
  grind

theorem mixed_iff (ks) : combine ks = .mixed ↔
    .kept ∈ ks ∧ (.changed ∈ ks ∨ .nonAcceptance ∈ ks) ∧ .unresolved ∉ ks := by
  unfold combine
  grind

inductive Defendants where
  | joint | reviewBodyAlone | verify
  deriving DecidableEq

def defendants : Route → Defendants
  | .upheld | .mixed => .joint
  | .changed => .reviewBodyAlone
  | .verify => .verify

theorem joint_iff (ks) : defendants (combine ks) = .joint ↔
    .kept ∈ ks ∧ .unresolved ∉ ks := by
  unfold combine
  grind [defendants]

theorem revisions (v) : defendants (route [.sameResult v]) = .joint := by cases v <;> decide

theorem declarations :
    defendants (route [.declaredVoid]) = .reviewBodyAlone ∧
    defendants (route [.otherIllegality]) = .reviewBodyAlone ∧
    defendants (route [.proceduralIllegalityOnly]) = .joint := by decide

inductive Body where
  | original | reviewing
  deriving DecidableEq

def other : Body → Body
  | .original => .reviewing
  | .reviewing => .original

inductive Step where
  | beforeAdvice | agreedAfterAdvice | refusedAfterAdvice
  deriving DecidableEq

inductive Complaint where
  | both
  | only (named : Body) (step : Step)
  deriving DecidableEq

inductive Joinder where
  | alreadyBoth | advise (missing : Body) | plaintiffAdds (missing : Body)
  | courtLists (missing : Body) | checkSeparately
  deriving DecidableEq

/-- 仅在单纯维持范围内推演第 134 条第 1 款的告知及追加程序。 -/
def joinder : Route → Complaint → Joinder
  | .upheld, .both => .alreadyBoth
  | .upheld, .only b .beforeAdvice => .advise (other b)
  | .upheld, .only b .agreedAfterAdvice => .plaintiffAdds (other b)
  | .upheld, .only b .refusedAfterAdvice => .courtLists (other b)
  | _, _ => .checkSeparately

theorem court_adds_iff (r c b) :
    joinder r c = .courtLists b ↔ r = .upheld ∧ c = .only (other b) .refusedAfterAdvice := by
  cases c with
  | both => cases r <;> cases b <;> decide
  | only a s => cases r <;> cases b <;> cases a <;> cases s <;> decide

theorem advise_first (b) : joinder .upheld (.only b .beforeAdvice) = .advise (other b) := rfl

/-- 仅表示第 134 条第 3 款确定级别管辖的依据，不指定具体法院。 -/
def originalSetsLevel (r : Route) : Bool := defendants r == .joint

theorem original_level_iff (r) :
    originalSetsLevel r = true ↔ r = .upheld ∨ r = .mixed := by cases r <;> decide

inductive Issue where
  | originalAct | reconsideration
  deriving DecidableEq

/-- 举证责任主体集合与实际实施举证的机关分开。 -/
def bearsBurden (i : Issue) (b : Body) : Bool :=
  i == .originalAct || b == .reviewing

/-- 第 135 条第 1 款所确定的事项。空表仅表示本分支不推定审查范围。 -/
def issuesForJointReview (r : Route) : List Issue :=
  if r = .upheld then [.originalAct, .reconsideration] else []

def canPresentAlone (r : Route) (i : Issue) (b : Body) : Bool :=
  (issuesForJointReview r).contains i && bearsBurden i b

theorem original_shared (b) :
    bearsBurden .originalAct b = true ∧ bearsBurden .originalAct (other b) = true ∧
    canPresentAlone .upheld .originalAct b = true := by cases b <;> decide

theorem review_burden (b) : bearsBurden .reconsideration b = true ↔ b = .reviewing := by
  cases b <;> decide

theorem both_reviewed (v) :
    issuesForJointReview (route [.sameResult v]) = [.originalAct,.reconsideration] := by
  cases v <;> decide

/-- 第 135 条第 3 款的证据可用依据，仅针对复议机关在复议程序中依法收集、补充的证据。 -/
def maySupportBoth (r : Route) (lawfulInReview : Bool) : Bool :=
  defendants r == .joint && lawfulInReview

theorem evidence_iff (r lawful) : maySupportBoth r lawful = true ↔
    (r = .upheld ∨ r = .mixed) ∧ lawful = true := by
  cases r <;> cases lawful <;> decide

theorem refusal_after_revision (v b) :
    let r := route [.sameResult v]
    defendants r = .joint ∧ joinder r (.only b .refusedAfterAdvice) = .courtLists (other b) ∧
    originalSetsLevel r = true := by
  cases v <;> cases b <;> decide

theorem mixed_examples (v) :
    defendants (route [.sameResult v,.changedResult]) = .joint ∧
    originalSetsLevel (route [.nonAcceptance,.sameResult v]) = true ∧
    route [.sameResult v,.dismissed .application .failsAdmission] = .verify := by
  cases v <;> decide

def demoOutput : IO Unit := do
  let r := route [.sameResult .legalBasis]
  IO.println "复议改用规范依据而结果不变，原告仅诉复议机关，经告知拒绝追加"
  if joinder r (.only .reviewing .refusedAfterAdvice) == .courtLists .original then
    IO.println s!"    - 法院将原机关列为共同被告，按原机关确定级别管辖：{originalSetsLevel r}"

end CnLaw.Semantics.ReconsiderationDefendants
