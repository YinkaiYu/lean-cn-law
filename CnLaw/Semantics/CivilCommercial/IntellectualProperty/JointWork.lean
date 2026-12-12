import Init

/-!
《著作权法》（2020年修正，2021年6月1日起施行）第14条及
《著作权法实施条例》（2013年修订，3月1日起施行）第9条。
限适用现行法、合作创作关系已查明且无其他权属变动的场景。
全国骨架 CnLawNational/S/CivilCommercial/S004.lean 的 s_14 有三款。
-/

namespace CnLaw.Semantics.JointWork

structure Creator where
  /-- 本人实际参与创作。 -/
  participated : Bool
  /-- 其余实际参与合作创作的人数，已去重并排除本人。 -/
  others : Nat
  deriving Repr

def coauthor (c : Creator) : Bool := c.participated && decide (0 < c.others)

theorem coauthor_iff (c : Creator) :
    coauthor c = true ↔ c.participated = true ∧ 0 < c.others := by
  simp [coauthor]

inductive Act where
  | transfer
  | exclusiveLicence
  | pledge
  | otherRights
  deriving DecidableEq, Repr

/-- 第14条第2款中不能援引“不得阻止”的三种行权方式。 -/
def excluded : Act → Bool
  | .otherRights => false
  | _ => true

theorem excluded_iff (a : Act) :
    excluded a = true ↔ a = .transfer ∨ a = .exclusiveLicence ∨ a = .pledge := by
  cases a <;> simp [excluded]

inductive Talks where
  | agreed
  | unresolved
  /-- 已确认无法协商一致，阻止行权的正当理由由外部认定。 -/
  | deadlock (justified : Option Bool)
  deriving DecidableEq, Repr

inductive Exercise where
  | outside
  | byAgreement
  | cannotBlock
  | noOverride
  | review
  deriving DecidableEq, Repr

/-- 整体行权。noOverride 只表示本款不能排除对方阻止，不判定行为效力。 -/
def whole (c : Creator) (t : Talks) (a : Act) : Exercise :=
  if coauthor c then
    match t with
    | .agreed => .byAgreement
    | .unresolved => .review
    | .deadlock justified =>
      if excluded a then .noOverride else
        match justified with
        | none => .review
        | some true => .noOverride
        | some false => .cannotBlock
  else .outside

theorem outside_iff (c : Creator) (t : Talks) (a : Act) :
    whole c t a = .outside ↔ c.participated = false ∨ c.others = 0 := by
  simp only [whole]
  split
  · next h =>
      obtain ⟨hp, hn⟩ := (coauthor_iff c).mp h
      simp only [hp, Nat.ne_of_gt hn]
      split <;> simp
      split <;> try simp
      split <;> simp
  · next h =>
      simp [coauthor] at h
      cases hp : c.participated <;> simp_all

theorem agreement (c : Creator) (a : Act) (h : coauthor c = true) :
    whole c .agreed a = .byAgreement := by simp [whole, h]

theorem cannot_block_iff (c : Creator) (t : Talks) (a : Act) :
    whole c t a = .cannotBlock ↔
      coauthor c = true ∧ t = .deadlock (some false) ∧ a = .otherRights := by
  by_cases hc : coauthor c = true
  case neg => simp [whole, hc]
  cases t with
  | agreed | unresolved => simp [whole, hc]
  | deadlock why =>
    cases why with
    | none => cases a <;> simp [whole, excluded, hc]
    | some b => cases b <;> cases a <;> simp [whole, excluded, hc]

theorem excluded_deadlock (c : Creator) (a : Act) (why : Option Bool)
    (hc : coauthor c = true) (ha : excluded a = true) :
    whole c (.deadlock why) a = .noOverride := by simp [whole, hc, ha]

theorem grounds_matter (c : Creator) (h : coauthor c = true) :
    whole c (.deadlock none) .otherRights = .review ∧
    whole c (.deadlock (some true)) .otherRights = .noOverride ∧
    whole c (.deadlock (some false)) .otherRights = .cannotBlock := by
  simp [whole, h, excluded]

/-- 仅检查“不得阻止”路径下已有所得应合理分配给全体合作作者的义务。 -/
def shareProceeds (c : Creator) (t : Talks) (a : Act) (fen : Nat) : Bool :=
  decide (whole c t a = .cannotBlock) && decide (0 < fen)

theorem share_iff (c : Creator) (t : Talks) (a : Act) (fen : Nat) :
    shareProceeds c t a fen = true ↔
      (coauthor c = true ∧ t = .deadlock (some false) ∧ a = .otherRights) ∧ 0 < fen := by
  simp only [shareProceeds, Bool.and_eq_true, decide_eq_true_eq, cannot_block_iff]

/-- 条例第9条原文对行权种类的限制，仅在不可分割、协商不成且无正当理由时对读。
    该对照函数不参与 whole 的裁判分支。 -/
def regulationText (divisible : Bool) (a : Act) : Bool :=
  !divisible && decide (a ≠ .transfer)

theorem text_difference (divisible : Bool) (a : Act) :
    (regulationText divisible a = true ∧ excluded a = true) ↔
      divisible = false ∧ (a = .exclusiveLicence ∨ a = .pledge) := by
  cases divisible <;> cases a <;> simp [regulationText, excluded]

inductive PartResult where
  | outside
  | review
  | infringesWhole
  | permitted
  deriving DecidableEq, Repr

/-- 第14条第3款。只审查本人所创作部分的单独行权，不从整体行权僵局推导。 -/
def separate (c : Creator) (divisible ownPart : Bool) (infringement : Option Bool) : PartResult :=
  if coauthor c && divisible && ownPart then
    match infringement with
    | none => .review
    | some true => .infringesWhole
    | some false => .permitted
  else .outside

theorem separate_iff (c : Creator) (d own : Bool) (i : Option Bool) :
    separate c d own i = .permitted ↔
      ((coauthor c = true ∧ d = true) ∧ own = true) ∧ i = some false := by
  cases i with
  | none => simp [separate, and_assoc] <;> split <;> simp
  | some b => cases b <;> simp [separate, and_assoc] <;> split <;> simp

theorem whole_protected (c : Creator) (h : coauthor c = true) :
    separate c true true none = .review ∧
    separate c true true (some true) = .infringesWhole ∧
    separate c true false (some false) = .outside := by
  simp [separate, h]

theorem participation_boundary (n : Nat) :
    coauthor ⟨false, n⟩ = false ∧ coauthor ⟨true, 0⟩ = false ∧
    coauthor ⟨true, 1⟩ = true := ⟨rfl, rfl, rfl⟩

theorem licensing_example :
    let c := Creator.mk true 1
    let t := Talks.deadlock (some false)
    shareProceeds c t .otherRights 0 = false ∧
    shareProceeds c t .otherRights 1 = true ∧
    whole c t .exclusiveLicence = .noOverride ∧
    whole c t .pledge = .noOverride ∧
    whole c t .transfer = .noOverride := by decide

def demoOutput : IO Unit := do
  let c := Creator.mk true 1
  let t := Talks.deadlock (some false)
  IO.println s!"合作作品（著作权法第14条）普通许可 {repr (whole c t .otherRights)}，1 分所得应合理分配 {shareProceeds c t .otherRights 1}，专有许可 {repr (whole c t .exclusiveLicence)}"

end CnLaw.Semantics.JointWork
