import CnLaw.Generated.CivilCommercial.CivilCodeProperty

/-!
民法典第374、380至383、385条（2021年1月1日起施行）。
限合同设立的地役权，设立后至所审查的变动前持续有效。
合同效力、基础权利处分及抵押权实现、涉及范围与善意均取外部认定。
-/

namespace CnLaw.Semantics.EasementTransfer

theorem source_paragraphs_live :
    Generated.CivilCodeProperty.sec_374.live "1" = true ∧
    Generated.CivilCodeProperty.sec_380.live "1" = true ∧
    Generated.CivilCodeProperty.sec_381.live "1" = true ∧
    Generated.CivilCodeProperty.sec_382.live "1" = true ∧
    Generated.CivilCodeProperty.sec_383.live "1" = true ∧
    Generated.CivilCodeProperty.sec_385.live "1" = true := by decide

inductive State where
  | absent
  | checkRecord
  | existing (registered : Bool)
  deriving DecidableEq, Repr

/-- 第374条。仅凭登记记录不能替代合同生效事实。 -/
def establish (effective registered : Bool) : State :=
  if effective then .existing registered
  else if registered then .checkRecord else .absent

theorem established_iff (effective registered r : Bool) :
    establish effective registered = .existing r ↔ effective = true ∧ registered = r := by
  cases effective <;> cases registered <;> simp [establish]

theorem record_conflict :
    establish false true = .checkRecord ∧ establish true false = .existing false := by decide

inductive Finding where
  | yes
  | no
  | pending
  deriving DecidableEq, Repr

inductive Disposition where
  | separateTransfer
  | separateMortgage
  /-- 第380条所列土地承包经营权、建设用地使用权等转让，有无另约。 -/
  | underlyingTransfer (differentTerms : Finding)
  /-- 第381条所列土地经营权、建设用地使用权等已抵押，是否已实现抵押权。 -/
  | underlyingMortgage (realized : Bool)
  deriving DecidableEq, Repr

inductive Effect where
  | forbidden
  | follows
  | checkTerms
  | notRealized
  deriving DecidableEq, Repr

/-- 只对已经设立的地役权审查单独处分与随同转让。 -/
def attachment : Disposition → Effect
  | .separateTransfer | .separateMortgage => .forbidden
  | .underlyingTransfer .no | .underlyingMortgage true => .follows
  | .underlyingTransfer _ => .checkTerms
  | .underlyingMortgage false => .notRealized

theorem forbidden_iff (d : Disposition) :
    attachment d = .forbidden ↔ d = .separateTransfer ∨ d = .separateMortgage := by
  cases d with
  | underlyingTransfer f => cases f <;> simp [attachment]
  | underlyingMortgage b => cases b <;> simp [attachment]
  | _ => simp [attachment]

theorem follows_iff (d : Disposition) :
    attachment d = .follows ↔
      d = .underlyingTransfer .no ∨ d = .underlyingMortgage true := by
  cases d with
  | underlyingTransfer f => cases f <;> simp [attachment]
  | underlyingMortgage b => cases b <;> simp [attachment]
  | _ => simp [attachment]

theorem check_terms_iff (f : Finding) :
    attachment (.underlyingTransfer f) = .checkTerms ↔ f ≠ .no := by
  cases f <;> simp [attachment]

inductive Side where
  | dominant
  | servient
  deriving DecidableEq, Repr

inductive PartialEffect where
  | enjoys
  | bound
  | cannotOppose
  | noGroundHere
  | review
  deriving DecidableEq, Repr

/-- 第382、383条的部分转让，限无相反约定。供役地一侧再核第374条的善意保护。
    involved 表示转让部分涉及地役权，goodFaith 指第三人受让时的善意。 -/
def partialTransfer : State → Side → Finding → Finding → PartialEffect
  | .absent, _, _, _ => .noGroundHere
  | .checkRecord, _, _, _ => .review
  | .existing _, _, .pending, _ => .review
  | .existing _, _, .no, _ => .noGroundHere
  | .existing _, .dominant, .yes, _ => .enjoys
  | .existing true, .servient, .yes, _ => .bound
  | .existing false, .servient, .yes, .no => .bound
  | .existing false, .servient, .yes, .yes => .cannotOppose
  | .existing false, .servient, .yes, .pending => .review

theorem enjoys_iff (r : Bool) (involved goodFaith : Finding) :
    partialTransfer (.existing r) .dominant involved goodFaith = .enjoys ↔
      involved = .yes := by
  cases involved <;> simp [partialTransfer]

theorem bound_iff (r : Bool) (involved goodFaith : Finding) :
    partialTransfer (.existing r) .servient involved goodFaith = .bound ↔
      involved = .yes ∧ (r = true ∨ goodFaith = .no) := by
  cases r <;> cases involved <;> cases goodFaith <;> simp [partialTransfer]

theorem cannot_oppose_iff (r : Bool) (involved goodFaith : Finding) :
    partialTransfer (.existing r) .servient involved goodFaith = .cannotOppose ↔
      involved = .yes ∧ r = false ∧ goodFaith = .yes := by
  cases r <;> cases involved <;> cases goodFaith <;> simp [partialTransfer]

theorem review_iff (r : Bool) (involved goodFaith : Finding) :
    partialTransfer (.existing r) .servient involved goodFaith = .review ↔
      involved = .pending ∨ (involved = .yes ∧ r = false ∧ goodFaith = .pending) := by
  cases r <;> cases involved <;> cases goodFaith <;> simp [partialTransfer]

theorem no_link (r : Bool) (side : Side) (g : Finding) :
    partialTransfer (.existing r) side .no g = .noGroundHere := by
  cases side <;> rfl

theorem no_basis (side : Side) (i g : Finding) :
    partialTransfer (establish false false) side i g = .noGroundHere ∧
    partialTransfer (establish false true) side i g = .review := ⟨rfl, rfl⟩

inductive Event where
  | unchanged
  | changed
  | transferred
  | extinguished
  deriving DecidableEq, Repr

inductive Filing where
  | noneHere
  | amend
  | cancel
  deriving DecidableEq, Repr

/-- 第385条审查变动前是否已登记及实际发生的事件。办理期限为及时，未设固定天数。 -/
def filing : Bool → Event → Filing
  | true, .changed | true, .transferred => .amend
  | true, .extinguished => .cancel
  | _, _ => .noneHere

theorem amend_iff (registered : Bool) (event : Event) :
    filing registered event = .amend ↔
      registered = true ∧ (event = .changed ∨ event = .transferred) := by
  cases registered <;> cases event <;> simp [filing]

theorem cancel_iff (registered : Bool) (event : Event) :
    filing registered event = .cancel ↔ registered = true ∧ event = .extinguished := by
  cases registered <;> cases event <;> simp [filing]

/-- 限抵押及其实现这一事件，无其他变更。 -/
theorem mortgage_filing (registered realized : Bool) :
    let effect := attachment (.underlyingMortgage realized)
    filing registered (if effect = .follows then .transferred else .unchanged) = .amend ↔
      registered = true ∧ realized = true := by
  cases registered <;> cases realized <;> decide

theorem split_parcel :
    let u := establish true false
    let r := establish true true
    partialTransfer u .servient .yes .yes = .cannotOppose ∧
    partialTransfer r .servient .yes .yes = .bound ∧
    partialTransfer u .dominant .yes .yes = .enjoys ∧
    partialTransfer r .dominant .no .yes = .noGroundHere := by decide

def demoOutput : IO Unit := do
  let u := establish true false
  let r := establish true true
  IO.println s!"地役权（第374、382、383条）供役地部分转让涉及地役权，受让人善意，未登记 {repr (partialTransfer u .servient .yes .yes)}，已登记 {repr (partialTransfer r .servient .yes .yes)}，需役地相应部分 {repr (partialTransfer u .dominant .yes .yes)}"

end CnLaw.Semantics.EasementTransfer
