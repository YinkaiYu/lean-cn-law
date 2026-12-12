import CnLaw.Generated.CivilCommercial.CivilCodeContracts.Part004

/-! 《民法典》第838—842条：多式联运合同。
合同性质、运输方式及各项事实由外部核定。
仅判断全程权利义务、单据、托运人赔偿责任及货损法律适用路径。
不计算具体赔偿额或责任限额，不适用同方式联运规则。 -/

namespace CnLaw.Semantics.MultimodalFreight

open CnLaw.Generated.CivilCodeContracts in
theorem articles_live :
    sec_838.live "" = true ∧
    sec_839.live "" = true ∧
    sec_840.live "" = true ∧
    sec_841.live "" = true ∧
    sec_842.live "" = true := by
  decide

/-- 合同性质由外部核定，不以承运人数量代替运输方式判断。 -/
inductive Scope where
  | multimodal
  | sameMode
  | other
  | pending
  deriving DecidableEq, Repr

/-- 已确认、已否定、尚待核实。 -/
inductive Fact where
  | yes
  | no
  | pending
  deriving DecidableEq, Repr

/-! 第838、839条：全程权利义务与内部责任约定。 -/

inductive Performance where
  | perform
  | organize
  deriving DecidableEq, Repr

structure WholeJourney where
  method : Performance
  carrierRights : Bool
  carrierObligations : Bool
  deriving DecidableEq, Repr

structure JourneyAssessment where
  whole : WholeJourney
  internalAllocationPermitted : Bool
  hasInternalAgreement : Bool
  deriving DecidableEq, Repr

/-- 履行方式不表示已经完成履行。
内部约定的存在不表示约定当然有效。 -/
-- 多式联运经营人可以与参加多式联运的各区段承运人就各区段运输约定相互之间的责任。
def journey (method : Performance)
    (agreement : Bool) : JourneyAssessment :=
  {
    whole := ⟨method, true, true⟩
    internalAllocationPermitted := true
    hasInternalAgreement := agreement
  }

theorem journey_whole
    (method : Performance) (agreement : Bool) :
    (journey method agreement).whole.carrierRights = true ∧
    (journey method agreement).whole.carrierObligations = true := by
  constructor <;> rfl

theorem journey_method
    (method : Performance) (agreement : Bool) :
    (journey method agreement).whole.method = method := rfl

theorem journey_internal_independent
    (method : Performance) (a b : Bool) :
    (journey method a).whole =
      (journey method b).whole := rfl

theorem journey_agreement
    (method : Performance) (agreement : Bool) :
    (journey method agreement).internalAllocationPermitted = true ∧
    (journey method agreement).hasInternalAgreement = agreement := by
  constructor <;> rfl

/-! 第840条：收货签发单据及单据类型。 -/

inductive DocumentKind where
  | negotiable
  | nonNegotiable
  deriving DecidableEq, Repr

inductive IssueState where
  | notIssued
  | issued (kind : DocumentKind)
  | pending
  deriving DecidableEq, Repr

inductive DocumentAssessment where
  | notTriggered
  | receiptPending
  | dueUnissued (requested : Option DocumentKind)
  | issuancePending (requested : Option DocumentKind)
  | issuedUnspecified (actual : DocumentKind)
  | issuedMatches (actual : DocumentKind)
  | issuedMismatch (requested actual : DocumentKind)
  deriving DecidableEq, Repr

/-- receipt 指经营人收到托运人交付的货物。
none 表示尚无已核定的单据类型要求，不推定默认类型。
在收货时或之后核对签发状态。 -/
def document (receipt : Fact)
    (requested : Option DocumentKind)
    (issued : IssueState) : DocumentAssessment :=
  match receipt with
  | .no => .notTriggered
  | .pending => .receiptPending
  | .yes =>
    match issued with
    | .notIssued => .dueUnissued requested
    | .pending => .issuancePending requested
    | .issued actual =>
      match requested with
      | none => .issuedUnspecified actual
      | some required =>
        if actual = required then .issuedMatches actual
        else .issuedMismatch required actual

theorem document_receipt_trigger
    (requested : Option DocumentKind) (issued : IssueState) :
    document .no requested issued = .notTriggered ∧
    document .pending requested issued = .receiptPending := by
  constructor <;> rfl

theorem document_due (requested : Option DocumentKind) :
    document .yes requested .notIssued =
      .dueUnissued requested ∧
    document .yes requested .pending =
      .issuancePending requested := by
  constructor <;> rfl

theorem document_matches (kind : DocumentKind) :
    document .yes (some kind) (.issued kind) =
      .issuedMatches kind := by
  simp [document]

theorem document_mismatch
    (requested actual : DocumentKind)
    (h : actual ≠ requested) :
    document .yes (some requested) (.issued actual) =
      .issuedMismatch requested actual := by
  simp [document, h]

theorem document_no_request (actual : DocumentKind) :
    document .yes none (.issued actual) =
      .issuedUnspecified actual := rfl

/-! 第841条：托运人过错致经营人损失。 -/

inductive ConsignorAssessment where
  | owesCompensation
  | notEstablished
  | pending
  deriving DecidableEq, Repr

/-- fault：托运货物时存在托运人过错。
causal：该过错与经营人损失存在因果关系。
loss：经营人存在实际损失。
转让单据不影响本条责任成立条件。
notEstablished 仅表示本条责任不成立，不排除其他请求权。 -/
def consignorCompensation
    (fault causal loss : Fact)
    (_transferred : Bool) : ConsignorAssessment :=
  match fault, causal, loss with
  | .no, _, _ => .notEstablished
  | _, .no, _ => .notEstablished
  | _, _, .no => .notEstablished
  | .yes, .yes, .yes => .owesCompensation
  | _, _, _ => .pending

theorem consignor_owed_iff
    (fault causal loss : Fact) (transferred : Bool) :
    consignorCompensation fault causal loss transferred =
      .owesCompensation ↔
      fault = .yes ∧ causal = .yes ∧ loss = .yes := by
  cases fault <;> cases causal <;> cases loss <;>
    simp [consignorCompensation]

theorem consignor_negative_iff
    (fault causal loss : Fact) (transferred : Bool) :
    consignorCompensation fault causal loss transferred =
      .notEstablished ↔
      fault = .no ∨ causal = .no ∨ loss = .no := by
  cases fault <;> cases causal <;> cases loss <;>
    simp [consignorCompensation]

theorem consignor_pending_iff
    (fault causal loss : Fact) (transferred : Bool) :
    consignorCompensation fault causal loss transferred =
      .pending ↔
      (fault ≠ .no ∧ causal ≠ .no ∧ loss ≠ .no) ∧
      (fault = .pending ∨ causal = .pending ∨
        loss = .pending) := by
  cases fault <;> cases causal <;> cases loss <;>
    simp [consignorCompensation]

theorem consignor_transfer_independent
    (fault causal loss : Fact) (a b : Bool) :
    consignorCompensation fault causal loss a =
      consignorCompensation fault causal loss b := rfl

theorem transferred_still_liable :
    consignorCompensation .yes .yes .yes true =
      .owesCompensation := rfl

/-! 第842条：货损区段与法律适用分流。 -/

inductive CargoHarm where
  | damage
  | loss
  | noHarm
  | pending
  deriving DecidableEq, Repr

/-- 已核定的实际运输区段及该区段运输方式。
mode 为外部核定的运输方式标识，不在此解释特别法。 -/
structure Segment where
  number : Nat
  mode : String
  deriving DecidableEq, Repr

inductive Location where
  | located (segment : Segment)
  | undeterminable
  | pending
  deriving DecidableEq, Repr

inductive CargoAssessment where
  | segmentLaw (segment : Segment)
  | chapter19
  | locationPending
  | noCargoHarm
  | harmPending
  deriving DecidableEq, Repr

/-- 仅在货物毁损或灭失已经确认时调用。
segmentLaw 同时指向赔偿责任与责任限额的适用法律。 -/
def routeForHarm (location : Location) : CargoAssessment :=
  match location with
  | .located segment => .segmentLaw segment
  | .undeterminable => .chapter19
  | .pending => .locationPending

def cargoRoute (harm : CargoHarm)
    (location : Location) : CargoAssessment :=
  match harm with
  | .damage => routeForHarm location
  | .loss => routeForHarm location
  | .noHarm => .noCargoHarm
  | .pending => .harmPending

theorem located_damage_loss (segment : Segment) :
    cargoRoute .damage (.located segment) =
      .segmentLaw segment ∧
    cargoRoute .loss (.located segment) =
      .segmentLaw segment := by
  constructor <;> rfl

theorem undeterminable_damage_loss :
    cargoRoute .damage .undeterminable = .chapter19 ∧
    cargoRoute .loss .undeterminable = .chapter19 := by
  constructor <;> rfl

theorem pending_location_damage_loss :
    cargoRoute .damage .pending = .locationPending ∧
    cargoRoute .loss .pending = .locationPending := by
  constructor <;> rfl

theorem chapter19_iff
    (harm : CargoHarm) (location : Location) :
    cargoRoute harm location = .chapter19 ↔
      (harm = .damage ∨ harm = .loss) ∧
      location = .undeterminable := by
  cases harm <;> cases location <;>
    simp [cargoRoute, routeForHarm]

theorem no_harm_or_pending (location : Location) :
    cargoRoute .noHarm location = .noCargoHarm ∧
    cargoRoute .pending location = .harmPending := by
  constructor <;> rfl

/-! 专题统一入口：五条规则分别评价，不互相替代。 -/

structure Facts where
  performance : Performance
  internalAgreement : Bool
  receipt : Fact
  requestedKind : Option DocumentKind
  issuance : IssueState
  consignorFault : Fact
  causalLink : Fact
  operatorLoss : Fact
  transferred : Bool
  cargoHarm : CargoHarm
  location : Location
  deriving DecidableEq, Repr

structure Assessment where
  journey : JourneyAssessment
  document : DocumentAssessment
  consignor : ConsignorAssessment
  cargo : CargoAssessment
  deriving DecidableEq, Repr

inductive ScopeResult where
  | outsideScope
  | scopePending
  | inScope (assessment : Assessment)
  deriving DecidableEq, Repr

/-- 内部评价函数，前提为多式联运性质已确认。 -/
def evaluate (f : Facts) : Assessment :=
  {
    journey := journey f.performance f.internalAgreement
    document := document f.receipt f.requestedKind f.issuance
    consignor := consignorCompensation f.consignorFault
      f.causalLink f.operatorLoss f.transferred
    cargo := cargoRoute f.cargoHarm f.location
  }

def assess (scope : Scope) (f : Facts) : ScopeResult :=
  match scope with
  | .multimodal => .inScope (evaluate f)
  | .sameMode => .outsideScope
  | .other => .outsideScope
  | .pending => .scopePending

theorem assess_in_scope (f : Facts) :
    assess .multimodal f = .inScope (evaluate f) := rfl

theorem assess_outside_iff (scope : Scope) (f : Facts) :
    assess scope f = .outsideScope ↔
      scope = .sameMode ∨ scope = .other := by
  cases scope <;> simp [assess]

theorem assess_scope_pending (f : Facts) :
    assess .pending f = .scopePending := rfl

theorem evaluate_internal_independent (f : Facts) (a b : Bool) :
    (evaluate { f with internalAgreement := a }).journey.whole =
      (evaluate { f with internalAgreement := b }).journey.whole ∧
    (evaluate { f with internalAgreement := a }).cargo =
      (evaluate { f with internalAgreement := b }).cargo := by
  constructor <;> rfl

theorem evaluate_transfer_independent (f : Facts) (a b : Bool) :
    (evaluate { f with transferred := a }).consignor =
      (evaluate { f with transferred := b }).consignor := rfl

theorem evaluate_location_preserves_obligations
    (f : Facts) (a b : Location) :
    (evaluate { f with location := a }).journey.whole =
      (evaluate { f with location := b }).journey.whole := rfl

/-! 正反边界算例。 -/

private def railSegment : Segment := ⟨1, "rail"⟩
private def seaSegment : Segment := ⟨2, "sea"⟩

private def sampleFacts : Facts :=
  {
    performance := .organize
    internalAgreement := true
    receipt := .yes
    requestedKind := some .negotiable
    issuance := .issued .negotiable
    consignorFault := .yes
    causalLink := .yes
    operatorLoss := .yes
    transferred := true
    cargoHarm := .damage
    location := .located seaSegment
  }

-- 已约定内部责任，经营人仍承担全程义务。
example :
    (evaluate sampleFacts).journey.whole =
      ⟨.organize, true, true⟩ := by decide

example :
    (journey .perform false).whole =
      ⟨.perform, true, true⟩ := by decide

-- 未收货、收货缺证、已收货但未签单。
example :
    document .no (some .negotiable) .notIssued =
      .notTriggered := by decide

example :
    document .pending none .notIssued =
      .receiptPending := by decide

example :
    document .yes (some .negotiable) .notIssued =
      .dueUnissued (some .negotiable) := by decide

example :
    document .yes (some .nonNegotiable) .pending =
      .issuancePending (some .nonNegotiable) := by decide

-- 两类单据均可符合要求。
example :
    document .yes (some .negotiable) (.issued .negotiable) =
      .issuedMatches .negotiable := by decide

example :
    document .yes (some .nonNegotiable)
      (.issued .nonNegotiable) =
      .issuedMatches .nonNegotiable := by decide

-- 双向类型不符及无已核定要求。
example :
    document .yes (some .nonNegotiable) (.issued .negotiable) =
      .issuedMismatch .nonNegotiable .negotiable := by decide

example :
    document .yes (some .negotiable) (.issued .nonNegotiable) =
      .issuedMismatch .negotiable .nonNegotiable := by decide

example :
    document .yes none (.issued .negotiable) =
      .issuedUnspecified .negotiable := by decide

-- 转让前后责任不变。
example :
    consignorCompensation .yes .yes .yes false =
      .owesCompensation := by decide

example :
    consignorCompensation .yes .yes .yes true =
      .owesCompensation := by decide

example :
    consignorCompensation .no .yes .yes true =
      .notEstablished := by decide

example :
    consignorCompensation .yes .no .yes true =
      .notEstablished := by decide

example :
    consignorCompensation .yes .yes .no true =
      .notEstablished := by decide

example :
    consignorCompensation .yes .pending .yes true =
      .pending := by decide

example :
    consignorCompensation .pending .yes .no true =
      .notEstablished := by decide

-- 不同区段、毁损和灭失、无法定位及尚待定位。
example :
    cargoRoute .damage (.located seaSegment) =
      .segmentLaw seaSegment := by decide

example :
    cargoRoute .loss (.located railSegment) =
      .segmentLaw railSegment := by decide

example :
    cargoRoute .damage .undeterminable =
      .chapter19 := by decide

example :
    cargoRoute .loss .pending =
      .locationPending := by decide

example :
    cargoRoute .noHarm (.located seaSegment) =
      .noCargoHarm := by decide

example :
    cargoRoute .pending .undeterminable =
      .harmPending := by decide

-- 完整入口：同时保留四项独立评价。
example :
    assess .multimodal sampleFacts =
      .inScope {
        journey := {
          whole := ⟨.organize, true, true⟩
          internalAllocationPermitted := true
          hasInternalAgreement := true
        }
        document := .issuedMatches .negotiable
        consignor := .owesCompensation
        cargo := .segmentLaw seaSegment
      } := by decide

example :
    assess .sameMode sampleFacts = .outsideScope := by decide

example :
    assess .other sampleFacts = .outsideScope := by decide

example :
    assess .pending sampleFacts = .scopePending := by decide

def demoOutput : IO Unit := do
  IO.println s!"多式联运（海运段毁损）：{repr (assess .multimodal sampleFacts)}"
  let unknown := { sampleFacts with location := .undeterminable }
  IO.println s!"区段不能确定：{repr (assess .multimodal unknown)}"
  let pending := { sampleFacts with location := .pending }
  IO.println s!"区段尚待核实：{repr (assess .multimodal pending)}"
  IO.println s!"同方式联运：{repr (assess .sameMode sampleFacts)}"

end CnLaw.Semantics.MultimodalFreight
