import Init

/-!
《民法典》第 820、821 条。适用于持有效客票旅客；迟延等不能正常运输
与服务等级变动分别判断，不累计两次退票。伤亡、行李损害不在本模型内。
-/
namespace CnLaw.Semantics.PassengerDisruption

inductive Request where
  | noneMade | rebook | refund | unknown
  deriving Repr, DecidableEq

inductive Duty where
  | noTrigger | required | review
  deriving Repr, DecidableEq

structure Service where
  informAndRemind : Duty
  necessaryArrangements : Duty
  requestedAction : Request
  deriving Repr, DecidableEq

/-- None denotes unknown disruption. Necessary measures depend on circumstances. -/
def service (disrupted : Option Bool) (request : Request) : Service :=
  match disrupted with
  | some true => ⟨.required,.required,request⟩
  | some false => ⟨.noTrigger,.noTrigger,.noneMade⟩
  | none => ⟨.review,.review,.unknown⟩

/-- Loss includes the causal link to the disruption. -/
def damages (disrupted causalLoss attributable : Option Bool) : Duty :=
  if disrupted = some false ∨ causalLoss = some false ∨ attributable = some false then
    .noTrigger
  else if disrupted = some true ∧ causalLoss = some true ∧ attributable = some true then
    .required
  else .review

structure DelayResult where
  assistance : Service
  liability : Duty
  deriving Repr, DecidableEq

def delay (d : Option Bool) (r : Request) (loss attr : Option Bool) : DelayResult :=
  ⟨service d r, damages d loss attr⟩

theorem service_independent (d r l a l' a') :
    (delay d r l a).assistance = (delay d r l' a').assistance := rfl

theorem nonattributable_still_assist (r l) :
    delay (some true) r l (some false) = ⟨⟨.required,.required,r⟩,.noTrigger⟩ := by
  simp [delay, service, damages]

theorem damages_iff (d r l a) :
    (delay d r l a).liability = .required ↔
      d = some true ∧ l = some true ∧ a = some true := by
  simp only [delay, damages]
  split <;> simp_all <;> grind

theorem uncertain_causation (r) :
    (delay (some true) r none (some true)).liability = .review := rfl

theorem unknown_event (r) : service none r = ⟨.review,.review,.unknown⟩ := rfl

inductive Change where
  | unauthorizedDowngrade | upgrade | other | unknown

inductive FareRequest where
  | refund | reduce | noneMade | unknown

inductive FareResult where
  | refund
  | reduceBy (fen : Nat)
  | reductionDueAmountPending
  | surchargeForbidden
  | noTrigger
  | review
  deriving Repr, DecidableEq

/-- A reduction requires an externally established amount within the paid fare.
Unknown or inconsistent amounts do not erase a valid request. -/
def fare (change : Change) (request : FareRequest)
    (paid reduction : Option Nat) : FareResult :=
  match change with
  | .unknown => .review
  | .other => .noTrigger
  | .upgrade => .surchargeForbidden
  | .unauthorizedDowngrade =>
    match request with
    | .refund => .refund
    | .noneMade => .noTrigger
    | .unknown => .review
    | .reduce =>
      match paid, reduction with
      | some p, some r =>
        if 0 < r ∧ r ≤ p then .reduceBy r else .reductionDueAmountPending
      | _, _ => .reductionDueAmountPending

theorem upgrade_no_surcharge (r p n) :
    fare .upgrade r p n = .surchargeForbidden := rfl

theorem downgrade_refund (p n) :
    fare .unauthorizedDowngrade .refund p n = .refund := rfl

theorem missing_reduction (p) :
    fare .unauthorizedDowngrade .reduce p none = .reductionDueAmountPending := by
  cases p <;> rfl

theorem reduction_iff (p n) :
    fare .unauthorizedDowngrade .reduce (some p) (some n) = .reduceBy n ↔
      0 < n ∧ n ≤ p := by
  simp [fare]

theorem delayed_example :
    delay (some true) .rebook (some true) (some false) =
      ⟨⟨.required,.required,.rebook⟩,.noTrigger⟩ ∧
    delay (some true) .refund (some true) (some true) =
      ⟨⟨.required,.required,.refund⟩,.required⟩ ∧
    delay (some false) .refund (some true) (some true) =
      ⟨⟨.noTrigger,.noTrigger,.noneMade⟩,.noTrigger⟩ := by
  decide

theorem fare_example :
    fare .unauthorizedDowngrade .reduce (some 10000) (some 2000) = .reduceBy 2000 ∧
    fare .unauthorizedDowngrade .reduce (some 10000) (some 10001) =
      .reductionDueAmountPending ∧
    fare .upgrade .noneMade (some 10000) none = .surchargeForbidden := by
  decide

def demoOutput : IO Unit := do
  IO.println s!"第820条 不可归责迟延改乘：{repr (delay (some true) .rebook (some true) (some false))}"
  IO.println s!"第821条 擅自降级减收（分）：{repr (fare .unauthorizedDowngrade .reduce (some 10000) (some 2000))}"

end CnLaw.Semantics.PassengerDisruption
