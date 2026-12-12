import Init

/-!
《民法典》第 914–916 条（2021-01-01 起），corpus/civil_code_contracts.md。
仓储合同。期限、请求人资格、凭证效力、必要准备时间、合理期限及加收费额均须外部核实。
不处理一般保管或推断提存已经成立。
-/
namespace CnLaw.Semantics.WarehousePickup

inductive Party where
  | depositor | receiptHolder | keeper
  deriving Repr, DecidableEq

inductive Timing where
  | openTerm | early | atExpiry | late
  deriving Repr, DecidableEq

inductive Voucher where
  | warehouseReceipt | entrySlip | otherValid | invalid
  deriving Repr, DecidableEq

inductive Access where
  | collectAnytime | requestWithTime | allowPreparation | voucherAccepted
  | voucherInsufficient | outsideScreen | review
  deriving Repr, DecidableEq

/-- An open term is confirmed absent or unclear. Missing records give none.
A missing voucher field means that validity is unresolved. -/
def access (t : Option Timing) (party : Party) (prepared : Option Bool)
    (voucher : Option Voucher) : Access :=
  match t, party with
  | none, _ => .review
  | some .openTerm, .keeper =>
    match prepared with
    | some true => .requestWithTime
    | some false => .allowPreparation
    | none => .review
  | some .openTerm, _ => .collectAnytime
  | some .early, _ | _, .keeper => .outsideScreen
  | _, _ =>
    match voucher with
    | none => .review
    | some .invalid => .voucherInsufficient
    | _ => .voucherAccepted

inductive Fee where
  | unchanged (base : Nat)
  | increased (total : Nat)
  | increaseDueAmountPending
  | noFixedTermRule | review
  deriving Repr, DecidableEq

/-- Fee consequences only after actual pickup. Money is in fen. -/
def fee (t : Option Timing) (base : Nat) (extra : Option Nat) : Fee :=
  match t with
  | none => .review
  | some .openTerm => .noFixedTermRule
  | some .early | some .atExpiry => .unchanged base
  | some .late =>
    match extra with
    | some (n+1) => .increased (base + (n+1))
    | _ => .increaseDueAmountPending

inductive Notice where
  | notSent | timeRunning | timeElapsed
  deriving Repr, DecidableEq

inductive Step where
  | noTrigger | mayDemand | waitForDeadline | mayDeposit | review
  deriving Repr, DecidableEq

/-- Elapsed means a valid demand and expiry of the reasonable period.
No step certifies deposit, discharge or the effect of an actual deposit. -/
def nextStep (expired picked : Option Bool) (notice : Option Notice) : Step :=
  if picked = some true ∨ expired = some false then .noTrigger
  else if expired = some true ∧ picked = some false then
    match notice with
    | some .notSent => .mayDemand
    | some .timeRunning => .waitForDeadline
    | some .timeElapsed => .mayDeposit
    | none => .review
  else .review

/-- A completed pickup settles the fee screen and ends the notice path.
While collection is outstanding, no late pickup fee is computed here. -/
def assess (expired picked : Option Bool) (notice : Option Notice)
    (t : Option Timing) (base : Nat) (extra : Option Nat) : Option Fee × Step :=
  (if picked = some true then some (fee t base extra) else none,
   nextStep expired picked notice)

theorem open_term_parties (v p) :
    access (some .openTerm) .depositor p v = .collectAnytime ∧
    access (some .openTerm) .receiptHolder p v = .collectAnytime ∧
    (access (some .openTerm) .keeper p v = .requestWithTime ↔ p = some true) := by
  cases p with
  | none => simp [access]
  | some b => cases b <;> simp [access]

theorem unknown_timing (p r v b x) :
    access none p r v = .review ∧ fee none b x = .review := by
  cases p <;> exact ⟨rfl,rfl⟩

theorem sufficient_voucher (p : Party) (hp : p ≠ .keeper) (r) (v : Voucher)
    (hv : v ≠ .invalid) :
    access (some .atExpiry) p r (some v) = .voucherAccepted := by
  cases p <;> cases v <;> first | contradiction | rfl

theorem no_early_reduction (b x) : fee (some .early) b x = .unchanged b := rfl

theorem late_unpriced (b) :
    fee (some .late) b none = .increaseDueAmountPending ∧
    fee (some .late) b (some 0) = .increaseDueAmountPending := ⟨rfl,rfl⟩

theorem positive_increment (b n : Nat) :
    fee (some .late) b (some (n+1)) = .increased (b + (n+1)) ∧ b < b + (n+1) :=
  ⟨rfl, by omega⟩

theorem deposit_iff (e p n) :
    nextStep e p n = .mayDeposit ↔
      e = some true ∧ p = some false ∧ n = some .timeElapsed := by
  cases n with
  | none => simp [nextStep]; grind
  | some n => cases n <;> simp [nextStep] <;> grind

theorem picked_ends_notice (e n) : nextStep e (some true) n = .noTrigger := by
  simp [nextStep]

theorem fee_ignores_notice (e p n m t b x) :
    (assess e p n t b x).1 = (assess e p m t b x).1 := rfl

theorem notice_ignores_fees (e p n t b x u c y) :
    (assess e p n t b x).2 = (assess e p n u c y).2 := rfl

theorem collection_examples :
    access (some .atExpiry) .depositor none (some .entrySlip) = .voucherAccepted ∧
    access (some .openTerm) .keeper (some false) none = .allowPreparation ∧
    fee (some .early) 300000 none = .unchanged 300000 ∧
    nextStep (some true) (some false) (some .notSent) = .mayDemand ∧
    nextStep (some true) (some false) (some .timeRunning) = .waitForDeadline ∧
    nextStep (some true) (some false) (some .timeElapsed) = .mayDeposit ∧
    nextStep (some true) (some false) none = .review := by decide

def demoOutput : IO Unit := do
  IO.println s!"第914–916条 提前提取（分）{repr (fee (some .early) 300000 none)}"
  IO.println s!"逾期取、加收额不明 {repr (fee (some .late) 300000 none)}"
  IO.println s!"催告合理期限届满未取 {repr (nextStep (some true) (some false) (some .timeElapsed))}"

end CnLaw.Semantics.WarehousePickup
