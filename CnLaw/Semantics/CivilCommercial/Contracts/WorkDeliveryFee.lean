import Init

/-!
《民法典》第 782、510 条。以同一承揽合同的完整批次台账为输入，
每批对应的报酬和交付事实须核实。金额均为分。约定或补充确定的
截至核算日累计应付额由外部核定，不推算留置权或预付款返还。
-/
namespace CnLaw.Semantics.WorkDeliveryFee

structure Batch where
  id : Nat
  fee : Nat
  delivered : Bool

inductive Schedule where
  | agreed (due : Nat)
  | resolved510 (due : Nat)
  | unresolved510
  | unknown

structure Account where
  due : Nat
  outstanding : Nat
  unapplied : Nat
  deriving Repr, DecidableEq

def settle (due paid : Nat) : Account :=
  ⟨due, due - paid, paid - due⟩

def deliveredFee : List Batch → Nat
  | [] => 0
  | b :: rest => (if b.delivered then b.fee else 0) + deliveredFee rest

/-- `paid` is the verified payment pool available against remuneration due as of
the assessment date. Exclude amounts reserved for future batches. Use `none`
if allocation is unresolved. Missing or duplicate rows preclude ledger-based assessment. -/
def assess (s : Schedule) (ledger : Option (List Batch)) (paid : Option Nat) :
    Option Account := do
  let amount ← paid
  match s with
  | .agreed due | .resolved510 due => some (settle due amount)
  | .unknown => none
  | .unresolved510 =>
    let rows ← ledger
    if (rows.map Batch.id).Nodup then some (settle (deliveredFee rows) amount)
    else none

theorem agreed_priority (d rows p) :
    assess (.agreed d) rows (some p) = some (settle d p) := rfl

theorem resolved_priority (d rows p) :
    assess (.resolved510 d) rows (some p) = some (settle d p) := rfl

theorem unknown_schedule (rows paid) : assess .unknown rows paid = none := by
  cases paid <;> rfl

theorem missing_paid (s rows) : assess s rows none = none := rfl

theorem missing_ledger (p) : assess .unresolved510 none (some p) = none := rfl

theorem repeated_id (rows : List Batch) (p)
    (h : ¬ (rows.map Batch.id).Nodup) :
    assess .unresolved510 (some rows) (some p) = none := by
  simp [assess, h]

theorem fallback_due (rows : List Batch) (p)
    (h : (rows.map Batch.id).Nodup) :
    assess .unresolved510 (some rows) (some p) =
      some (settle (deliveredFee rows) p) := by
  simp [assess, h]

theorem add_delivered (i v rows) :
    deliveredFee (⟨i,v,true⟩ :: rows) = v + deliveredFee rows := rfl

theorem skip_undelivered (i v rows) :
    deliveredFee (⟨i,v,false⟩ :: rows) = deliveredFee rows := by
  simp [deliveredFee]

theorem delivered_append (xs ys : List Batch) :
    deliveredFee (xs ++ ys) = deliveredFee xs + deliveredFee ys := by
  induction xs with
  | nil => simp [deliveredFee]
  | cons b xs ih => simp [deliveredFee, ih, Nat.add_assoc]

theorem settlement_conservation (d p) :
    (settle d p).outstanding + p = d + (settle d p).unapplied := by
  simp [settle]
  omega

theorem positive_balance_iff (d p) :
    0 < (settle d p).outstanding ↔ p < d := by
  simp [settle]
  omega

theorem exact_payment (d) : settle d d = ⟨d, 0, 0⟩ := by
  simp [settle]

def sample : List Batch :=
  [⟨1,200000,true⟩, ⟨2,300000,true⟩, ⟨3,500000,false⟩]

-- Of CNY 1,500 paid, all is reserved for batch 3. No payment applies to batches 1–2.
theorem partial_example :
    assess .unresolved510 (some sample) (some (150000 - 150000)) = some ⟨500000,500000,0⟩ ∧
    assess (.agreed 500000) (some sample) (some 0) = some ⟨500000,500000,0⟩ ∧
    assess .unresolved510 (some sample) none = none ∧
    -- If the full payment is available, the balance falls to CNY 3,500.
    assess .unresolved510 (some sample) (some 150000) = some ⟨500000,350000,0⟩ ∧
    assess (.agreed 100000) (some sample) (some 150000) = some ⟨100000,0,50000⟩ ∧
    assess .unresolved510 (some (sample ++ sample)) (some 150000) = none := by
  decide

def demoOutput : IO Unit := do
  IO.println s!"第782条 承揽分批交付（分）：{repr (assess .unresolved510 (some sample) (some 150000))}"

end CnLaw.Semantics.WorkDeliveryFee
