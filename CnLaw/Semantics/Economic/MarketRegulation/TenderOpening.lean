import Init

/-! Arts. 19, 36 and 44(2) of the Regulation on the Implementation of the
Tendering and Bidding Law, 2019 revision. First tender, complete records for a single independently
assessed opening unit. Do not pool separately opened lots. No special procedure. IDs name applicants or bidders, so a consortium
has one ID. These checks precede evaluation. -/

namespace CnLaw.Semantics.TenderOpening

private def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

private theorem mem_distinct (x : Nat) (xs : List Nat) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    simp only [distinct, List.mem_cons]
    split <;> simp only [List.mem_cons, ih] <;> grind

private theorem nodup_distinct (xs : List Nat) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    simp only [distinct]
    split <;> simp_all [List.nodup_cons, mem_distinct]

def headcount (ids : List Nat) : Nat := (distinct ids).length

theorem same_people_same_count {xs ys : List Nat} (same : ∀ id, id ∈ xs ↔ id ∈ ys) :
    headcount xs = headcount ys := by
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup (nodup_distinct xs) (nodup_distinct ys)]
  simpa only [mem_distinct] using same

theorem repeat_not_counted (id : Nat) (ids : List Nat) (known : id ∈ ids) :
    headcount (id :: ids) = headcount ids := by simp [headcount, distinct, known]

inductive Prequalification where
  | notUsed
  | pending
  | completed (passed : List Nat)
  deriving Repr, DecidableEq

inductive Precheck where
  | notApplicable | pending | retender | thresholdMet
  deriving Repr, DecidableEq

def precheck : Prequalification → Precheck
  | .notUsed => .notApplicable
  | .pending => .pending
  | .completed ids => if headcount ids < 3 then .retender else .thresholdMet

theorem precheck_threshold (ids : List Nat) :
    (precheck (.completed ids) = .retender ↔ headcount ids < 3) ∧
    (precheck (.completed ids) = .thresholdMet ↔ 3 ≤ headcount ids) := by
  simp [precheck]

structure Submission where
  bidder : Option Nat
  onTime : Option Bool
  sealedAsRequired : Option Bool
  /-- Actual receipt otherwise verified by the caller. A record of physical
  delivery cannot override an Art. 36 ground for mandatory refusal. -/
  received : Option Bool
  /-- Confirmed status at cutoff, including any effective prior withdrawal. -/
  stillBidding : Option Bool
  deriving Repr, DecidableEq

def qualified : Prequalification → Option Nat → Option Bool
  | .notUsed, _ => some true
  | .completed ids, some id => some (decide (id ∈ ids))
  | _, _ => none

theorem prequalification_evidence (ids : List Nat) (id : Nat) (bidder : Option Nat) :
    qualified .notUsed bidder = some true ∧ qualified .pending bidder = none ∧
    qualified (.completed ids) none = none ∧
    (qualified (.completed ids) (some id) = some false ↔ id ∉ ids) := by
  simp [qualified]

inductive Receipt where
  | mustRefuse | notReceived | withdrawn | pending | count (bidder : Nat)
  deriving Repr, DecidableEq

def receipt (pre : Prequalification) (s : Submission) : Receipt :=
  let tests := [qualified pre s.bidder, s.onTime, s.sealedAsRequired]
  if some false ∈ tests then .mustRefuse
  else if none ∈ tests then .pending
  else match s.received, s.stillBidding, s.bidder with
    | some false, _, _ => .notReceived
    | some true, some false, _ => .withdrawn
    | some true, some true, some id => .count id
    | _, _, _ => .pending

theorem refusal_iff (pre : Prequalification) (s : Submission) :
    receipt pre s = .mustRefuse ↔
      qualified pre s.bidder = some false ∨ s.onTime = some false ∨
      s.sealedAsRequired = some false := by
  simp [receipt]
  split <;> grind

theorem counted_iff (pre : Prequalification) (s : Submission) (id : Nat) :
    receipt pre s = .count id ↔ s.bidder = some id ∧ qualified pre s.bidder = some true ∧
      s.onTime = some true ∧ s.sealedAsRequired = some true ∧ s.received = some true ∧
      s.stillBidding = some true := by
  have status (x : Option Bool) : x = some true ∨ x = some false ∨ x = none := by
    cases x with
    | none => simp
    | some b => cases b <;> simp
  simp [receipt]
  have hq := status (qualified pre s.bidder)
  have ht := status s.onTime
  have hs := status s.sealedAsRequired
  have hb := status s.stillBidding
  grind

theorem receipt_pending (pre : Prequalification) (s : Submission)
    (noRefusal : receipt pre s ≠ .mustRefuse) :
    receipt pre s = .pending ↔
      qualified pre s.bidder = none ∨ s.onTime = none ∨ s.sealedAsRequired = none ∨
      s.received = none ∨ (s.received = some true ∧
        (s.stillBidding = none ∨ (s.stillBidding = some true ∧ s.bidder = none))) := by
  simp [receipt] at *
  cases h : s.received with
  | none => grind
  | some b => cases b <;> rcases hb : s.stillBidding with _ | (_ | _) <;> cases hi : s.bidder <;> grind

theorem unreceived (pre : Prequalification) (s : Submission)
    (pass : qualified pre s.bidder = some true) (timely : s.onTime = some true)
    (sealed : s.sealedAsRequired = some true) (missing : s.received = some false) :
    receipt pre s = .notReceived := by
  simp [receipt, pass, timely, sealed, missing]

theorem withdrawn_not_counted (pre : Prequalification) (s : Submission)
    (withdrawn : s.stillBidding = some false) (id : Nat) :
    receipt pre s ≠ .count id := by
  simp [counted_iff, withdrawn]

/-- Provisional list of positively verified receipts. Unresolved records
are checked separately before using this list to decide the threshold. -/
def receivedIds (pre : Prequalification) (records : List Submission) : List Nat :=
  records.filterMap fun s => match receipt pre s with
    | .count id => some id
    | _ => none

theorem received_iff (pre : Prequalification) (records : List Submission) (id : Nat) :
    id ∈ receivedIds pre records ↔ ∃ s ∈ records, receipt pre s = .count id := by
  simp only [receivedIds, List.mem_filterMap]
  apply exists_congr
  intro s
  cases receipt pre s <;> simp

inductive Opening where
  | stoppedAtPrequalification | pending | noOpeningAndRetender | thresholdMet
  deriving Repr, DecidableEq

def opening (pre : Prequalification) (records : List Submission) : Opening :=
  if precheck pre = .retender then .stoppedAtPrequalification
  else if precheck pre = .pending ∨ records.any (fun s => decide (receipt pre s = .pending)) then
    .pending
  else if headcount (receivedIds pre records) < 3 then .noOpeningAndRetender
  else .thresholdMet

theorem stop_at_prequalification (ids : List Nat) (records : List Submission)
    (few : headcount ids < 3) :
    opening (.completed ids) records = .stoppedAtPrequalification := by
  simp [opening, precheck, few]

theorem opening_pending_iff (pre : Prequalification) (records : List Submission) :
    opening pre records = .pending ↔ precheck pre ≠ .retender ∧
      (precheck pre = .pending ∨ ∃ s ∈ records, receipt pre s = .pending) := by
  simp [opening, List.any_eq_true]
  grind

theorem opening_threshold (pre : Prequalification) (records : List Submission)
    (reached : precheck pre = .notApplicable ∨ precheck pre = .thresholdMet)
    (verified : ∀ s ∈ records, receipt pre s ≠ .pending) :
    (opening pre records = .noOpeningAndRetender ↔ headcount (receivedIds pre records) < 3) ∧
    (opening pre records = .thresholdMet ↔ 3 ≤ headcount (receivedIds pre records)) := by
  rcases reached with h | h <;> simp [opening, h, List.any_eq_true] <;> grind

theorem duplicate_record (pre : Prequalification) (records : List Submission)
    (s : Submission) (known : s ∈ records) :
    opening pre (s :: records) = opening pre records := by
  have count : headcount (receivedIds pre (s :: records)) = headcount (receivedIds pre records) := by
    apply same_people_same_count
    intro id
    simp only [received_iff, List.mem_cons]
    grind
  simp only [opening, count, List.any_eq_true, List.mem_cons, decide_eq_true_eq]
  grind

private def filed (id : Nat) : Submission := ⟨some id, some true, some true, some true, some true⟩
private def four : Prequalification := .completed [1, 2, 3, 4]

theorem opening_examples :
    precheck (.completed [1, 2]) = .retender ∧
    precheck (.completed [1, 2, 2]) = .retender ∧
    precheck (.completed [1, 2, 3]) = .thresholdMet ∧
    opening four [filed 1, filed 2] = .noOpeningAndRetender ∧
    opening four [filed 1, filed 2, filed 3] = .thresholdMet ∧
    opening four [filed 1, filed 2, filed 1, filed 5, {filed 3 with onTime := some false},
      {filed 4 with sealedAsRequired := some false}] = .noOpeningAndRetender ∧
    opening four [filed 1, filed 2, {filed 3 with bidder := none}] = .pending ∧
    opening four [filed 1, filed 2, {filed 3 with stillBidding := some false}] =
      .noOpeningAndRetender ∧
    opening four [filed 1, filed 2, {filed 3 with stillBidding := none}] = .pending ∧
    opening .notUsed [] = .noOpeningAndRetender ∧
    opening .pending [] = .pending := by decide

def demoOutput : IO Unit := do
  let two := opening four [filed 1, filed 2, filed 1]
  let three := opening four [filed 1, filed 2, filed 3]
  IO.println s!"实施条例第44条 四人通过预审，两人投标且有重复记录：{repr two}，三人投标：{repr three}"

end CnLaw.Semantics.TenderOpening
