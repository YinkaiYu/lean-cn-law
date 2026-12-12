import CnLaw.Semantics.Economic.Taxation.VatInputCredit
import CnLaw.Semantics.Economic.Taxation.VatInputTransfer

namespace CnLaw.Semantics.VatCreditReconciliation

open VatGeneralMainline

inductive Period where
  | month (index : Nat)
  | quarter (index : Nat)
  deriving DecidableEq

/-- All identifiers and applicable periods are externally confirmed. Comparing
    them does not authenticate records or independently establish eligibility. -/
structure Key where
  taxpayer : String
  year : Nat
  period : Period
  deriving DecidableEq

structure Tagged (α : Type) where
  key : Key
  value : α

def Period.valid : Period → Prop
  | .month i => 1 ≤ i ∧ i ≤ 12
  | .quarter i => 1 ≤ i ∧ i ≤ 4

instance (p : Period) : Decidable p.valid := by cases p <;> unfold Period.valid <;> infer_instance

structure Input where
  opening : Tagged Opening
  output : Tagged Annex1A.Input
  invoices : Tagged VatInputCredit.Input
  transfers : Tagged VatInputTransfer.FilingEvidence
  filing : Tagged Filing

def aligned (x : Input) : Prop :=
  x.filing.key.taxpayer ≠ "" ∧ 2027 ≤ x.filing.key.year ∧ x.filing.key.period.valid ∧
  x.opening.key = x.filing.key ∧ x.output.key = x.filing.key ∧
  x.invoices.key = x.filing.key ∧ x.transfers.key = x.filing.key

instance (x : Input) : Decidable (aligned x) := by unfold aligned; infer_instance

/-- Reconcile both already-reported cells before running the existing general-items
    calculation. The 2027 fence is a necessary condition, not a legal determination
    that the official new form applies to the supplied filing. -/
def run (x : Input) : Option Result :=
  if aligned x ∧
      VatInputCredit.general0B02? x.invoices.value = some x.filing.value.b02 ∧
      VatInputTransfer.general0B04? x.transfers.value = some x.filing.value.b04 then
    runWithAnnex x.opening.value x.output.value x.filing.value
  else none

theorem accepted_iff (x : Input) (r : Result) :
    run x = some r ↔ aligned x ∧
      VatInputCredit.general0B02? x.invoices.value = some x.filing.value.b02 ∧
      VatInputTransfer.general0B04? x.transfers.value = some x.filing.value.b04 ∧
      runWithAnnex x.opening.value x.output.value x.filing.value = some r := by
  unfold run
  split
  · rename_i h
    simp [h.1, h.2.1, h.2.2]
  · rename_i h
    simp [← and_assoc, h]

theorem mismatched_evidence_refused (x : Input)
    (h : ¬ aligned x ∨
      VatInputCredit.general0B02? x.invoices.value ≠ some x.filing.value.b02 ∨
      VatInputTransfer.general0B04? x.transfers.value ≠ some x.filing.value.b04) :
    run x = none := by
  rcases h with h | h | h <;> simp [run, h]

private def key : Key := ⟨"synthetic-A", 2027, .month 1⟩
private def fixture : Input :=
  ⟨⟨key, ⟨0, 0⟩⟩,
    ⟨key, ⟨true, .confirmedAbsent, .confirmedAbsent, .reported ⟨20000, none, 20000, 2600⟩⟩⟩,
    ⟨key, ⟨true, [⟨"I1", 1300, .confirmedCurrentGeneralSpecialInvoice⟩,
                  ⟨"I2", 900, .confirmedCurrentGeneralSpecialInvoice⟩], some 0, some 0⟩⟩,
    ⟨key, ⟨true, [⟨"L1", 80, .confirmedAbnormalLoss⟩,
                  ⟨"L2", 50, .confirmedCollectiveWelfare⟩], true, some 0⟩⟩,
    ⟨key, ⟨2200, 130, 0, 0, 0, 0, 30, 100⟩⟩⟩

example : run fixture = some ⟨2070, 2070, 530, 0, 500, 400, ⟨0, 0⟩⟩ := by decide
example : run {fixture with filing.value.b02 := 2199} = none := by decide
example : run {fixture with filing.value.b04 := 129} = none := by decide
example : run {fixture with invoices.key.taxpayer := "synthetic-B"} = none := by decide
example : run {fixture with transfers.key.period := .month 2} = none := by decide
example : run {fixture with output.key.period := .quarter 1} = none := by decide
example : run {fixture with invoices.value.confirmedComplete := false} = none := by decide
example : run {fixture with transfers.value.immediate2C02Fen := none} = none := by decide
example : run {fixture with output.value.thirteen := .unknown} = none := by decide
example : run {fixture with filing.value.wholeB10 := 1} = none := by decide

end CnLaw.Semantics.VatCreditReconciliation
