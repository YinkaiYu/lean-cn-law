import Init.Data.List.Nat.Sum

/-! Government Procurement Law, 2014 revision, Arts. 31(3) and 49.
Each ledger covers all amounts chargeable to one verified route for the same
original contract through the assessment date.
This checks the express conditions of that route for ordinary procurement.
Zero original value, empty records and zero-value entries are input limits of
this model of paid additions, not statutory grounds for invalidity. -/
namespace CnLaw.Semantics.ProcurementAdditions

structure OriginalContract where
  amountFen : Nat
  supplier : Nat
  deriving Repr

inductive Subject where
  | goods | works | services
  deriving DecidableEq, Repr

structure TopUp where
  amountFen : Nat
  subject : Subject
  supplier : Nat
  consistencyRequired : Bool
  serviceCompatibilityRequired : Bool
  mustUseOriginalSupplier : Bool
  deriving Repr

structure Supplement where
  amountFen : Nat
  supplier : Nat
  duringPerformance : Bool
  needed : Bool
  sameSubjectMatter : Bool
  otherTermsUnchanged : Bool
  agreedWithSupplier : Bool
  deriving Repr

def withinCap (originalFen : Nat) (amountsFen : List Nat) : Bool :=
  decide (10 * amountsFen.sum ≤ originalFen)

def art31Conditions (original : OriginalContract) (entry : TopUp) : Bool :=
  (entry.subject != .works) && decide (entry.supplier = original.supplier) &&
    (entry.consistencyRequired || entry.serviceCompatibilityRequired) && entry.mustUseOriginalSupplier

def art49Conditions (original : OriginalContract) (entry : Supplement) : Bool :=
  decide (entry.supplier = original.supplier) && entry.duringPerformance && entry.needed &&
    entry.sameSubjectMatter && entry.otherTermsUnchanged && entry.agreedWithSupplier

inductive Check where
  | outsideOrdinaryProcurement
  | missingOriginalAmountOrEntries
  | zeroEntry
  | checked (otherConditionsMet amountWithinCap : Bool)
  deriving DecidableEq, Repr

private def assess (ordinary : Bool) (original : OriginalContract) (entries : List α)
    (qualifies : α → Bool) (amountFen : α → Nat) : Check :=
  if !ordinary then .outsideOrdinaryProcurement
  else if original.amountFen = 0 ∨ entries = [] then .missingOriginalAmountOrEntries
  else if 0 ∈ entries.map amountFen then .zeroEntry
  else .checked (entries.all qualifies) (withinCap original.amountFen (entries.map amountFen))

def assessArt31 (ordinary : Bool) (original : OriginalContract) (entries : List TopUp) : Check :=
  assess ordinary original entries (art31Conditions original) TopUp.amountFen

def assessArt49 (ordinary : Bool) (original : OriginalContract)
    (entries : List Supplement) : Check :=
  assess ordinary original entries (art49Conditions original) Supplement.amountFen

theorem cap_iff (originalFen : Nat) (amounts : List Nat) :
    withinCap originalFen amounts = true ↔ 10 * amounts.sum ≤ originalFen := by
  simp [withinCap]

theorem cap_boundary (total : Nat) :
    withinCap (10 * total) [total] = true ∧ withinCap (10 * total) [total + 1] = false := by
  simp [withinCap]
  exact decide_eq_false (by omega)

theorem cap_last_fen (originalFen : Nat) :
    withinCap originalFen [originalFen / 10] = true ∧
    withinCap originalFen [originalFen / 10 + 1] = false := by
  simp [withinCap]
  exact ⟨decide_eq_true (by omega), decide_eq_false (by omega)⟩

theorem cap_split (originalFen a b : Nat) (prior subsequent : List Nat) :
    withinCap originalFen (prior ++ (a + b) :: subsequent) =
      withinCap originalFen (prior ++ a :: b :: subsequent) := by
  simp [withinCap, List.sum_append, Nat.add_assoc]

theorem art31_entry_iff (original : OriginalContract) (entry : TopUp) :
    art31Conditions original entry = true ↔
      entry.subject ≠ .works ∧ entry.supplier = original.supplier ∧
      (entry.consistencyRequired = true ∨ entry.serviceCompatibilityRequired = true) ∧
      entry.mustUseOriginalSupplier = true := by
  simp [art31Conditions, bne_iff_ne, and_assoc]

theorem art49_entry_iff (original : OriginalContract) (entry : Supplement) :
    art49Conditions original entry = true ↔
      entry.supplier = original.supplier ∧ entry.duringPerformance = true ∧
      entry.needed = true ∧ entry.sameSubjectMatter = true ∧ entry.otherTermsUnchanged = true ∧
      entry.agreedWithSupplier = true := by
  simp [art49Conditions, and_assoc]

private theorem passed_iff (ordinary : Bool) (original : OriginalContract) (entries : List α)
    (qualifies : α → Bool) (amountFen : α → Nat) :
    assess ordinary original entries qualifies amountFen = .checked true true ↔
      ordinary = true ∧ original.amountFen ≠ 0 ∧ entries ≠ [] ∧
      0 ∉ entries.map amountFen ∧ (∀ item ∈ entries, qualifies item = true) ∧
      10 * (entries.map amountFen).sum ≤ original.amountFen := by
  unfold assess withinCap
  grind

theorem art31_passed_iff (ordinary : Bool) (original : OriginalContract) (entries : List TopUp) :
    assessArt31 ordinary original entries = .checked true true ↔
      ordinary = true ∧ original.amountFen ≠ 0 ∧ entries ≠ [] ∧
      0 ∉ entries.map TopUp.amountFen ∧ (∀ item ∈ entries, art31Conditions original item = true) ∧
      10 * (entries.map TopUp.amountFen).sum ≤ original.amountFen :=
  passed_iff ordinary original entries _ _

theorem art49_passed_iff (ordinary : Bool) (original : OriginalContract)
    (entries : List Supplement) :
    assessArt49 ordinary original entries = .checked true true ↔
      ordinary = true ∧ original.amountFen ≠ 0 ∧ entries ≠ [] ∧
      0 ∉ entries.map Supplement.amountFen ∧ (∀ item ∈ entries, art49Conditions original item = true) ∧
      10 * (entries.map Supplement.amountFen).sum ≤ original.amountFen :=
  passed_iff ordinary original entries _ _

private theorem assess_perm (ordinary : Bool) (original : OriginalContract) {xs ys : List α}
    (qualifies : α → Bool) (amountFen : α → Nat) (perm : xs.Perm ys) :
    assess ordinary original xs qualifies amountFen = assess ordinary original ys qualifies amountFen := by
  have empty : xs = [] ↔ ys = [] := by
    constructor <;> intro h
    · simpa [h] using perm.symm
    · simpa [h] using perm
  simp only [assess, empty, perm.all_eq, withinCap, (perm.map amountFen).mem_iff,
    (perm.map amountFen).sum_nat]

theorem art31_order_invariant (ordinary : Bool) (original : OriginalContract) {xs ys : List TopUp}
    (perm : xs.Perm ys) : assessArt31 ordinary original xs = assessArt31 ordinary original ys :=
  assess_perm ordinary original _ _ perm

theorem art49_order_invariant (ordinary : Bool) (original : OriginalContract)
    {xs ys : List Supplement} (perm : xs.Perm ys) :
    assessArt49 ordinary original xs = assessArt49 ordinary original ys :=
  assess_perm ordinary original _ _ perm

theorem art31_missing (original : OriginalContract) (entries : List TopUp)
    (missing : original.amountFen = 0 ∨ entries = []) :
    assessArt31 true original entries = .missingOriginalAmountOrEntries := by
  simp [assessArt31, assess, missing]

theorem art49_missing (original : OriginalContract) (entries : List Supplement)
    (missing : original.amountFen = 0 ∨ entries = []) :
    assessArt49 true original entries = .missingOriginalAmountOrEntries := by
  simp [assessArt49, assess, missing]

theorem art31_zero_entry (original : OriginalContract) (entries : List TopUp)
    (base : original.amountFen ≠ 0) (zero : 0 ∈ entries.map TopUp.amountFen) :
    assessArt31 true original entries = .zeroEntry := by
  have h : entries ≠ [] := by rintro rfl; simp at zero
  simp only [assessArt31, assess, base, h, zero, Bool.not_true, Bool.false_eq_true,
    or_self, ite_false, ite_true]

theorem art49_zero_entry (original : OriginalContract) (entries : List Supplement)
    (base : original.amountFen ≠ 0) (zero : 0 ∈ entries.map Supplement.amountFen) :
    assessArt49 true original entries = .zeroEntry := by
  have h : entries ≠ [] := by rintro rfl; simp at zero
  simp only [assessArt49, assess, base, h, zero, Bool.not_true, Bool.false_eq_true,
    or_self, ite_false, ite_true]

theorem outside_ordinary (original : OriginalContract) (topups : List TopUp)
    (supplements : List Supplement) :
    assessArt31 false original topups = .outsideOrdinaryProcurement ∧
    assessArt49 false original supplements = .outsideOrdinaryProcurement := ⟨rfl, rfl⟩

private def sampleOriginal : OriginalContract := ⟨100000000, 1⟩

theorem additions_examples :
    assessArt31 true sampleOriginal
      [⟨6000000, .goods, 1, true, false, true⟩, ⟨4000000, .goods, 1, true, false, true⟩] =
      .checked true true ∧
    assessArt31 true sampleOriginal
      [⟨6000000, .goods, 1, true, false, true⟩, ⟨4000001, .goods, 1, true, false, true⟩] =
      .checked true false ∧
    assessArt31 true sampleOriginal [⟨5000000, .goods, 2, true, false, true⟩] =
      .checked false true ∧
    assessArt49 true sampleOriginal
      [⟨6000000, 1, true, true, true, true, true⟩, ⟨4000000, 1, true, true, true, true, true⟩] =
      .checked true true ∧
    assessArt49 true sampleOriginal
      [⟨6000000, 1, true, true, true, true, true⟩, ⟨4000001, 1, true, true, true, true, true⟩] =
      .checked true false ∧
    assessArt49 true sampleOriginal [⟨5000000, 1, true, true, true, false, true⟩] =
      .checked false true := by decide

def demoOutput : IO Unit := do
  let topUp := fun n => assessArt31 true sampleOriginal
    [⟨6000000, .goods, 1, true, false, true⟩, ⟨n, .goods, 1, true, false, true⟩]
  let changed := assessArt49 true sampleOriginal [⟨5000000, 1, true, true, true, false, true⟩]
  IO.println s!"《政府采购法》第31、49条（其他条件、金额上限）：添购10% {repr (topUp 4000000)}，超一分 {repr (topUp 4000001)}，追加5%但变更其他条款 {repr changed}"

end CnLaw.Semantics.ProcurementAdditions
