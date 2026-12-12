import Init

/-!
Civil Code Article 630, effective 2021-01-01.
Source: corpus/civil_code_contracts.md.
Official text:
https://gdca.miit.gov.cn/zwgk/zcwj/flfg/art/2020/art_573d6ef5018b46b6a4e1f31ca085a710.html

The caller establishes applicability, fruit identity, physical batch
disjointness, legally effective delivery, and the effectiveness and coverage
of an unconditional allocation agreement.

Times are verified order keys, not calendar days or ownership-transfer dates.
Quantities are exact whole units of one homogeneous fruit type.
Unknown evidence remains pending. Deposit and loss/damage risk are excluded.
-/

namespace CnLaw.Semantics.SaleFruits

inductive Agreement where
  | noneConfirmed
  | unknown
  | agreed (seller buyer : Nat)
  deriving Repr, DecidableEq

inductive Basis where
  | beforeDelivery
  | afterDelivery
  | agreement
  deriving Repr, DecidableEq

inductive PendingReason where
  | quantityEvidence
  | productionEvidence
  | agreementEvidence
  | deliveryEvidence
  | coincidentTimes
  | inconsistentAgreementQuantity
  deriving Repr, DecidableEq

inductive Decision where
  | allocated (basis : Basis) (seller buyer : Nat)
  | pending (reason : PendingReason)
  deriving Repr, DecidableEq

structure Batch where
  id : Nat
  quantity : Option Nat
  producedAt : Option Nat
  agreement : Agreement
  deriving Repr, DecidableEq

def knownBatch (id quantity producedAt : Nat)
    (agreement : Agreement) : Batch :=
  ⟨id, some quantity, some producedAt, agreement⟩

def defaultDecision
    (quantity producedAt deliveredAt : Nat) : Decision :=
  if producedAt < deliveredAt then
    .allocated .beforeDelivery quantity 0
  else if deliveredAt < producedAt then
    .allocated .afterDelivery 0 quantity
  else
    .pending .coincidentTimes

def decideBatch
    (deliveredAt : Option Nat) (batch : Batch) : Decision :=
  match batch.quantity, batch.producedAt with
  | none, _ => .pending .quantityEvidence
  | some _, none => .pending .productionEvidence
  | some quantity, some producedAt =>
    match batch.agreement with
    | .unknown => .pending .agreementEvidence
    | .agreed seller buyer =>
      if seller + buyer = quantity then
        .allocated .agreement seller buyer
      else
        .pending .inconsistentAgreementQuantity
    | .noneConfirmed =>
      match deliveredAt with
      | none => .pending .deliveryEvidence
      | some time => defaultDecision quantity producedAt time

structure Totals where
  seller : Nat
  buyer : Nat
  pendingQuantity : Nat
  unknownQuantityBatches : Nat
  pendingBatches : Nat
  deriving Repr, DecidableEq

def addTotals (a b : Totals) : Totals :=
  ⟨a.seller + b.seller,
   a.buyer + b.buyer,
   a.pendingQuantity + b.pendingQuantity,
   a.unknownQuantityBatches + b.unknownQuantityBatches,
   a.pendingBatches + b.pendingBatches⟩

private def totalsOf (quantity : Option Nat) : Decision → Totals
  | .allocated _ seller buyer => ⟨seller, buyer, 0, 0, 0⟩
  | .pending _ =>
    match quantity with
    | some q => ⟨0, 0, q, 0, 1⟩
    | none => ⟨0, 0, 0, 1, 1⟩

def batchTotals
    (deliveredAt : Option Nat) (batch : Batch) : Totals :=
  totalsOf batch.quantity (decideBatch deliveredAt batch)

private def accumulate
    (deliveredAt : Option Nat) : List Batch → Totals
  | [] => ⟨0, 0, 0, 0, 0⟩
  | batch :: rest =>
    addTotals
      (batchTotals deliveredAt batch)
      (accumulate deliveredAt rest)

def knownQuantity : List Batch → Nat
  | [] => 0
  | batch :: rest =>
    batch.quantity.getD 0 + knownQuantity rest

def unknownQuantityCount : List Batch → Nat
  | [] => 0
  | batch :: rest =>
    (if batch.quantity.isNone then 1 else 0) +
      unknownQuantityCount rest

inductive CaseResult where
  | pendingApplicability
  | outsideScope
  | duplicateBatchIds
  | assessed (totals : Totals)
  deriving Repr, DecidableEq

def assess (applicable : Option Bool)
    (deliveredAt : Option Nat)
    (batches : List Batch) : CaseResult :=
  match applicable with
  | none => .pendingApplicability
  | some false => .outsideScope
  | some true =>
    if (batches.map Batch.id).Nodup then
      .assessed (accumulate deliveredAt batches)
    else
      .duplicateBatchIds

theorem default_before (q p d : Nat) (h : p < d) :
    defaultDecision q p d =
      .allocated .beforeDelivery q 0 := by
  simp [defaultDecision, h]

theorem default_after (q p d : Nat) (h : d < p) :
    defaultDecision q p d =
      .allocated .afterDelivery 0 q := by
  have hn : ¬ p < d := by omega
  simp [defaultDecision, hn, h]

theorem default_coincident (q t : Nat) :
    defaultDecision q t t =
      .pending .coincidentTimes := by
  simp [defaultDecision]

theorem default_seller_iff (q p d : Nat) :
    defaultDecision q p d =
      .allocated .beforeDelivery q 0 ↔ p < d := by
  by_cases h : p < d
  · simp [defaultDecision, h]
  · simp [defaultDecision, h]
    split <;> simp

theorem default_buyer_iff (q p d : Nat) :
    defaultDecision q p d =
      .allocated .afterDelivery 0 q ↔ d < p := by
  by_cases h : p < d
  · have hn : ¬ d < p := by omega
    simp [defaultDecision, h, hn]
  · simp [defaultDecision, h]

theorem default_pending_iff (q p d : Nat) :
    defaultDecision q p d =
      .pending .coincidentTimes ↔ p = d := by
  by_cases h : p < d
  · have hn : p ≠ d := by omega
    simp [defaultDecision, h, hn]
  · by_cases h' : d < p
    · have hn : p ≠ d := by omega
      simp [defaultDecision, h, h', hn]
    · have he : p = d := by omega
      simp [defaultDecision, he]

theorem missing_quantity
    (id : Nat) (p d : Option Nat) (a : Agreement) :
    decideBatch d ⟨id, none, p, a⟩ =
      .pending .quantityEvidence := by
  rfl

theorem missing_production
    (id q : Nat) (d : Option Nat) (a : Agreement) :
    decideBatch d ⟨id, some q, none, a⟩ =
      .pending .productionEvidence := by
  rfl

theorem unknown_agreement
    (id q p : Nat) (d : Option Nat) :
    decideBatch d (knownBatch id q p .unknown) =
      .pending .agreementEvidence := by
  rfl

theorem missing_delivery (id q p : Nat) :
    decideBatch none (knownBatch id q p .noneConfirmed) =
      .pending .deliveryEvidence := by
  rfl

theorem agreement_priority
    (id q p seller buyer : Nat) (d : Option Nat)
    (h : seller + buyer = q) :
    decideBatch d
      (knownBatch id q p (.agreed seller buyer)) =
      .allocated .agreement seller buyer := by
  simp [decideBatch, knownBatch, h]

theorem inconsistent_agreement_pending
    (id q p seller buyer : Nat) (d : Option Nat)
    (h : seller + buyer ≠ q) :
    decideBatch d
      (knownBatch id q p (.agreed seller buyer)) =
      .pending .inconsistentAgreementQuantity := by
  simp [decideBatch, knownBatch, h]

theorem agreement_independent_of_delivery
    (id q p seller buyer : Nat) (d₁ d₂ : Option Nat) :
    decideBatch d₁
      (knownBatch id q p (.agreed seller buyer)) =
    decideBatch d₂
      (knownBatch id q p (.agreed seller buyer)) := by
  rfl

theorem exact_handover_boundary (q t : Nat) :
    defaultDecision q t (t + 1) =
      .allocated .beforeDelivery q 0 ∧
    defaultDecision q (t + 1) t =
      .allocated .afterDelivery 0 q ∧
    defaultDecision q t t =
      .pending .coincidentTimes := by
  exact ⟨default_before q t (t + 1) (by omega),
    default_after q (t + 1) t (by omega),
    default_coincident q t⟩

theorem delivery_order_changes_allocation
    (id q p early late : Nat)
    (hq : 0 < q) (he : early < p) (hl : p < late) :
    batchTotals (some early)
      (knownBatch id q p .noneConfirmed) =
      ⟨0, q, 0, 0, 0⟩ ∧
    batchTotals (some late)
      (knownBatch id q p .noneConfirmed) =
      ⟨q, 0, 0, 0, 0⟩ ∧
    (Totals.mk 0 q 0 0 0) ≠
      (Totals.mk q 0 0 0 0) := by
  have hne : ¬ p < early := by omega
  simp [batchTotals, decideBatch, knownBatch,
    defaultDecision, hne, he, hl, totalsOf]
  omega

theorem allocated_conserves
    (d : Option Nat) (b : Batch)
    (basis : Basis) (s u : Nat)
    (h : decideBatch d b = .allocated basis s u) :
    ∃ q, b.quantity = some q ∧ s + u = q := by
  rcases b with ⟨id, qty, production, agreement⟩
  cases qty with
  | none => simp [decideBatch] at h
  | some q =>
    refine ⟨q, rfl, ?_⟩
    cases production with
    | none => simp [decideBatch] at h
    | some p =>
      cases agreement with
      | unknown => simp [decideBatch] at h
      | agreed seller buyer =>
        simp only [decideBatch] at h
        split at h <;> simp_all
      | noneConfirmed =>
        cases d with
        | none => simp [decideBatch] at h
        | some time =>
          simp only [decideBatch, defaultDecision] at h
          split at h
          · cases h; simp
          · split at h <;> cases h <;> simp

theorem batch_quantity_conserved
    (d : Option Nat) (b : Batch) :
    (batchTotals d b).seller +
      (batchTotals d b).buyer +
      (batchTotals d b).pendingQuantity =
      b.quantity.getD 0 := by
  unfold batchTotals
  generalize he : decideBatch d b = decision
  cases decision with
  | allocated basis s u =>
    obtain ⟨q, hq, hsum⟩ :=
      allocated_conserves d b basis s u he
    simp [totalsOf, hq, hsum]
  | pending reason =>
    cases b.quantity <;> simp [totalsOf]

theorem batch_unknown_quantity_count
    (d : Option Nat) (b : Batch) :
    (batchTotals d b).unknownQuantityBatches =
      if b.quantity.isNone then 1 else 0 := by
  cases hq : b.quantity with
  | none =>
    simp [batchTotals, decideBatch, hq, totalsOf]
  | some q =>
    unfold batchTotals
    cases decideBatch d b <;> simp [totalsOf, hq]

private theorem accumulate_conserved
    (d : Option Nat) (batches : List Batch) :
    (accumulate d batches).seller +
      (accumulate d batches).buyer +
      (accumulate d batches).pendingQuantity =
      knownQuantity batches := by
  induction batches with
  | nil => rfl
  | cons b bs ih =>
    have hb := batch_quantity_conserved d b
    simp only [accumulate, addTotals, knownQuantity]
    omega

private theorem accumulate_unknown_count
    (d : Option Nat) (batches : List Batch) :
    (accumulate d batches).unknownQuantityBatches =
      unknownQuantityCount batches := by
  induction batches with
  | nil => rfl
  | cons b bs ih =>
    simp [accumulate, addTotals, unknownQuantityCount,
      batch_unknown_quantity_count, ih]

private theorem accumulate_no_pending
    (d : Option Nat) (batches : List Batch)
    (h : (accumulate d batches).pendingBatches = 0) :
    (accumulate d batches).pendingQuantity = 0 ∧
      (accumulate d batches).unknownQuantityBatches = 0 := by
  induction batches with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have hb : (batchTotals d b).pendingBatches = 0 := by
      simp only [accumulate, addTotals] at h
      omega
    have hr : (accumulate d bs).pendingBatches = 0 := by
      simp only [accumulate, addTotals] at h
      omega
    have hc :
        (batchTotals d b).pendingQuantity = 0 ∧
        (batchTotals d b).unknownQuantityBatches = 0 := by
      unfold batchTotals at *
      cases hd : decideBatch d b with
      | allocated basis s u => simp [totalsOf]
      | pending reason =>
        cases hq : b.quantity <;>
          simp [hd, hq, totalsOf] at hb
    obtain ⟨hp, hu⟩ := ih hr
    simp [accumulate, addTotals, hc.1, hc.2, hp, hu]

theorem applicability_unknown
    (d : Option Nat) (batches : List Batch) :
    assess none d batches = .pendingApplicability := by
  rfl

theorem applicability_excluded
    (d : Option Nat) (batches : List Batch) :
    assess (some false) d batches = .outsideScope := by
  rfl

theorem duplicate_ids_rejected
    (d : Option Nat) (batches : List Batch)
    (h : ¬ (batches.map Batch.id).Nodup) :
    assess (some true) d batches =
      .duplicateBatchIds := by
  simp [assess, h]

theorem assessed_requires_scope_and_unique_ids
    (a : Option Bool) (d : Option Nat)
    (batches : List Batch) (t : Totals)
    (h : assess a d batches = .assessed t) :
    a = some true ∧ (batches.map Batch.id).Nodup := by
  cases a with
  | none => simp [assess] at h
  | some v =>
    cases v with
    | false => simp [assess] at h
    | true =>
      simp only [assess] at h
      split at h
      · exact ⟨rfl, by assumption⟩
      · cases h

theorem case_quantity_conserved
    (a : Option Bool) (d : Option Nat)
    (batches : List Batch) (t : Totals)
    (h : assess a d batches = .assessed t) :
    t.seller + t.buyer + t.pendingQuantity =
      knownQuantity batches := by
  obtain ⟨ha, hu⟩ :=
    assessed_requires_scope_and_unique_ids a d batches t h
  subst a
  simp [assess, hu] at h
  subst t
  exact accumulate_conserved d batches

theorem case_unknown_quantities_preserved
    (a : Option Bool) (d : Option Nat)
    (batches : List Batch) (t : Totals)
    (h : assess a d batches = .assessed t) :
    t.unknownQuantityBatches =
      unknownQuantityCount batches := by
  obtain ⟨ha, hu⟩ :=
    assessed_requires_scope_and_unique_ids a d batches t h
  subst a
  simp [assess, hu] at h
  subst t
  exact accumulate_unknown_count d batches

theorem resolved_case_conserved
    (a : Option Bool) (d : Option Nat)
    (batches : List Batch) (t : Totals)
    (h : assess a d batches = .assessed t)
    (hp : t.pendingBatches = 0) :
    t.seller + t.buyer = knownQuantity batches ∧
      t.unknownQuantityBatches = 0 := by
  have hall := case_quantity_conserved a d batches t h
  obtain ⟨ha, hu⟩ :=
    assessed_requires_scope_and_unique_ids a d batches t h
  subst a
  simp [assess, hu] at h
  subst t
  obtain ⟨hzero, hunknown⟩ :=
    accumulate_no_pending d batches hp
  exact ⟨by omega, hunknown⟩

theorem two_batches_default
    (before after p₁ p₂ d : Nat)
    (h₁ : p₁ < d) (h₂ : d < p₂) :
    assess (some true) (some d)
      [knownBatch 1 before p₁ .noneConfirmed,
       knownBatch 2 after p₂ .noneConfirmed] =
      .assessed ⟨before, after, 0, 0, 0⟩ := by
  have hn : ¬ p₂ < d := by omega
  simp [assess, knownBatch, accumulate, addTotals,
    batchTotals, decideBatch, defaultDecision,
    h₁, h₂, hn, totalsOf]

theorem positive_case_witness (before after : Nat) :
    assess (some true) (some 10)
      [knownBatch 1 (before + 1) 9 .noneConfirmed,
       knownBatch 2 (after + 1) 11 .noneConfirmed] =
      .assessed ⟨before + 1, after + 1, 0, 0, 0⟩ := by
  exact two_batches_default
    (before + 1) (after + 1) 9 11 10
    (by decide) (by decide)

theorem acceptance_three_five :
    assess (some true) (some 10)
      [knownBatch 1 3 9 .noneConfirmed,
       knownBatch 2 5 11 .noneConfirmed] =
      .assessed ⟨3, 5, 0, 0, 0⟩ := by
  decide

theorem acceptance_agreement_override :
    assess (some true) (some 10)
      [knownBatch 1 3 9 (.agreed 0 3),
       knownBatch 2 5 11 (.agreed 5 0)] =
      .assessed ⟨5, 3, 0, 0, 0⟩ := by
  decide

theorem acceptance_partial_pending :
    assess (some true) (some 10)
      [knownBatch 1 3 9 .noneConfirmed,
       knownBatch 2 5 10 .noneConfirmed] =
      .assessed ⟨3, 0, 5, 0, 1⟩ := by
  decide

theorem acceptance_missing_delivery :
    assess (some true) none
      [knownBatch 1 3 9 .noneConfirmed,
       knownBatch 2 5 11 .noneConfirmed] =
      .assessed ⟨0, 0, 8, 0, 2⟩ := by
  decide

theorem zero_and_empty_boundaries :
    assess (some true) none [] =
      .assessed ⟨0, 0, 0, 0, 0⟩ ∧
    assess (some true) (some 10)
      [knownBatch 1 0 10 .noneConfirmed] =
      .assessed ⟨0, 0, 0, 0, 1⟩ ∧
    assess (some true) (some 10)
      [⟨1, none, some 9, .noneConfirmed⟩] =
      .assessed ⟨0, 0, 0, 1, 1⟩ := by
  decide

/-- Replay the default split and an incomplete delivery record. -/
def demoOutput : IO Unit := do
  let batches := [knownBatch 1 3 9 .noneConfirmed, knownBatch 2 5 11 .noneConfirmed]
  IO.println "《民法典》第630条：买卖标的物的孳息"
  for delivery in [some 10, none] do
    match assess (some true) delivery batches with
    | .assessed t =>
      IO.println s!"    - 交付顺序键 {delivery}：出卖人 {t.seller}，买受人 {t.buyer}，待核 {t.pendingQuantity}"
    | _ => throw (IO.userError "Unexpected sale-fruits example input")

end CnLaw.Semantics.SaleFruits
