import Init

/-! Regulations for the Implementation of the Tendering and Bidding Law,
2019 revision, Art. 35. One submitted bid, with no independent grounds for
retention or special regime. Termination (Art. 31) and normal contracting
(Art. 57(2)) are separate events. This model does not determine interest. -/

namespace CnLaw.Semantics.TenderSecurityReturn

/-- Times are local seconds from a shared midnight, with 86400 units per civil
day. Written withdrawal uses the verified time of receipt by the inviting party.
A rescission requires a separate factual classification. -/
inductive Notice where
  | pending
  | writtenWithdrawal (received : Nat)
  | rescission (atTime : Nat)
  deriving Repr, DecidableEq

inductive ReturnRule where
  | noMoneyCollected
  | evidencePending
  | atCutoff
  | classificationPending
  | dueFrom (receiptDay : Nat)
  | mayRetainOrReturn
  deriving Repr, DecidableEq

def returnRule (cutoff : Nat) (collected : Option Bool) (notice : Notice) : ReturnRule :=
  match collected, notice with
  | some false, _ => .noMoneyCollected
  | none, _ | some true, .pending => .evidencePending
  | some true, .writtenWithdrawal t =>
    if t < cutoff then .dueFrom (t / 86400)
    else if t = cutoff then .atCutoff else .classificationPending
  | some true, .rescission t =>
    if cutoff < t then .mayRetainOrReturn
    else if t = cutoff then .atCutoff else .classificationPending

theorem pending_or_uncollected (cutoff : Nat) (notice : Notice) :
    returnRule cutoff none notice = .evidencePending ∧
    returnRule cutoff (some true) .pending = .evidencePending ∧
    returnRule cutoff (some false) notice = .noMoneyCollected := by
  cases notice <;> exact ⟨rfl, rfl, rfl⟩

theorem withdrawal_due_iff (cutoff t day : Nat) (collected : Option Bool) :
    returnRule cutoff collected (.writtenWithdrawal t) = .dueFrom day ↔
      collected = some true ∧ t < cutoff ∧ t / 86400 = day := by
  rcases collected with _ | (_ | _) <;> simp [returnRule]
  split
  · simp_all
  · split <;> simp <;> omega

theorem discretion_iff (cutoff t : Nat) (collected : Option Bool) :
    returnRule cutoff collected (.rescission t) = .mayRetainOrReturn ↔
      collected = some true ∧ cutoff < t := by
  rcases collected with _ | (_ | _) <;> simp [returnRule] <;> split <;> simp_all

theorem simultaneous (cutoff : Nat) :
    returnRule cutoff (some true) (.writtenWithdrawal cutoff) = .atCutoff ∧
    returnRule cutoff (some true) (.rescission cutoff) = .atCutoff := by
  simp [returnRule]

theorem mismatch (earlier later : Nat) (strict : earlier < later) :
    returnRule earlier (some true) (.writtenWithdrawal later) = .classificationPending ∧
    returnRule later (some true) (.rescission earlier) = .classificationPending := by
  simp [returnRule, Nat.not_lt_of_ge (Nat.le_of_lt strict), Nat.ne_of_lt strict, Nat.ne_of_gt strict]

inductive RefundObservation where
  | pending
  | paidOn (day : Nat)
  /-- Observed through the end of the given day, including that day. -/
  | unpaidThrough (day : Nat)
  deriving Repr, DecidableEq

inductive RefundCheck where
  | inconsistentDates
  | deadlineUnverified
  | paymentUnverified
  | onTime
  | stillOpen
  | late
  deriving Repr, DecidableEq

/-- For a confirmed Art. 35 duty only. The caller supplies the verified
inclusive last day, counting from the day after receipt with any lawful
extensions already resolved. The lower bound detects a shortened period,
but cannot itself verify a calendar extension. -/
def checkRequiredReturn (receipt : Nat) (lastDay : Option Nat)
    (obs : RefundObservation) : RefundCheck :=
  match lastDay with
  | none => .deadlineUnverified
  | some last =>
    if last < receipt + 5 then .inconsistentDates
    else match obs with
    | .pending => .paymentUnverified
    | .paidOn paid =>
      if paid < receipt then .inconsistentDates
      else if paid ≤ last then .onTime else .late
    | .unpaidThrough day =>
      if day < receipt then .inconsistentDates
      else if day < last then .stillOpen else .late

theorem paid_on_time_iff (receipt last paid : Nat) :
    checkRequiredReturn receipt (some last) (.paidOn paid) = .onTime ↔
      receipt + 5 ≤ last ∧ receipt ≤ paid ∧ paid ≤ last := by
  by_cases hl : last < receipt + 5
  · simp [checkRequiredReturn, hl, Nat.not_le.mpr hl]
  by_cases hp : paid < receipt
  · simp [checkRequiredReturn, hl, hp, Nat.not_le.mpr hp]
  by_cases ht : paid ≤ last <;> simp [checkRequiredReturn, hl, hp, ht, Nat.le_of_not_gt hl,
    Nat.le_of_not_gt hp]

theorem refund_boundary (receipt last : Nat) (valid : receipt + 5 ≤ last) :
    checkRequiredReturn receipt (some last) (.paidOn last) = .onTime ∧
    checkRequiredReturn receipt (some last) (.paidOn (last + 1)) = .late ∧
    checkRequiredReturn receipt (some last) (.unpaidThrough last) = .late := by
  have hr : receipt ≤ last := by omega
  simp [checkRequiredReturn, Nat.not_lt.mpr valid, Nat.not_lt.mpr hr,
    show ¬ last + 1 < receipt by omega]

theorem inconsistent_refund_dates (receipt last paid : Nat)
    (invalid : last < receipt + 5 ∨ paid < receipt) :
    checkRequiredReturn receipt (some last) (.paidOn paid) = .inconsistentDates := by
  rcases invalid with h | h <;> simp [checkRequiredReturn, h]

theorem shortened_period (receipt last : Nat) (obs : RefundObservation)
    (short : last < receipt + 5) :
    checkRequiredReturn receipt (some last) obs = .inconsistentDates := by
  simp [checkRequiredReturn, short]

theorem unpaid_cases (receipt last day : Nat) (valid : receipt + 5 ≤ last) :
    (checkRequiredReturn receipt (some last) (.unpaidThrough day) = .inconsistentDates ↔
      day < receipt) ∧
    (checkRequiredReturn receipt (some last) (.unpaidThrough day) = .stillOpen ↔
      receipt ≤ day ∧ day < last) ∧
    (checkRequiredReturn receipt (some last) (.unpaidThrough day) = .late ↔ last ≤ day) := by
  simp only [checkRequiredReturn, ite_eq_right (Nat.not_lt.mpr valid)]
  split
  · simp <;> omega
  · split <;> simp <;> omega

theorem unverified_refund (receipt last : Nat) (obs : RefundObservation)
    (valid : receipt + 5 ≤ last) :
    checkRequiredReturn receipt none obs = .deadlineUnverified ∧
    checkRequiredReturn receipt (some last) .pending = .paymentUnverified := by
  simp [checkRequiredReturn, Nat.not_lt.mpr valid]

theorem return_examples :
    returnRule 86401 (some true) (.writtenWithdrawal 86400) = .dueFrom 1 ∧
    checkRequiredReturn 1 (some 6) (.paidOn 6) = .onTime ∧
    checkRequiredReturn 1 (some 6) (.paidOn 7) = .late ∧
    returnRule 86401 (some true) (.rescission 86402) = .mayRetainOrReturn ∧
    returnRule 86401 (some true) (.writtenWithdrawal 86401) = .atCutoff ∧
    returnRule 86401 (some false) (.writtenWithdrawal 86400) = .noMoneyCollected ∧
    returnRule 86401 (some true) .pending = .evidencePending := by decide

def demoOutput : IO Unit := do
  let before := returnRule 86401 (some true) (.writtenWithdrawal 86400)
  let after := returnRule 86401 (some true) (.rescission 86402)
  IO.println s!"实施条例第35条 截止前一秒书面撤回：{repr before}，截止后一秒撤销：{repr after}"
  for day in [6, 7] do
    let result := checkRequiredReturn 1 (some 6) (.paidOn day)
    IO.println s!"第6日为核定末日，第{day}日退还：{repr result}"

end CnLaw.Semantics.TenderSecurityReturn
