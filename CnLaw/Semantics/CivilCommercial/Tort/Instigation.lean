import Init.Omega

/-!
# 教唆、帮助侵权中的受偿上限和监护人追偿

《民法典》第 1169 条第 2 款（2021 年 1 月 1 日施行，`corpus/civil_code_tort.md`）
与侵权责任编解释（一）第 11、12 条（法释〔2024〕12 号，2024 年 9 月 27 日施行，
`corpus/civil_code_tort_interp1.md`）。假定已按解释第 26 条确定适用。

适用于已认定一名教唆人或帮助人教唆、帮助无民事行为能力人或限制民事行为能力人
实施侵权，被侵权人合并请求该人与一名监护人承担责任的情形。损失、监护人未尽
职责的范围及实际支付均由外部核定。不涉及受托人、其他赔付来源或内部追偿已清偿。
-/

namespace CnLaw.Semantics.Instigation

/-- 第 11 条的特定理由是既不知道也不应当知道行为人的民事行为能力状况。 -/
inductive Plea where
  | notRaised
  | seekExemption
  | seekJointAndSeveralWithGuardian
  deriving DecidableEq, Repr

/-- 以分计。先由监护人向被侵权人垫付，再记录教唆人或帮助人向被侵权人的给付。
guardianShare 是未尽职责对应的责任额，已尽职责时为零。 -/
structure Ledger where
  loss : Nat
  guardianShare : Nat
  guardianAdvance : Nat
  otherPaid : Nat
  deriving DecidableEq, Repr

/-- 被侵权人可再受偿总额、其中监护人尚应承担的上限、监护人的内部追偿额。 -/
structure Amounts where
  outstanding : Nat
  guardianLimit : Nat
  recourse : Nat
  deriving DecidableEq, Repr

structure Result where
  pleaRejected : Bool
  amounts : Amounts
  deriving DecidableEq, Repr

/-- 先校验账目。监护人先付可以超过自己责任，但双方对外合计不能超过应受偿损失。 -/
def assess (l : Ledger) (p : Plea) : Option Result :=
  if l.guardianShare ≤ l.loss ∧ l.guardianAdvance + l.otherPaid ≤ l.loss then
    let remaining := l.loss - (l.guardianAdvance + l.otherPaid)
    some ⟨decide (p ≠ .notRaised),
      ⟨remaining, min remaining (l.guardianShare - l.guardianAdvance),
        l.guardianAdvance - l.guardianShare⟩⟩
  else none

/-- 校验双方拟再向被侵权人支付的数额。内部追偿不占用被侵权人的余额。 -/
def fits (a : Amounts) (guardian other : Nat) : Bool :=
  decide (guardian + other ≤ a.outstanding ∧ guardian ≤ a.guardianLimit)

theorem invalid_iff (l : Ledger) (p : Plea) :
    assess l p = none ↔ l.loss < l.guardianShare ∨ l.loss < l.guardianAdvance + l.otherPaid := by
  unfold assess
  split <;> simp <;> omega

private theorem ledger_facts (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r) :
    l.guardianShare ≤ l.loss ∧ l.guardianAdvance + l.otherPaid ≤ l.loss ∧
    r.pleaRejected = decide (p ≠ .notRaised) ∧
    r.amounts.outstanding = l.loss - (l.guardianAdvance + l.otherPaid) ∧
    r.amounts.guardianLimit = min r.amounts.outstanding (l.guardianShare - l.guardianAdvance) ∧
    r.amounts.recourse = l.guardianAdvance - l.guardianShare := by
  unfold assess at h
  split at h
  · obtain ⟨h₁, h₂⟩ := ‹_ ∧ _›
    cases h
    exact ⟨h₁, h₂, rfl, rfl, rfl, rfl⟩
  · contradiction

/-- 以该理由要求免责或改与监护人承担连带责任均不获支持。 -/
theorem plea_iff (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r) :
    r.pleaRejected = true ↔ p = .seekExemption ∨ p = .seekJointAndSeveralWithGuardian := by
  rw [(ledger_facts l p r h).2.2.1]
  cases p <;> decide

theorem plea_preserves_amounts (l : Ledger) (p q : Plea) :
    (assess l p).map Result.amounts = (assess l q).map Result.amounts := by
  unfold assess
  split <;> rfl

/-- 教唆人或帮助人可被要求补足整个未受偿余额，监护人的上限不能再叠加。 -/
theorem full_balance (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r) :
    l.guardianAdvance + l.otherPaid + r.amounts.outstanding = l.loss ∧
    fits r.amounts 0 r.amounts.outstanding = true ∧
    ∀ n, 0 < n → fits r.amounts n r.amounts.outstanding = false := by
  obtain ⟨_, _, _, _, _, _⟩ := ledger_facts l p r h
  refine ⟨by omega, by simp [fits], ?_⟩
  intro n positive
  simp only [fits, decide_eq_false_iff_not]
  omega

/-- 对任意两笔拟付额，同时检验总受偿上限与监护人尚未支付的责任范围。 -/
theorem fits_iff (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r)
    (guardian other : Nat) :
    fits r.amounts guardian other = true ↔
      l.guardianAdvance + l.otherPaid + guardian + other ≤ l.loss ∧
      guardian ≤ l.guardianShare - l.guardianAdvance := by
  obtain ⟨_, _, _, _, _, _⟩ := ledger_facts l p r h
  simp only [fits, decide_eq_true_eq]
  omega

/-- 第 12 条第 2 款，内部追偿只针对监护人先付超出自身责任的部分。 -/
theorem recourse_amount (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r) :
    r.amounts.recourse = l.guardianAdvance - l.guardianShare :=
  (ledger_facts l p r h).2.2.2.2.2

theorem recourse_iff (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r) :
    0 < r.amounts.recourse ↔ l.guardianShare < l.guardianAdvance := by
  rw [recourse_amount l p r h]
  omega

theorem recourse_one_fen (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r) :
    r.amounts.recourse = 1 ↔ l.guardianAdvance = l.guardianShare + 1 := by
  rw [recourse_amount l p r h]
  omega

/-- 若教唆人或帮助人补足对外余额并清偿追偿额，两人的最终净负担之和恰等于损失。 -/
theorem net_conservation (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r) :
    l.guardianAdvance - r.amounts.recourse = min l.guardianAdvance l.guardianShare ∧
    min l.guardianAdvance l.guardianShare + (l.otherPaid + r.amounts.outstanding +
      r.amounts.recourse) = l.loss := by
  obtain ⟨_, _, _, _, _, _⟩ := ledger_facts l p r h
  omega

theorem zero_share (l : Ledger) (p : Plea) (r : Result) (h : assess l p = some r)
    (hz : l.guardianShare = 0) :
    r.amounts.guardianLimit = 0 ∧ r.amounts.recourse = l.guardianAdvance := by
  obtain ⟨_, _, _, _, _, _⟩ := ledger_facts l p r h
  omega

theorem zero_loss (p : Plea) :
    assess ⟨0, 0, 0, 0⟩ p = some ⟨decide (p ≠ .notRaised), ⟨0, 0, 0⟩⟩ := by
  rfl

theorem payment_examples :
    assess ⟨10000, 3000, 4000, 0⟩ .seekExemption = some ⟨true, ⟨6000, 0, 1000⟩⟩ ∧
    assess ⟨10000, 3000, 3000, 0⟩ .seekJointAndSeveralWithGuardian =
      some ⟨true, ⟨7000, 0, 0⟩⟩ ∧
    assess ⟨10000, 3000, 1000, 8500⟩ .notRaised = some ⟨false, ⟨500, 500, 0⟩⟩ ∧
    assess ⟨10000, 3000, 4000, 6000⟩ .notRaised = some ⟨false, ⟨0, 0, 1000⟩⟩ ∧
    assess ⟨10000, 3000, 4000, 6001⟩ .notRaised = none := by
  decide

def demoOutput : IO Unit := do
  for advance in [4000, 3000] do
    let some r := assess ⟨10000, 3000, advance, 0⟩ .notRaised
      | throw (IO.userError "监护人先付算例账目应有效")
    IO.println s!"    - 教唆、帮助侵权（分），监护人先付 {advance}，受害人尚可受偿 {r.amounts.outstanding}，监护人可追偿 {r.amounts.recourse}"

end CnLaw.Semantics.Instigation
