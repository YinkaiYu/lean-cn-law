import CnLaw.Semantics.Economic.Taxation.VatRateEdges

namespace CnLaw.Semantics.VatCrossBorderWithholding

open CnLaw.Semantics.VatRateEdges (Rate)

/- 《中华人民共和国增值税法》第十五条（2026-01-01 起）。
   https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
   One externally classified transaction. No imports, special collection rules,
   exemptions or rate inference. The agency fact concerns the statutory exception,
   NOT mere presence of an agent. See also 实施条例第三十五条第二款:
   https://shanghai.chinatax.gov.cn/zzzb/zcwj/202601/t478908.html -/
structure Facts where
  underCurrentRules : Option Bool
  overseasSupplier : Option Bool
  domesticTaxableTransaction : Option Bool
  ordinaryScope : Option Bool
  compliantDomesticAgentForFilingAndPayment : Option Bool

inductive Route | purchaserWithholds | agentFilesAndPays deriving DecidableEq

def InScope (f : Facts) : Prop :=
  f.underCurrentRules = some true ∧ f.overseasSupplier = some true ∧
  f.domesticTaxableTransaction = some true ∧ f.ordinaryScope = some true

instance (f : Facts) : Decidable (InScope f) := by unfold InScope; infer_instance

/-- Article 15(1). Unknown agency status never defaults to purchaser withholding. -/
def route? (f : Facts) : Option Route :=
  if InScope f then
    match f.compliantDomesticAgentForFilingAndPayment with
    | some false => some .purchaserWithholds
    | some true => some .agentFilesAndPays
    | none => none
  else none

theorem purchaser_iff (f : Facts) :
    route? f = some .purchaserWithholds ↔
    InScope f ∧ f.compliantDomesticAgentForFilingAndPayment = some false := by
  cases h : f.compliantDomesticAgentForFilingAndPayment with
  | none => simp [route?, h]
  | some b => cases b <;> simp [route?, h]

theorem agent_iff (f : Facts) :
    route? f = some .agentFilesAndPays ↔
    InScope f ∧ f.compliantDomesticAgentForFilingAndPayment = some true := by
  cases h : f.compliantDomesticAgentForFilingAndPayment with
  | none => simp [route?, h]
  | some b => cases b <;> simp [route?, h]

theorem no_route_iff (f : Facts) :
    route? f = none ↔ ¬ InScope f ∨ f.compliantDomesticAgentForFilingAndPayment = none := by
  cases h : f.compliantDomesticAgentForFilingAndPayment with
  | none => simp [route?, h]
  | some b => cases b <;> simp [route?, h]

/-- Article 15(2). Supply only verified VAT-exclusive RMB sales (fen) and the
applicable rate for this transaction. Positive whole-fen results only.
None means no purchaser amount returned, not zero tax or a legal prohibition. -/
def purchaserTax? (f : Facts) (sales : Option Nat) (rate : Option Rate) : Option Nat :=
  match route? f, sales, rate with
  | some .purchaserWithholds, some n, some r =>
    let t := n * r.pct / 100
    if 0 < t ∧ n * r.pct = t * 100 then some t else none
  | _, _, _ => none

theorem tax_iff (f : Facts) (s : Option Nat) (p : Option Rate) (t : Nat) :
    purchaserTax? f s p = some t ↔
    route? f = some .purchaserWithholds ∧ 0 < t ∧
    ∃ n r, s = some n ∧ p = some r ∧ n * r.pct = t * 100 := by
  cases h : route? f with
  | none => simp [purchaserTax?, h]
  | some a =>
    cases a with
    | agentFilesAndPays => simp [purchaserTax?, h]
    | purchaserWithholds =>
      cases s <;> cases p <;> simp [purchaserTax?, h]
      omega

theorem no_tax_result_iff (f : Facts) (s : Option Nat) (p : Option Rate) :
    purchaserTax? f s p = none ↔
    route? f ≠ some .purchaserWithholds ∨
    ¬ ∃ n r t, s = some n ∧ p = some r ∧ 0 < t ∧ n * r.pct = t * 100 := by
  constructor
  · intro h
    by_cases ha : route? f = some .purchaserWithholds
    · right
      rintro ⟨n, r, t, hs, hp, ht, he⟩
      have := (tax_iff f s p t).mpr ⟨ha, ht, n, r, hs, hp, he⟩
      simp [h] at this
    · exact Or.inl ha
  · intro h
    cases he : purchaserTax? f s p with
    | none => rfl
    | some t =>
      obtain ⟨ha, ht, n, r, hs, hp, eq⟩ := (tax_iff f s p t).mp he
      exact False.elim ((h.resolve_left (fun hn => hn ha)) ⟨n, r, t, hs, hp, ht, eq⟩)

theorem zero_or_one_fen (f : Facts) (n : Nat) (hn : n ≤ 1) (p : Option Rate) :
    purchaserTax? f (some n) p = none := by
  apply (no_tax_result_iff _ _ _).mpr
  right
  rintro ⟨m, r, t, hm, _, ht, eq⟩
  have := Option.some.inj hm
  cases r <;> simp [Rate.pct] at eq <;> omega

private def sample (a : Option Bool) : Facts :=
  ⟨some true, some true, some true, some true, a⟩

example : purchaserTax? (sample (some false)) (some 10000) (some .six) = some 600 := by decide
example : purchaserTax? (sample (some false)) (some 10001) (some .six) = none := by decide
example : route? (sample (some true)) = some .agentFilesAndPays := by decide
example : purchaserTax? (sample (some true)) (some 10000) (some .six) = none := by decide
example : route? (sample none) = none := by decide

end CnLaw.Semantics.VatCrossBorderWithholding
