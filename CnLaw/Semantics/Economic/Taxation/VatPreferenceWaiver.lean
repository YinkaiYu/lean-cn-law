import Std

/-! 《中华人民共和国增值税法》第二十七、三十八条，普通境内优惠放弃后的单项限制。
https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
财政部 税务总局公告2026年第25号第八、十一条（一般纳税人声明及衔接）：
https://fgk.chinatax.gov.cn/zcfgk/c102416/c5252024/content.html
国家税务总局公告2026年第4号第一、四、五条（小规模特定减免可全部或部分放弃）：
https://fgk.chinatax.gov.cn/zcfgk/c100012/c5247426/content.html
不适用《实施条例》第四十九条出口特别路径：
https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
-/
namespace CnLaw.Semantics.VatPreferenceWaiver

structure Month where
  year : Nat
  month : Nat
  deriving DecidableEq

def Month.index (m : Month) := m.year * 12 + m.month

def Month.Valid (m : Month) : Prop := 2026 ≤ m.year ∧ 1 ≤ m.month ∧ m.month ≤ 12

instance (m : Month) : Decidable m.Valid := by unfold Month.Valid; infer_instance

/-- General taxpayer: event month and first restricted month are separate evidence.
No default from the filing date. Pre-September matters already handled are excluded. -/
structure Declaration where
  unprocessedAtTransition : Option Bool
  writtenAndFiledWithCompetentAuthority : Option Bool
  /-- Only a stated start proven to be the start of a full calendar month. -/
  statedStart : Option Month

inductive Status
  | general (d : Declaration)
  | smallScale
  | unknownOrChanged

structure Case where
  /-- Month of the matter for Announcement 25 item XI, not necessarily the filing month. -/
  event : Month
  /-- Verified first full restricted month for general taxpayers, or verified
      effective waiver month for small-scale taxpayers. Never inferred from filing. -/
  start : Month
  query : Month
  /-- Same taxpayer, same legal preference, one confirmed waiver, stable status,
      ordinary domestic scope, applicable versions and month basis independently checked. -/
  verifiedSameItemAndTaxpayer : Option Bool
  verifiedWaiverAndMonthBasis : Option Bool
  ordinaryDomesticRulesConfirmed : Option Bool
  status : Status

inductive Result
  | barred
  | elapsed
  | smallScaleException
  deriving DecidableEq

def Common (c : Case) : Prop :=
  c.event.Valid ∧ c.start.Valid ∧ c.query.Valid ∧
  c.event.index ≤ c.start.index ∧ c.start.index ≤ c.query.index ∧
  c.verifiedSameItemAndTaxpayer = some true ∧ c.verifiedWaiverAndMonthBasis = some true ∧
  c.ordinaryDomesticRulesConfirmed = some true

instance (c : Case) : Decidable (Common c) := by unfold Common; infer_instance

def Filed (c : Case) (d : Declaration) : Prop :=
  (2026 * 12 + 9 ≤ c.event.index ∨ d.unprocessedAtTransition = some true) ∧
  d.writtenAndFiledWithCompetentAuthority = some true ∧ d.statedStart = some c.start

instance (c : Case) (d : Declaration) : Decidable (Filed c d) := by unfold Filed; infer_instance

/-- Only the Article 27 bar for this waiver. Neither elapsed nor the exception
establishes current eligibility, rescission, reinstatement or a refund. -/
def checkBar (c : Case) : Option Result :=
  if Common c then
    match c.status with
    | .unknownOrChanged => none
    | .smallScale => some .smallScaleException
    | .general d =>
      if Filed c d then
        if c.query.index < c.start.index + 36 then some .barred else some .elapsed
      else none
  else none

theorem outside (c : Case) (h : ¬ Common c) : checkBar c = none := by simp [checkBar, h]

theorem small_iff (c : Case) :
    checkBar c = some .smallScaleException ↔ Common c ∧ c.status = .smallScale := by
  cases h : c.status with
  | general d => by_cases hf : Filed c d <;>
      by_cases ht : c.query.index < c.start.index + 36 <;> simp [checkBar, h, hf, ht]
  | _ => simp [checkBar, h]

theorem barred_iff (c : Case) (d : Declaration) (h : c.status = .general d) :
    checkBar c = some .barred ↔ Common c ∧ Filed c d ∧ c.query.index < c.start.index + 36 := by
  simp [checkBar, h]

theorem elapsed_iff (c : Case) (d : Declaration) (h : c.status = .general d) :
    checkBar c = some .elapsed ↔ Common c ∧ Filed c d ∧ c.start.index + 36 ≤ c.query.index := by
  simp [checkBar, h, Nat.not_lt]

theorem refused_iff (c : Case) :
    checkBar c = none ↔ ¬ Common c ∨
      (match c.status with
       | .unknownOrChanged => True
       | .smallScale => False
       | .general d => ¬ Filed c d) := by
  cases h : c.status with
  | general d =>
    by_cases hf : Filed c d <;> by_cases ht : c.query.index < c.start.index + 36 <;>
      simp [checkBar, h, hf, ht]
  | _ => simp [checkBar, h]

theorem transition (c : Case) (d : Declaration) (h : c.status = .general d)
    (he : c.event.index < 2026 * 12 + 9) (hu : d.unprocessedAtTransition ≠ some true) :
    checkBar c = none := by
  apply (refused_iff c).mpr
  right
  simp [h, Filed, Nat.not_le.mpr he, hu]

theorem last_month (c : Case) (d : Declaration) (h : c.status = .general d)
    (hc : Common c) (hf : Filed c d) (ht : c.query.index = c.start.index + 35) :
    checkBar c = some .barred := (barred_iff c d h).mpr ⟨hc, hf, by omega⟩

theorem first_after (c : Case) (d : Declaration) (h : c.status = .general d)
    (hc : Common c) (hf : Filed c d) (ht : c.query.index = c.start.index + 36) :
    checkBar c = some .elapsed := (elapsed_iff c d h).mpr ⟨hc, hf, by omega⟩

theorem third_anniversary (c : Case) (d : Declaration) (h : c.status = .general d)
    (hc : Common c) (hf : Filed c d)
    (hy : c.query.year = c.start.year + 3) (hm : c.query.month = c.start.month) :
    checkBar c = some .elapsed := by
  apply first_after c d h hc hf
  unfold Month.index
  omega

theorem before_start (c : Case) (ht : c.query.index < c.start.index) :
    checkBar c = none := by
  apply outside
  intro hc
  exact Nat.not_le.mpr ht hc.2.2.2.2.1

private def sept : Month := ⟨2026, 9⟩
private def aug : Month := ⟨2026, 8⟩
private def filed : Declaration := ⟨none, some true, some sept⟩
private def sample : Case :=
  ⟨sept, sept, sept, some true, some true, some true, .general filed⟩

example : checkBar sample = some .barred := by decide
example : checkBar {sample with query := ⟨2029, 8⟩} = some .barred := by decide
example : checkBar {sample with query := ⟨2029, 9⟩} = some .elapsed := by decide
example : checkBar {sample with query := aug} = none := by decide
example : checkBar {sample with event := aug} = none := by decide
example : checkBar {sample with event := aug, status := .general ⟨some true, some true, some sept⟩} = some .barred := by decide
example : checkBar {sample with status := .general ⟨none, none, some sept⟩} = none := by decide
example : checkBar {sample with status := .general ⟨none, some true, some aug⟩} = none := by decide
example : checkBar {sample with status := .smallScale} = some .smallScaleException := by decide
example : checkBar {sample with status := .unknownOrChanged} = none := by decide
example : checkBar {sample with verifiedSameItemAndTaxpayer := some false} = none := by decide
example : checkBar {sample with ordinaryDomesticRulesConfirmed := none} = none := by decide

end CnLaw.Semantics.VatPreferenceWaiver
