import Lean

/-! 《公司法》第54条“公司不能清偿到期债务”的认定时点。
读法一（严格）：以生效的终结本次执行程序裁定为前提，主张日不早于裁定生效日
（终本裁定一般作出即生效）。
读法二（实质）：以公司客观上缺乏清偿能力已经认定为前提，终本裁定只是认定依据之一。
两种读法在条文中均无明文，属于有待解释填补的问题，本模块将其分开建模。
日期按自然整日序数建模；本模块只处理时点门控，
“不能清偿”认定之后的受偿数额计算见 `CompanyAcceleratedCapital.lean`。 -/

namespace CnLaw.Semantics.CompanyLaw.AcceleratedCapitalTiming

/-- 一次第54条主张的门控输入。
- `claimDay`：债权人向股东主张的日期（日序数）。
- `rulingDay`：终结本次执行程序裁定的生效日期；`none` 表示尚无生效裁定。
- `insolvencyOtherwise`：除终本裁定外，是否已依其他证据认定公司客观上缺乏清偿能力。 -/
structure Gate where
  claimDay : Nat
  rulingDay : Option Nat
  insolvencyOtherwise : Bool
  deriving DecidableEq, Repr

/-- 终本裁定已生效且不晚于主张日。 -/
def rulingEffectiveBy (g : Gate) : Bool :=
  match g.rulingDay with
  | some d => decide (d ≤ g.claimDay)
  | none => false

/-- 读法二下“公司客观上缺乏清偿能力”是否已经认定：
不晚于主张日生效的终本裁定是依据之一，其他证据亦可。 -/
def insolvencyEstablished (g : Gate) : Bool :=
  g.insolvencyOtherwise || rulingEffectiveBy g

/-- 读法一（严格）：以生效的终本裁定为前提，主张日不早于裁定生效日。 -/
def canClaimStrict (g : Gate) : Bool := rulingEffectiveBy g

/-- 读法二（实质）：以公司客观上缺乏清偿能力已经认定为前提。 -/
def canClaimSubstantive (g : Gate) : Bool := insolvencyEstablished g

/-! ## 读法一的性质 -/

/-- 读法一：可以主张，当且仅当存在已经生效的终本裁定，且主张日不早于其生效日。 -/
theorem canClaimStrict_iff (g : Gate) :
    canClaimStrict g = true ↔ ∃ d, g.rulingDay = some d ∧ d ≤ g.claimDay := by
  unfold canClaimStrict rulingEffectiveBy
  cases hr : g.rulingDay with
  | none => simp
  | some d => simp

/-- 读法一：裁定生效之前的主张不能成立。 -/
theorem canClaimStrict_before (g : Gate) (d : Nat)
    (hd : g.rulingDay = some d) (hlt : g.claimDay < d) :
    canClaimStrict g = false := by
  have h : ¬ d ≤ g.claimDay := by omega
  unfold canClaimStrict rulingEffectiveBy
  rw [hd]
  simp [h]

/-- 读法一：尚无生效裁定时，一律不能主张。 -/
theorem canClaimStrict_withoutRuling (g : Gate) (hd : g.rulingDay = none) :
    canClaimStrict g = false := by
  unfold canClaimStrict rulingEffectiveBy
  rw [hd]

/-! ## 两种读法的关系 -/

/-- 有不晚于主张日生效的终本裁定，即认为“缺乏清偿能力”已经认定；
读法一下可以主张的情形，读法二下均可主张。
（终本裁定以穷尽执行措施、无财产可供执行为前提，故作此推定；
终本之后公司又有财产的情形不在本模块范围内。） -/
theorem strict_implies_substantive (g : Gate) (h : canClaimStrict g = true) :
    canClaimSubstantive g = true := by
  unfold canClaimStrict at h
  unfold canClaimSubstantive insolvencyEstablished
  simp [h]

/-! ## 读法二的性质 -/

/-- 读法二：依终本裁定之外的其他证据认定缺乏清偿能力的，可以主张。 -/
theorem canClaimSubstantive_of_proven (g : Gate)
    (h : g.insolvencyOtherwise = true) :
    canClaimSubstantive g = true := by
  unfold canClaimSubstantive insolvencyEstablished
  simp [h]

/-- 读法二：有不晚于主张日生效的终本裁定的，可以主张（裁定是认定依据之一）。 -/
theorem canClaimSubstantive_of_ruling (g : Gate) (d : Nat)
    (hd : g.rulingDay = some d) (hle : d ≤ g.claimDay) :
    canClaimSubstantive g = true := by
  unfold canClaimSubstantive insolvencyEstablished rulingEffectiveBy
  rw [hd]
  simp [hle]

/-! ## 公司有清偿能力 -/

/-- 公司有财产足以清偿、仅是拒绝支付（“不能清偿”不含“不愿清偿”）：
既无终本裁定，也无其他认定依据时，两种读法下均不能主张。 -/
theorem solvent_company (g : Gate)
    (h1 : g.rulingDay = none) (h2 : g.insolvencyOtherwise = false) :
    canClaimStrict g = false ∧ canClaimSubstantive g = false := by
  unfold canClaimStrict canClaimSubstantive insolvencyEstablished rulingEffectiveBy
  rw [h1]
  simp [h2]

/-! ## 验收看例（#1297） -/

/-- 算例一：裁定生效日 2026-03-01（序数 61），主张日 2026-03-10（序数 70）。 -/
def example1Gate : Gate := ⟨70, some 61, false⟩

/-- 算例一：裁定在先，两种读法下均可主张。 -/
theorem acceptance_example1 :
    canClaimStrict example1Gate = true ∧ canClaimSubstantive example1Gate = true := by
  decide

/-- 算例二：主张日 2026-03-10（序数 70），当时尚无生效裁定。
`proven` 表示是否已依其他证据认定公司缺乏清偿能力。 -/
def example2Gate (proven : Bool) : Gate := ⟨70, none, proven⟩

/-- 算例二之一：已依其他证据认定的，读法二下可以主张，读法一下仍不能。 -/
theorem acceptance_example2_proven :
    canClaimStrict (example2Gate true) = false ∧
      canClaimSubstantive (example2Gate true) = true := by
  decide

/-- 算例二之二：未认定的，两种读法下均不能主张。 -/
theorem acceptance_example2_unproven :
    canClaimStrict (example2Gate false) = false ∧
      canClaimSubstantive (example2Gate false) = false := by
  decide

/-- 算例三：公司有足够财产清偿、只是拒绝支付，两种读法下均不能主张。 -/
theorem acceptance_example3 :
    canClaimStrict (example2Gate false) = false ∧
      canClaimSubstantive (example2Gate false) = false := by
  decide

/-- Main.lean 演示输出入口（由 Main 以单条语句调用，避免主文件 do 块随批次累积过深）：
第54条认定时点两读法验收算例演示。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《公司法》第54条“不能清偿到期债务”的认定时点（读法一：终本裁定生效；读法二：缺乏清偿能力已认定）"
  IO.println s!"    - 算例一(裁定2026-03-01生效, 主张2026-03-10): 读法一 {canClaimStrict example1Gate}, 读法二 {canClaimSubstantive example1Gate}"
  IO.println s!"    - 算例二(主张时尚无裁定, 已依其他证据认定): 读法一 {canClaimStrict (example2Gate true)}, 读法二 {canClaimSubstantive (example2Gate true)}"
  IO.println s!"    - 算例二(主张时尚无裁定, 未认定): 读法一 {canClaimStrict (example2Gate false)}, 读法二 {canClaimSubstantive (example2Gate false)}"
  IO.println s!"    - 算例三(公司有财产仅拒绝支付): 读法一 {canClaimStrict (example2Gate false)}, 读法二 {canClaimSubstantive (example2Gate false)}"

end CnLaw.Semantics.CompanyLaw.AcceleratedCapitalTiming
