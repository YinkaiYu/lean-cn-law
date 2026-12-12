import Init

/-!
# CnLaw.Semantics.NuclearSafetyTimeline — 《中华人民共和国核安全法》建造许可证有效期与审查时钟语义建模

法律信息：中华人民共和国核安全法（2018-01-01 施行，`cn_04_066`，94 条 / 181 款）；
本法不在 `corpus/*.md` main 90 之内——先例为 CnLaw/Semantics/Administrative/NuclearSafety/NuclearSafetyCore.lean
对非主语料法律的处理方式；文本来源为仓库骨架锚
CnLawNational/N/Administrative/S066/Part001.lean（i_49、i_62、i_63 为本模块，
i_53、i_55 为交叉引用）。本模块逐字引文均抄自上述骨架文本，不另行编造。

范围（与 Core 互补）：NuclearSafetyCore 已建模第 27 条第 3 款运行许可证有效期（设计寿期）
与第 28 条届满前五年延期申请（第 27 条第 3 款 i_53、第 28 条 i_55）；本模块只建模
第 26 条建造许可证有效期上限与延期建造例外，以及第 32 条两项审查时钟，不重复 Core 口径。

编号核验列表（逐字核对骨架 CnLawNational/N/Administrative/S066/Part001.lean）：
- 第 26 条第 2 款（i_49，s_26）：
  「核设施建造许可证的有效期不得超过十年。有效期届满，需要延期建造的，应当报国务院
  核安全监督管理部门审查批准。但是，有下列情形之一且经评估不存在安全风险的除外：」
  骨架 i_49 的例外列举字段逐字为：「国家政策或者行为导致核设施延期建造」、
  「用于科学研究的核设施」、「用于工程示范的核设施」、「用于乏燃料后处理的核设施」
  （四项）。本模块以参数 `exceptionApplies` 表示“属于上述四项情形之一”（外部认定），
  不在模型内展开四项的个案认定。
- 第 32 条第 1 款（i_62，s_32）：
  「国务院核安全监督管理部门应当依照法定条件和程序，对核设施安全许可申请组织安全技术
  审查，满足核安全要求的，在技术审查完成之日起二十日内，依法作出准予许可的决定。」
- 第 32 条第 2 款（i_63，s_32）：
  「国务院核安全监督管理部门审批核设施建造、运行许可申请时，应当向国务院有关部门和
  核设施所在地省、自治区、直辖市人民政府征询意见，被征询意见的单位应当在三个月内
  给予答复。」

建模约定：
- 第 26 条以月为单位：十年 = 120 个月；「不得超过十年」含端点，120 个月有效、
  121 个月无效。选月而非日，是因为条文以年表述、无日数细节可锚。
- 第 32 条以日为单位：决策时钟为技术审查完成之日起二十日（20 日）；
  征询意见答复时钟条文作「三个月」，本模块**声明约定：三个月 ≈ 90 日**，即答复
  截止 = 征询日 + 90（建模日）。日历月长度不一（28—31 日），90 日仅为本模块的
  统一建模时钟；全部第 32 条定理只关于这一建模的 90 日时钟，不主张与日历
  「三个月」的等价性。第 32 条内两钟均以日计、不混月计，以保证可比。
- 例外结构按条文「有下列情形之一且经评估不存在安全风险的除外」：免于报请审查批准
  须两要件同时成立——属于列举情形之一（`exceptionApplies`）且经评估不存在安全风险
  （`noSafetyRiskAssessed`）；仅具其一仍须报请批准。

分类：positive verification（现行规则核验）+ quantified clock relationship（第 32 条
两钟相差 70 个建模日的量化关系）。本模块不就第 32 条两钟并行关系提出立法缺陷主张；
两钟并行关系（答复三个月与决策二十日的程序衔接）待法学核查。

Claim：GitHub issue #1249（https://github.com/lean-cn-law/lean-cn-law/issues/1249），
与 NuclearSafetyCore 同一 claim 下的互补模块。
-/

namespace CnLaw.Semantics.NuclearSafetyTimeline

/-! ## 第 26 条 — 建造许可证有效期上限（不得超过十年）与延期建造例外 -/

/-- 第 26 条第 2 款首句逐字文本（骨架 i_49）：
「核设施建造许可证的有效期不得超过十年。」
建模约定：以月计，十年 = 120 个月；「不得超过」含端点，故恰 120 个月仍有效。 -/
def constructionLicenceValid (validityMonths : Nat) : Bool := decide (validityMonths ≤ 120)

/-- 第 26 条延期建造事实（参数均由外部认定）：
- `expired`：建造许可证有效期是否已经届满，且需要延期建造；
- `exceptionApplies`：是否属于骨架 i_49 列举情形之一——「国家政策或者行为导致
  核设施延期建造」「用于科学研究的核设施」「用于工程示范的核设施」
  「用于乏燃料后处理的核设施」；
- `noSafetyRiskAssessed`：是否经评估不存在安全风险（对应条文「且经评估不存在
  安全风险」）。 -/
structure ConstructionExtensionFacts where
  expired : Bool
  exceptionApplies : Bool
  noSafetyRiskAssessed : Bool
  deriving Repr, DecidableEq

/-- 第 26 条第 2 款后半逐字文本（骨架 i_49）：
「有效期届满，需要延期建造的，应当报国务院核安全监督管理部门审查批准。但是，
有下列情形之一且经评估不存在安全风险的除外：」
即：届满需延期而又不属于“列举情形之一且经评估不存在安全风险”时，须报请审查批准；
两要件缺一，例外不成立。 -/
def extensionApprovalRequired (f : ConstructionExtensionFacts) : Bool :=
  f.expired && !(f.exceptionApplies && f.noSafetyRiskAssessed)

/-- 建造许可证有效期不超过十年当且仅当其月数不超过 120。 -/
theorem art26_validity_cap_iff (m : Nat) :
    constructionLicenceValid m = true ↔ m ≤ 120 := by
  simp [constructionLicenceValid]

/-- 悬崖算例：恰十年（120 个月）仍有效，121 个月失效，0 个月（下界）在上限内。 -/
theorem art26_validity_cliff_concrete :
    constructionLicenceValid 120 = true ∧ constructionLicenceValid 121 = false ∧
    constructionLicenceValid 0 = true := by
  decide

/-- 须报请延期建造审查批准当且仅当有效期已经届满，且不属于“列举情形之一且经评估
不存在安全风险”的例外（例外须两要件同时成立）。 -/
theorem art26_extension_required_iff (f : ConstructionExtensionFacts) :
    extensionApprovalRequired f = true ↔
      f.expired = true ∧ ¬(f.exceptionApplies = true ∧ f.noSafetyRiskAssessed = true) := by
  obtain ⟨e, ex, a⟩ := f
  cases e <;> cases ex <;> cases a <;> simp [extensionApprovalRequired]

/-- 例外算例：届满且两要件齐备（列举情形 + 评估无风险）→ 不须报请；
届满但仅具列举情形、或仅具无风险评估 → 仍须报请；未届满 → 不须报请。 -/
theorem art26_extension_exception_concrete :
    extensionApprovalRequired ⟨true, true, true⟩ = false ∧
    extensionApprovalRequired ⟨true, true, false⟩ = true ∧
    extensionApprovalRequired ⟨true, false, true⟩ = true ∧
    extensionApprovalRequired ⟨true, false, false⟩ = true ∧
    extensionApprovalRequired ⟨false, false, false⟩ = false := by
  decide

/-- 未届满时永远不须报请延期建造审查批准（例外两要件在未届满时不发生作用）。 -/
theorem art26_extension_not_expired_never_required (f : ConstructionExtensionFacts)
    (h : f.expired = false) :
    extensionApprovalRequired f = false := by
  simp [extensionApprovalRequired, h]

/-! ## 第 32 条 — 审查时钟：决策二十日与征询答复三个月（建模 90 日） -/

/-- 第 32 条第 1 款逐字文本（骨架 i_62）：
「国务院核安全监督管理部门应当依照法定条件和程序，对核设施安全许可申请组织安全技术
审查，满足核安全要求的，在技术审查完成之日起二十日内，依法作出准予许可的决定。」
建模约定：以日计，技术审查完成日为 0 点，决策截止日 = 完成日 + 20。 -/
def decisionDeadlineDay (techReviewDoneDay : Nat) : Nat := techReviewDoneDay + 20

/-- 决策及时当且仅当决策日不晚于技术审查完成日 + 20 日的截止日。 -/
def decisionTimely (doneDay decisionDay : Nat) : Bool :=
  decide (decisionDay ≤ decisionDeadlineDay doneDay)

/-- 第 32 条第 2 款逐字文本（骨架 i_63）：
「国务院核安全监督管理部门审批核设施建造、运行许可申请时，应当向国务院有关部门和
核设施所在地省、自治区、直辖市人民政府征询意见，被征询意见的单位应当在三个月内
给予答复。」
声明约定：三个月 ≈ 90 日，答复截止日 = 征询日 + 90（建模日）；定理只关于这一
建模 90 日时钟，不主张与日历三个月的等价。 -/
def opinionReplyDeadlineDay (consultationDay : Nat) : Nat := consultationDay + 90

/-- 答复及时当且仅当答复日不晚于征询日 + 90（建模）日的截止日。 -/
def opinionReplyTimely (consultationDay replyDay : Nat) : Bool :=
  decide (replyDay ≤ opinionReplyDeadlineDay consultationDay)

/-- 决策及时当且仅当决策日不超过技术审查完成日 + 20 日。 -/
theorem art32_decision_timely_iff (doneDay decisionDay : Nat) :
    decisionTimely doneDay decisionDay = true ↔ decisionDay ≤ doneDay + 20 := by
  show (decide (decisionDay ≤ doneDay + 20) = true) ↔ decisionDay ≤ doneDay + 20
  simp only [decide_eq_true_eq]

/-- 悬崖算例：技术审查于第 100 日完成，截止第 120 日——第 120 日决策及时，
第 121 日决策不及时。 -/
theorem art32_decision_cliff_concrete :
    decisionDeadlineDay 100 = 120 ∧ decisionTimely 100 120 = true ∧
    decisionTimely 100 121 = false := by
  decide

/-- 答复及时当且仅当答复日不超过征询日 + 90（建模）日。 -/
theorem art32_reply_timely_iff (consultationDay replyDay : Nat) :
    opinionReplyTimely consultationDay replyDay = true ↔ replyDay ≤ consultationDay + 90 := by
  show (decide (replyDay ≤ consultationDay + 90) = true) ↔ replyDay ≤ consultationDay + 90
  simp only [decide_eq_true_eq]

/-- 答复时钟悬崖算例：征询于第 10 日，截止（建模）第 100 日——第 100 日答复及时，
第 101 日答复不及时。 -/
theorem art32_reply_cliff_concrete :
    opinionReplyDeadlineDay 10 = 100 ∧ opinionReplyTimely 10 100 = true ∧
    opinionReplyTimely 10 101 = false := by
  decide

/-- 两钟量化关系（positive fact，非缺陷主张）：以同一日为起点，征询答复截止日
（+90 建模日）比许可决策截止日（+20 日）晚 70 个建模日，即
`replyDeadline(x) = decisionDeadline(x) + 70`。 -/
theorem art32_clock_gap_quantified (x : Nat) :
    opinionReplyDeadlineDay x = decisionDeadlineDay x + 70 := by
  unfold opinionReplyDeadlineDay decisionDeadlineDay
  omega

/-- 决策时钟单调性：较早的决策日及时，则任何不晚于它的决策日也及时。 -/
theorem art32_timely_mono (doneDay dec1 dec2 : Nat) (h : dec1 ≤ dec2)
    (ht : decisionTimely doneDay dec2 = true) :
    decisionTimely doneDay dec1 = true := by
  rw [art32_decision_timely_iff] at ht ⊢
  omega

/-- Main.lean 演示输出入口（由 Main 以单条语句调用）：第 26 条有效期悬崖与延期例外交例、
第 32 条决策/答复两钟悬崖与 70 日差。 -/
def demoOutput : IO Unit := do
  IO.println ""
  IO.println "《核安全法》第26条建造许可证有效期与延期例外、第32条审查时钟"
  IO.println s!"    - 第26条 有效期月数 120/121/0 时有效={constructionLicenceValid 120} / {constructionLicenceValid 121} / {constructionLicenceValid 0}; 延期报请(届满+情形+无风险/仅情形/仅评估/皆无/未届满): {extensionApprovalRequired ⟨true, true, true⟩} / {extensionApprovalRequired ⟨true, true, false⟩} / {extensionApprovalRequired ⟨true, false, true⟩} / {extensionApprovalRequired ⟨true, false, false⟩} / {extensionApprovalRequired ⟨false, false, false⟩}"
  IO.println s!"    - 第32条 技术审查完成第100日: 截止={decisionDeadlineDay 100}, 第120/121日决策及时={decisionTimely 100 120} / {decisionTimely 100 121}; 征询第10日: 答复截止={opinionReplyDeadlineDay 10}, 第100/101日答复及时={opinionReplyTimely 10 100} / {opinionReplyTimely 10 101}; 同起点两钟差={opinionReplyDeadlineDay 0 - decisionDeadlineDay 0} 个建模日"

end CnLaw.Semantics.NuclearSafetyTimeline
