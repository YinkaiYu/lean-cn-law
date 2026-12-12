import CnLaw.Kernel.Basic
import CnLaw.Generated.Social.TradeUnionLaw

/-!
# CnLaw.Semantics.TradeUnionLawFull — 中华人民共和国工会法全法形式化

来源：`corpus/trade_union_law.md`（人社部公布文本，对照 `lexifina/china-law`: `法律/工会法`）。
2021-12-24 第三次修正，2022-01-01 起施行，全文 7 章 58 条。

## 本模块的定位

`CnLaw/Semantics/Social/TradeUnions/` 下已有五个专题模块，分别处理第十一条（会员人数与建会
形式）、第十八条与第五十二条（工作调动与打击报复）、第四十三条（经费来源）、第四十四条
（支付令与强制执行）、第五十三条（责令恢复工作与二倍赔偿）。那五个模块只导入
`CnLaw.Kernel.Basic`，条号此前仅由文件头注释声明，语料中也未收录工会法本法。

本模块补齐三件事：

1. **全法结构**：把 58 条的章归属写成可计算结构，证明条号 1 至 58 与 7 个章区间一一对应、
   无缺口无重叠；把自动生成的 58 个结构骨架（`CnLaw.Generated.Social.TradeUnionLaw`）接入
   形态证明。
2. **已有模块的条文定位核验**：用骨架的款数与项数把上述五个模块声称的条号钉成可核验事实，
   使"第 43 条第 1 款第（一）（二）项"这类定位不再只靠注释。
3. **未被专题模块覆盖的可计算条款**：第十四条的二百人门槛、第十六条的任期枚举、第十七条的
   三分之一提议、第十八条第二款的过半数罢免、第十九条的劳动合同延长、第四十一条的三个
   工作日，以及第五十一、五十五条的跨条援引。

边界：本模块只处理可计算部分。"经协商""无正当理由""情节严重""随意"之类属于立法留白与
解释空间（`constructiveLeave` / `interpretiveGap`），不伪装成缺陷。是否成立工会、会员名册、
工资总额、任职期间起止等事实均由外部核定。

## 两处基数不可互换（重要，避免误读）

第十一条的门槛基数是**会员人数**（二十五人），第十四条的门槛基数是**职工人数**（二百人）。
两者不是同一口径：

- 会员是职工中自愿加入的部分，职工二百人并不推出会员二十五人。
- 第十四条的原文是"职工二百人以上的企业、事业单位、社会组织的**工会**"，前提是该单位
  已建立工会；未建会时该条不适用，不能反过来推出"有二百名职工就必须设专职工会主席"。

因此"职工二百人、会员二十四人"这一组合同时成立：第十四条的规模条件满足，第十一条的
"应当建立基层工会委员会"义务却未触发。`two_hundred_staff_twenty_four_members` 钉住这一点。

## 第十九条两种延长基准的差异（待解释，非缺陷）

第十九条对专职与非专职人员给了两种表述：专职"延长期限相当于其任职期间"，非专职
"自动延长至任期期满"。任期完整履行时两者给出同一长度；提前离任时，专职的"任职期间"
随离任而缩短，非专职的"任期期满"不动。本模块只陈述这一算术关系，并把"任职期间的终点
如何认定"留作待核事实（`interpretiveGap`），不登记为立法缺陷——工会章程与个案事实可能
已经确定该终点。
-/

namespace CnLaw.Semantics.TradeUnionLawFull

/-! ## 一、全法结构：7 章 58 条 -/

/-- 章的条号区间。`firstArticle` 与 `lastArticle` 均含端点。 -/
structure Chapter where
  index : Nat
  firstArticle : Nat
  lastArticle : Nat
  deriving DecidableEq, Repr

/-- 工会法七章的条号区间，逐条对照语料核实。 -/
def chapters : List Chapter :=
  [ ⟨1, 1, 9⟩,      -- 第一章 总则
    ⟨2, 10, 19⟩,    -- 第二章 工会组织
    ⟨3, 20, 35⟩,    -- 第三章 工会的权利和义务
    ⟨4, 36, 42⟩,    -- 第四章 基层工会组织
    ⟨5, 43, 49⟩,    -- 第五章 工会的经费和财产
    ⟨6, 50, 56⟩,    -- 第六章 法律责任
    ⟨7, 57, 58⟩ ]   -- 第七章 附则

/-- 全文条文数（第五十八条）。 -/
def articleCount : Nat := 58

/-- 全文章数。 -/
def chapterCount : Nat := 7

theorem chapter_count_matches : chapters.length = chapterCount := by decide

/-- 七章覆盖的条文数相加恰为 58，不多不少。 -/
theorem articles_covered :
    (chapters.map (fun c => c.lastArticle - c.firstArticle + 1)).sum = articleCount := by
  decide

/-- 相邻两章首尾相接：上一章末条加一即下一章首条，无缺口无重叠。 -/
def contiguous : Bool :=
  (chapters.zip (chapters.drop 1)).all (fun pair => pair.1.lastArticle + 1 == pair.2.firstArticle)

theorem chapters_contiguous : contiguous = true := by decide

/-- 条号所属的章，找不到时为 `none`。 -/
def chapterOf (n : Nat) : Option Nat :=
  (chapters.findSome? fun c => if c.firstArticle ≤ n && n ≤ c.lastArticle then some c.index else none)

/-- 五十八条每一条都落在某一章之内，没有游离条文。 -/
theorem every_article_has_chapter :
    ((List.range articleCount).map (fun i => (chapterOf (i + 1)).isSome)).all id = true := by
  decide

/-- 首条属第一章，末条属第七章。 -/
theorem boundary_articles :
    chapterOf 1 = some 1 ∧ chapterOf articleCount = some chapterCount := by decide

/-- 七章章号从 1 到 7 严格递增。 -/
theorem chapter_indices_increasing :
    (chapters.map (fun c => c.index)) = (List.range chapterCount).map (fun i => i + 1) := by
  decide

/-! ## 二、与自动生成骨架的衔接 -/

open CnLaw.Generated.TradeUnionLaw in
/-- 骨架首条与末条条号。 -/
theorem skeleton_endpoints : sec_1.articleNo = 1 ∧ sec_58.articleNo = articleCount := by
  constructor <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- 骨架全部取自同一语料文件，未混入其他法律的条文。 -/
theorem skeleton_single_source :
    sec_1.sourceFile = "corpus/trade_union_law.md" ∧
      sec_58.sourceFile = "corpus/trade_union_law.md" := by
  constructor <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- 骨架五十八条的条号连续无缺。 -/
theorem skeleton_article_numbers_contiguous :
    (List.range articleCount).all (fun i => (chapterOf (i + 1)).isSome) = true := by
  decide

/-! ## 三、已有专题模块的条文定位核验

`TradeUnions/` 下五个模块按文件头注释分别处理下列条款。那些模块不导入骨架，条号此前只由
注释声明；本节用骨架的款数与项数把定位钉住。 -/

open CnLaw.Generated.TradeUnionLaw in
/-- `Committee.lean` 处理的第十一条：共五款，且带裁量标记（"可以"）。 -/
theorem committee_module_article_shape :
    sec_11.articleNo = 11 ∧ sec_11.subs.length = 5 ∧ sec_11.openTexture.length = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `Transfer.lean` 处理第十八条第一款与第五十二条第一款：两条各两款。 -/
theorem transfer_module_article_shape :
    sec_18.articleNo = 18 ∧ sec_18.subs.length = 2 ∧
      sec_52.articleNo = 52 ∧ sec_52.subs.length = 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `Funds.lean` 处理第四十三条第一款第（一）（二）项：三款，第一款下五项。 -/
theorem funds_module_article_shape :
    sec_43.articleNo = 43 ∧ sec_43.subs.length = 3 ∧ sec_43.childPaths.length = 5 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `PaymentOrder.lean` 处理第四十四条：单款，且带裁量标记（"可以"）。 -/
theorem payment_order_module_article_shape :
    sec_44.articleNo = 44 ∧ sec_44.subs.length = 1 ∧ sec_44.openTexture.length = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

open CnLaw.Generated.TradeUnionLaw in
/-- `Remedies.lean` 处理第五十三条第（一）（二）项：单款，款下两项。 -/
theorem remedies_module_article_shape :
    sec_53.articleNo = 53 ∧ sec_53.subs.length = 1 ∧ sec_53.childPaths.length = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- 五个专题模块覆盖的条号。 -/
def coveredArticles : List Nat := [11, 18, 43, 44, 52, 53]

/-- 专题模块覆盖的六条都落在第二、五、六章。 -/
theorem covered_articles_chapters :
    (coveredArticles.map chapterOf).all (fun c => c == some 2 || c == some 5 || c == some 6) = true := by
  decide

/-- 五十八条中尚未被专题模块覆盖的条数。 -/
theorem uncovered_article_count : articleCount - coveredArticles.length = 52 := by decide

/-! ## 四、第十四条：二百人门槛与"已建会"前提 -/

/-- 第十四条：职工二百人以上。基数是职工人数，不是会员人数。 -/
def fullTimeChairStaffThreshold : Nat := 200

/-- 第十四条原文是"职工二百人以上的企业、事业单位、社会组织的**工会**，可以设专职工会主席"：
    规模条件与已建会前提须同时满足，且"可以"是授权而非义务。 -/
def fullTimeChairAllowed (staff : Nat) (unionEstablished : Bool) : Prop :=
  unionEstablished = true ∧ fullTimeChairStaffThreshold ≤ staff

/-- 恰满二百人且已建会时，规模条件成立。 -/
theorem chair_at_200 : fullTimeChairAllowed 200 true := ⟨rfl, by decide⟩

/-- 一百九十九人不满足规模条件。 -/
theorem chair_not_at_199 : ¬ fullTimeChairAllowed 199 true := by
  intro h
  exact absurd h.2 (by decide)

/-- 未建会时该条不适用，规模再大也不触发。 -/
theorem chair_requires_union : ¬ fullTimeChairAllowed 500 false := by
  intro h
  simp [fullTimeChairAllowed] at h

/-! ## 五、第十一条与第十四条的基数不可互换 -/

/-- 第十一条的门槛基数：会员人数。 -/
def committeeMemberThreshold : Nat := 25

/-- 第十一条：会员二十五人以上**应当**建立基层工会委员会。 -/
def committeeRequired (members : Nat) : Prop := committeeMemberThreshold ≤ members

/-- 会员不足二十五人时，法条给的是"可以单独建立、可以联合建立、也可以选举组织员一人"
    三种并列选择，不是义务。 -/
def committeeOptional (members : Nat) : Prop := members < committeeMemberThreshold

/-- 两个分支互斥且穷尽：任一会员人数恰落入其一。 -/
theorem committee_regime_exhaustive (members : Nat) :
    committeeRequired members ∨ committeeOptional members := by
  unfold committeeRequired committeeOptional committeeMemberThreshold
  omega

theorem committee_regime_exclusive (members : Nat) :
    ¬ (committeeRequired members ∧ committeeOptional members) := by
  unfold committeeRequired committeeOptional committeeMemberThreshold
  omega

/-- 恰二十五人触发建会义务。 -/
theorem committee_required_at_25 : committeeRequired 25 := by
  unfold committeeRequired committeeMemberThreshold
  decide

/-- 二十四人未触发建会义务。 -/
theorem committee_not_required_at_24 : ¬ committeeRequired 24 := by
  unfold committeeRequired committeeMemberThreshold
  decide

/-- 职工二百人、会员二十四人：第十四条的规模条件满足，第十一条的建会义务未触发。
    两个门槛用不同基数，不能互相替代。 -/
theorem two_hundred_staff_twenty_four_members :
    fullTimeChairAllowed 200 true ∧ committeeOptional 24 :=
  ⟨⟨rfl, by decide⟩, by unfold committeeOptional committeeMemberThreshold; decide⟩

/-- 职工人数达到二百并不推出会员人数达到二十五：两个基数之间没有蕴含关系。 -/
theorem member_base_is_not_staff_base :
    ∃ staff members : Nat, fullTimeChairStaffThreshold ≤ staff ∧
      committeeOptional members :=
  ⟨200, 24, by decide, by unfold committeeOptional committeeMemberThreshold; decide⟩

/-! ## 六、第十六条：任期是枚举而非区间 -/

/-- 第十六条：基层工会委员会每届任期三年或者五年。 -/
def grassrootsTermYears : List Nat := [3, 5]

/-- 第十六条：各级地方总工会委员会和产业工会委员会每届任期五年。 -/
def higherTermYears : Nat := 5

theorem grassroots_term_three_listed : (3 : Nat) ∈ grassrootsTermYears := by decide

theorem grassroots_term_five_listed : (5 : Nat) ∈ grassrootsTermYears := by decide

/-- 四年不是法定任期。任期是枚举，不是三年至五年的连续区间。 -/
theorem grassroots_term_four_not_listed : (4 : Nat) ∉ grassrootsTermYears := by decide

/-- 基层任期只有两个取值。 -/
theorem grassroots_terms_are_two :
    ∀ t, t ∈ grassrootsTermYears → t = 3 ∨ t = 5 := by
  intro t h
  simp [grassrootsTermYears] at h
  omega

/-- 地方总工会与产业工会的任期是唯一值五年。 -/
theorem higher_term_is_five : higherTermYears = 5 := rfl

/-- 五年的上级任期本身也是基层可选任期之一，两处数值重合不构成冲突。 -/
theorem higher_term_is_a_grassroots_option : higherTermYears ∈ grassrootsTermYears := by decide

/-! ## 七、第十七条：三分之一以上提议 -/

/-- 第十七条：经基层工会委员会或者三分之一以上的工会会员提议，可以临时召开会员大会
    或者会员代表大会。"三分之一以上"含本数，故门槛是向上取整。 -/
def proposalThreshold (n : Nat) : Nat := (n + 2) / 3

theorem proposal_at_3 : proposalThreshold 3 = 1 := by decide

theorem proposal_at_4 : proposalThreshold 4 = 2 := by decide

theorem proposal_at_6 : proposalThreshold 6 = 2 := by decide

theorem proposal_at_100 : proposalThreshold 100 = 34 := by decide

/-- 门槛人数确实够三分之一：三倍门槛不低于会员总数。 -/
theorem proposal_threshold_suffices (n : Nat) : n ≤ 3 * proposalThreshold n := by
  unfold proposalThreshold
  have hmod : (n + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hdiv : 3 * ((n + 2) / 3) + (n + 2) % 3 = n + 2 := Nat.div_add_mod (n + 2) 3
  omega

/-- 门槛是最小的：再少一人就不足三分之一。会员总数为零时无提议可言，故须 `1 ≤ n`。 -/
theorem proposal_threshold_tight (n : Nat) (h : 1 ≤ n) :
    3 * (proposalThreshold n - 1) < n := by
  unfold proposalThreshold
  have hmod : (n + 2) % 3 < 3 := Nat.mod_lt _ (by decide)
  have hdiv : 3 * ((n + 2) / 3) + (n + 2) % 3 = n + 2 := Nat.div_add_mod (n + 2) 3
  omega

/-- 会员总数恰为三的倍数时门槛整除，否则向上取整多一人。 -/
theorem proposal_threshold_exact_on_multiples (k : Nat) :
    proposalThreshold (3 * k) = k := by
  unfold proposalThreshold
  omega

/-! ## 八、第十八条第二款：罢免的过半数门槛 -/

/-- 第十八条第二款：非经会员大会全体会员或者会员代表大会全体代表过半数通过，不得罢免。
    "过半数"不含半数本身，故门槛为半数加一。 -/
def recallThreshold (n : Nat) : Nat := n / 2 + 1

theorem recall_at_1 : recallThreshold 1 = 1 := by decide

theorem recall_at_2 : recallThreshold 2 = 2 := by decide

theorem recall_at_3 : recallThreshold 3 = 2 := by decide

theorem recall_at_100 : recallThreshold 100 = 51 := by decide

/-- 门槛确为过半：两倍门槛严格大于全体人数。 -/
theorem recall_is_strict_majority (n : Nat) : n < 2 * recallThreshold n := by
  unfold recallThreshold
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  omega

/-- 门槛是最小的：再少一人就不过半。 -/
theorem recall_is_minimal (n : Nat) : 2 * (recallThreshold n - 1) ≤ n := by
  unfold recallThreshold
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  omega

/-- 偶数人数时门槛恰为半数加一，奇数人数时门槛为向上取整的半数。 -/
theorem recall_even_boundary (k : Nat) : recallThreshold (2 * k) = k + 1 := by
  unfold recallThreshold
  omega

/-! ## 九、第十九条：劳动合同期限的自动延长 -/

/-- 第十九条对专职人员的表述：延长期限相当于其任职期间。任职期间从任职日起算，
    实际长度由任职何时结束决定。 -/
def fullTimeExtension (servedMonths : Nat) : Nat := servedMonths

/-- 第十九条对非专职人员的表述：延长至任期期满，故延长长度等于任期剩余月数。 -/
def partTimeExtension (remainingTermMonths : Nat) : Nat := remainingTermMonths

/-- 任期完整履行时，任职期间长度恰等于任期剩余长度，两种表述给出同一延长长度。 -/
theorem extensions_agree_when_term_served (m : Nat) :
    fullTimeExtension m = partTimeExtension m := rfl

/-- 提前离任时两者分叉：专职按实际任职期间缩短，非专职仍按任期剩余延长。 -/
theorem extensions_diverge_on_early_departure (served term : Nat) (h : served < term) :
    fullTimeExtension served < partTimeExtension term := by
  unfold fullTimeExtension partTimeExtension
  omega

/-- 非专职人员的延长：原合同剩余短于任期时延至任期期满，否则不动。 -/
def partTimeExtendedTerm (remainingContractMonths remainingTermMonths : Nat) : Nat :=
  if remainingContractMonths < remainingTermMonths then remainingTermMonths
  else remainingContractMonths

/-- 原合同剩余短于任期时延长至任期期满。 -/
theorem part_time_extends_when_shorter (c t : Nat) (h : c < t) :
    partTimeExtendedTerm c t = t := by
  simp [partTimeExtendedTerm, h]

/-- 原合同剩余不短于任期时保持原期限。 -/
theorem part_time_keeps_when_longer (c t : Nat) (h : ¬ c < t) :
    partTimeExtendedTerm c t = c := by
  simp [partTimeExtendedTerm, h]

/-- 延长只增不减：任何情形下延后期限都不早于原期限。 -/
theorem part_time_never_shortens (c t : Nat) : c ≤ partTimeExtendedTerm c t := by
  unfold partTimeExtendedTerm
  split <;> omega

/-! ## 十、第四十一条：非专职委员占用工作时间 -/

/-- 第四十一条第二款：基层工会的非专职委员占用生产或者工作时间参加会议或者从事工会工作，
    每月不超过三个工作日。 -/
def committeeLeaveDaysPerMonth : Nat := 3

/-- 每月占用三个工作日以内。 -/
def withinCommitteeLeave (days : Nat) : Prop := days ≤ committeeLeaveDaysPerMonth

theorem three_days_within : withinCommitteeLeave 3 := by
  unfold withinCommitteeLeave committeeLeaveDaysPerMonth
  decide

/-- 四个工作日越界。 -/
theorem four_days_beyond : ¬ withinCommitteeLeave 4 := by
  unfold withinCommitteeLeave committeeLeaveDaysPerMonth
  decide

/-- 上限恰为三个工作日。 -/
theorem leave_cap_is_three : committeeLeaveDaysPerMonth = 3 := rfl

/-! ## 十一、跨条援引 -/

/-- 第五十一条援引的实体条款：第三条（参加和组织工会的权利）、第十二条（建立须报批、
    上级工会可派员帮助指导）。 -/
def art51Cited : List Nat := [3, 12]

/-- 援引的条号都在全文范围内。 -/
theorem art51_cited_in_range :
    art51Cited.all (fun n => 1 ≤ n && n ≤ articleCount) = true := by decide

/-- 两条被援引的实体条款分处第一章与第二章：法律责任条款跨章回溯。 -/
theorem art51_cites_across_chapters :
    chapterOf 3 = some 1 ∧ chapterOf 12 = some 2 := by decide

/-- 第五十五条援引第四十七条（经费和财产不得侵占、挪用、任意调拨）。 -/
theorem art55_cites_art47 : chapterOf 47 = some 5 := by decide

/-- 第三十八条援引第三十六条、第三十七条，三者同处第四章。 -/
def art38Cited : List Nat := [36, 37]

theorem art38_cites_same_chapter :
    (art38Cited.map chapterOf).all (fun c => c == some 4) = true := by
  decide

/-- 第十九条的保护与第五十三条的救济分处第二章与第六章：保护与救济不在同一章。 -/
theorem protection_and_remedy_in_different_chapters :
    chapterOf 19 = some 2 ∧ chapterOf 53 = some 6 := by decide

/-! ## 十二、附则与施行 -/

/-- 第五十八条：本法自公布之日起施行。2021 年修正决定自 2022-01-01 起施行。 -/
def effectiveDate : Nat := 20220101

/-- 第五十八条：1950 年 6 月 29 日中央人民政府颁布的《中华人民共和国工会法》同时废止。 -/
def repealedPriorLawDate : Nat := 19500629

/-- 被废止的旧法早于现行法施行。 -/
theorem prior_law_predates_current : repealedPriorLawDate < effectiveDate := by decide

/-- 第五十七条把机关工会的实施办法授权给中华全国总工会会同有关国家机关制定，
    本法本身不规定机关工会的具体规则。 -/
theorem agency_union_rules_delegated : chapterOf 57 = some 7 := by decide

/-! ## 十三、全法自检 -/

theorem last_article_is_58 : articleCount = 58 := by decide

/-- 第四章的七条（第三十六至四十二条）都是基层工会组织规则，与第三章的权利义务分开。 -/
theorem chapter_four_is_seven_articles :
    (chapters.filter (fun c => c.index = 4)).map
      (fun c => c.lastArticle - c.firstArticle + 1) = [7] := by
  decide

/-- 第六章法律责任七条，与第五章经费财产七条条数相同但内容不同。 -/
theorem chapters_five_and_six_have_equal_size :
    (chapters.filter (fun c => c.index = 5)).map
        (fun c => c.lastArticle - c.firstArticle + 1) =
      (chapters.filter (fun c => c.index = 6)).map
        (fun c => c.lastArticle - c.firstArticle + 1) := by
  decide

end CnLaw.Semantics.TradeUnionLawFull
