import CnLaw.Semantics.CivilCommercial.Succession.WillFormalityRequirements

/-!
# 打印遗嘱的逐页签名与见证人身份

《民法典》第 1136、1140 条（`corpus/civil_code_succession.md`）与继承编解释（一）
第 24 条（`corpus/civil_code_succession_interp1.md`），均自 2021 年 1 月 1 日施行。
假定已经确定适用上述规则，身份、在场见证、签名真实性及利害关系事实均由外部核定。
只检验至少两名不同的合格在场者逐页签名等必要条件。额外人员漏签的法律后果、
公历日期是否合法及遗嘱最终效力均不在此判定。
-/

namespace CnLaw.Semantics.PrintedWillWitnesses

open WillFormalityRequirements

/-- 每名在场见证候选人一条记录。三种关系的相对方均为继承人或受遗赠人。 -/
structure Witness where
  id : Nat
  base : WitnessCandidate
  creditor : Bool := false
  debtor : Bool := false
  businessPartner : Bool := false
  deriving Repr, DecidableEq

/-- 第 24 条列举的关系补入第 1140 条第三项，仍保留已经认定的其他利害关系。 -/
def Witness.assessed (w : Witness) : WitnessCandidate :=
  { w.base with hasInterestWithHeirOrLegatee :=
      w.base.hasInterestWithHeirOrLegatee || w.creditor || w.debtor || w.businessPartner }

theorem qualified_iff (w : Witness) :
    isQualifiedWitness w.assessed = true ↔
      isQualifiedWitness w.base = true ∧ w.creditor = false ∧ w.debtor = false ∧
        w.businessPartner = false := by
  simp [Witness.assessed, isQualifiedWitness, and_assoc]

/-- 签名表含遗嘱人和其他签名人的身份编号，同一编号跨页指同一人。 -/
structure Page where
  signers : List Nat
  date : WillDate
  deriving Repr, DecidableEq

structure Document where
  testator : Nat
  present : List Witness
  pages : List Page
  deriving Repr, DecidableEq

/-- 从在场名单出发，只检查签名是否存在，未在场者和重复签名均不能增加人数。 -/
private def eligibleIds (d : Document) : List Nat :=
  (d.present.filter (isQualifiedWitness ∘ Witness.assessed)).map Witness.id

private def commonIds (d : Document) : List Nat :=
  (eligibleIds d).filter fun id => d.pages.all fun p => p.signers.contains id

/-- 名单身份重复或混入遗嘱人时返回 none，要求核清输入。其余输入返回必要条件是否满足。 -/
def check (d : Document) : Option Bool :=
  let ids := d.present.map Witness.id
  if ids.Nodup ∧ d.testator ∉ ids then
    some (!d.pages.isEmpty &&
      d.pages.all (fun p => p.signers.contains d.testator && hasCompleteYMD p.date) &&
      decide (2 ≤ (commonIds d).length))
  else none

theorem check_none_iff (d : Document) :
    check d = none ↔ ¬ (d.present.map Witness.id).Nodup ∨ d.testator ∈ d.present.map Witness.id := by
  by_cases h : (d.present.map Witness.id).Nodup <;> simp [check, h]

private theorem pass_counts_iff (d : Document) :
    check d = some true ↔
      ((d.present.map Witness.id).Nodup ∧ d.testator ∉ d.present.map Witness.id) ∧
      (d.pages ≠ [] ∧ ∀ p ∈ d.pages, d.testator ∈ p.signers ∧ hasCompleteYMD p.date = true) ∧
      2 ≤ (commonIds d).length := by
  simp [check, and_assoc]

private theorem distinct_pair {ids : List Nat} (h : ids.Nodup) :
    2 ≤ ids.length ↔ ∃ a ∈ ids, ∃ b ∈ ids, a ≠ b := by
  match ids with
  | [] => simp
  | [_] => simp
  | a :: b :: rest =>
    have hab : a ≠ b := fun e => (List.nodup_cons.mp h).1 (by simp [e])
    exact ⟨fun _ => ⟨a, by simp, b, by simp, hab⟩, fun _ => by simp⟩

/-- 同一合格在场人的身份须在每一页出现。 -/
def witnessedEveryPage (d : Document) (id : Nat) : Prop :=
  (∃ w ∈ d.present, isQualifiedWitness w.assessed = true ∧ w.id = id) ∧
  ∀ p ∈ d.pages, id ∈ p.signers

private theorem mem_common (d : Document) (id : Nat) :
    id ∈ commonIds d ↔ witnessedEveryPage d id := by
  simp [commonIds, eligibleIds, witnessedEveryPage, and_assoc]

/-- 第 1136 条量词顺序：存在两个不同的人，各自签遍全篇。 -/
theorem check_iff (d : Document) :
    check d = some true ↔
      ((d.present.map Witness.id).Nodup ∧ d.testator ∉ d.present.map Witness.id) ∧
      (d.pages ≠ [] ∧ ∀ p ∈ d.pages, d.testator ∈ p.signers ∧ hasCompleteYMD p.date = true) ∧
      ∃ a b, a ≠ b ∧ witnessedEveryPage d a ∧ witnessedEveryPage d b := by
  rw [pass_counts_iff]
  refine and_congr_right fun h => and_congr_right fun _ => ?_
  have unique : (commonIds d).Nodup :=
    (h.1.sublist (List.filter_sublist.map Witness.id)).sublist List.filter_sublist
  rw [distinct_pair unique]
  simp only [mem_common]
  exact ⟨fun ⟨a, ha, b, hb, ne⟩ => ⟨a, b, ne, ha, hb⟩,
    fun ⟨a, b, ne, ha, hb⟩ => ⟨a, ha, b, hb, ne⟩⟩

/-- 对照原接口。将身份记录投影成各页独立的合格签名人数，投影本身不校验名单。 -/
def toCounts (d : Document) : WillForm :=
  .printed (d.present.map Witness.assessed) (d.pages.map fun p =>
    ⟨p.signers.contains d.testator, ((eligibleIds d).filter p.signers.contains).length, p.date⟩)

/-- 逐页共同签名者是每一页合格签名者的子集，故新检查通过必能通过原人数检查。 -/
theorem implies_counts (d : Document) (h : check d = some true) :
    isFormallyValidWill (toCounts d) = true := by
  obtain ⟨_, ⟨hne, page⟩, htwo⟩ := (pass_counts_iff d).mp h
  have total : 2 ≤ countQualifiedWitnesses (d.present.map Witness.assessed) := by
    rw [countQualifiedWitnesses, List.filter_map, List.length_map]
    have enough := Nat.le_trans htwo (List.length_filter_le _ (eligibleIds d))
    simpa only [eligibleIds, List.length_map] using enough
  simp only [toCounts, isFormallyValidWill, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_map]
  refine ⟨⟨total, by simpa using hne⟩, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have allSigned : (commonIds d).filter p.signers.contains = commonIds d := by
    apply List.filter_eq_self.mpr
    intro id hid
    exact List.contains_iff_mem.mpr (((mem_common d id).mp hid).2 p hp)
  have sub : (commonIds d).Sublist ((eligibleIds d).filter p.signers.contains) := by
    rw [← allSigned]
    exact List.filter_sublist.filter _
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨List.contains_iff_mem.mpr (page p hp).1, decide_eq_true (Nat.le_trans htwo sub.length_le)⟩,
    (page p hp).2⟩

/-- 无论见证人如何签名，任一页缺遗嘱人签名或日期要素都不能通过。 -/
theorem incomplete_page (d : Document) (p : Page) (hp : p ∈ d.pages)
    (missing : d.testator ∉ p.signers ∨ hasCompleteYMD p.date = false) :
    check d ≠ some true := by
  intro h
  obtain ⟨signed, dated⟩ := ((check_iff d).mp h).2.1.2 p hp
  rcases missing with absent | undated
  · exact absent signed
  · simp [dated] at undated

/-- 名单无冲突时，空页集不能靠全称命题空真通过。 -/
theorem empty_pages (d : Document) (hu : (d.present.map Witness.id).Nodup)
    (ht : d.testator ∉ d.present.map Witness.id) :
    check { d with pages := [] } = some false := by
  simp [check, hu, ht]

/-! ### 反例与回归。0 表示遗嘱人，1–4 依次表示甲、乙、丙、丁。 -/

private def witness (id : Nat) : Witness := { id, base := ⟨false, false, false⟩ }

private def page (ids : List Nat) : Page := ⟨ids, ⟨some 2026, some 12, some 12⟩⟩

/-- 两页签名对照，遗嘱人已签，甲乙丙在场，第一页为甲乙。 -/
def twoPages (second : List Nat) : Document :=
  ⟨0, [witness 1, witness 2, witness 3], [page [0, 1, 2], page (0 :: second)]⟩

/-- 两份输入投影完全相同，换序不影响通过，换人后只有甲签遍全篇。 -/
theorem same_counts_different_signers :
    toCounts (twoPages [2, 1]) = toCounts (twoPages [1, 3]) ∧
    isFormallyValidWill (toCounts (twoPages [1, 3])) = true ∧
    check (twoPages [2, 1]) = some true ∧ check (twoPages [1, 3]) = some false := by
  decide

/-- 任取两页都有两名共同签名者，三页合看却仅剩甲。 -/
theorem pairwise_is_not_global :
    let d : Document := ⟨0, [1, 2, 3, 4].map witness, []⟩
    let a := page [0, 1, 2, 3]
    let b := page [0, 1, 2, 4]
    let c := page [0, 1, 3, 4]
    check { d with pages := [a, b] } = some true ∧
    check { d with pages := [b, c] } = some true ∧
    check { d with pages := [a, c] } = some true ∧
    check { d with pages := [a, b, c] } = some false := by
  decide

/-- 重签、未在场者、利害关系与名单冲突分别核验。 -/
theorem identity_boundaries :
    let d := twoPages [1, 2]
    let creditor := { witness 2 with creditor := true }
    check (twoPages [1, 1]) = some false ∧
    check (twoPages [2, 1, 1]) = some true ∧
    check { d with pages := [page [0, 1, 4], page [0, 1, 4]] } = some false ∧
    check { d with present := [witness 1, creditor, witness 3] } = some false ∧
    check { d with present := creditor :: d.present } = none ∧
    check { d with present := witness 0 :: d.present } = none := by
  decide

/-- 同样的逐页人数，调换顺序与替换见证人产生不同结果。 -/
def demoOutput : IO Unit := do
  IO.println s!"    - 打印遗嘱，第一页甲乙，第二页乙甲 {repr (check (twoPages [2, 1]))}，第二页甲丙 {repr (check (twoPages [1, 3]))}"

end CnLaw.Semantics.PrintedWillWitnesses
