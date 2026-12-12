import CnLaw.Kernel.Basic

/-!
# CnLaw.Kernel.Norm — 霍菲尔德规范语义层（Hohfeldian Normative Layer）

对标 `lexifina/lean-us-law` 的 `UsLaw/Kernel/Norm.lean`：
将法律条文抽象为“行为主体 × 规范类型 × 行为内容 × 前提条件 × 但书例外 × 数量标准 × 原文引证”。
`Coverage` 分别检查记录和引用的位置、目标的位置覆盖，以及目标的已读标记覆盖。
-/

namespace CnLaw

/-- 法律规范的霍菲尔德基本模态。 -/
inductive NKind where
  | duty          -- 应当/必须（义务）
  | prohibition   -- 不得/禁止（禁令）
  | permission    -- 可以（允许/裁量）
  | power         -- 有权/授权（权力）
  | right         -- 享有权利（权利）
  | exemption     -- 免除/不适用（豁免）
  | definition    -- 界定（定义性规范）
  | penalty       -- 法律责任/罚则
  | effect        -- 法律效力（无效/效力待定/推定）
  | procedure     -- 程序与期限
  | purpose       -- 立法目的与原则
  | other         -- 其他规范
  deriving DecidableEq, Repr, Inhabited

/-- 一条精确锚定到法条原文的规范命题。 -/
structure Norm where
  kind : NKind
  who : String
  what : String
  cond : List String := []
  exc : List String := []
  when : String := ""
  amt : String := ""
  scope : String := ""
  refs : List Loc := []
  quote : String
  deriving DecidableEq, Repr, Inhabited

/-- 单款文本与其承载的规范列表。 -/
structure Item where
  loc : Loc
  rules : List Norm
  read : Bool := true
  deriving DecidableEq, Repr, Inhabited

def subseq : List (Option Nat) → List (Option Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then subseq as bs else subseq (a :: as) bs

/-- 一条法律条文的规范覆盖率账本。 -/
structure Coverage where
  sec : Sec
  items : List Item
  worded : List (Option Nat)
  deriving DecidableEq, Repr, Inhabited

/-- 检查所有记录的条文 ID、位置及规则引用，不检查已读标记。 -/
def Coverage.ok (c : Coverage) : Bool :=
  c.items.all (fun it =>
    it.loc.sec.id == c.sec.id && it.loc.valid && it.rules.all (fun n => n.refs.all Loc.valid))

/-- 只按索引顺序检查目标位置是否齐全，未读占位也计入。 -/
def Coverage.complete (c : Coverage) : Bool :=
  subseq c.worded (c.items.map (fun it => it.loc.idx))

/-- 只按已读记录匹配目标。所有记录（包括未读占位）须通过 ok 且来自账本的同一条文快照。 -/
def Coverage.readComplete (c : Coverage) : Bool :=
  c.ok && c.items.all (fun it => decide (it.loc.sec = c.sec)) &&
    subseq c.worded ((c.items.filter Item.read).map (fun it => it.loc.idx))

private theorem subseq_iff_sublist (xs ys : List (Option Nat)) :
    subseq xs ys = true ↔ xs.Sublist ys := by
  induction ys generalizing xs with
  | nil => cases xs <;> simp [subseq]
  | cons y ys ih =>
    cases xs with
    | nil => simp [subseq]
    | cons x xs =>
      by_cases h : x = y
      · subst x
        simp [subseq, ih]
      · rw [List.sublist_cons_iff]
        simp [subseq, h, ih]

/-- 已读记录按清单顺序逐次匹配，重复目标各占用一条记录，允许跳过多余记录。 -/
theorem Coverage.readComplete_iff (c : Coverage) :
    c.readComplete = true ↔ c.ok = true ∧ (∀ it ∈ c.items, it.loc.sec = c.sec) ∧
      c.worded.Sublist ((c.items.filter Item.read).map (fun it => it.loc.idx)) := by
  simp [readComplete, List.all_eq_true, subseq_iff_sublist, and_assoc]

theorem Coverage.complete_of_readComplete {c : Coverage} (h : c.readComplete = true) :
    c.complete = true := by
  apply (subseq_iff_sublist _ _).mpr
  exact ((c.readComplete_iff.mp h).2.2).trans (List.filter_sublist.map _)

/-- 每个目标都有同一条文中的有效已读记录，不要求该记录抽出了规则。 -/
theorem Coverage.exists_read_of_readComplete {c : Coverage} (h : c.readComplete = true)
    {idx : Option Nat} (hi : idx ∈ c.worded) :
    ∃ it ∈ c.items, it.loc.sec = c.sec ∧ it.loc.valid = true ∧ it.read = true ∧ it.loc.idx = idx := by
  obtain ⟨hok, hsec, hsub⟩ := c.readComplete_iff.mp h
  obtain ⟨it, hit, eq⟩ := List.mem_map.mp (hsub.subset hi)
  obtain ⟨mem, hr⟩ := List.mem_filter.mp hit
  have valid := List.all_eq_true.mp hok it mem
  simp only [Bool.and_eq_true] at valid
  exact ⟨it, mem, hsec it mem, valid.1.2, hr, eq⟩

theorem Coverage.readComplete_nil (s : Sec) (items : List Item) :
    (Coverage.mk s items []).readComplete = true ↔
      (Coverage.mk s items []).ok = true ∧ ∀ it ∈ items, it.loc.sec = s := by
  simp [readComplete_iff]

/-- 合成两款账本。显式标注已读的空规则记录可以覆盖，未读占位不能补足目标。 -/
theorem Coverage.readComplete_examples :
    let s : Sec := { id := "test-1", lawId := "test", articleNo := 1, status := .inForce,
                     subs := [("1", .inForce), ("2", .inForce)] }
    let a : Item := ⟨⟨s, "1", some 0⟩, [], true⟩
    let b : Item := ⟨⟨s, "2", some 1⟩, [], true⟩
    let unread := { b with read := false }
    let ledger := fun items => Coverage.mk s items [some 0, some 1]
    let twice := fun items => Coverage.mk s items [some 1, some 1]
    let invalid : Loc := ⟨s, "1", some 1⟩
    let badRef : Norm := { kind := .other, who := "", what := "", quote := "", refs := [invalid] }
    (ledger [a, unread]).ok = true ∧ (ledger [a, unread]).complete = true ∧
    (ledger [a, unread]).readComplete = false ∧
    (ledger [a, b]).readComplete = true ∧
    (ledger [a]).readComplete = false ∧
    (ledger [b, a]).readComplete = false ∧
    (ledger [a, unread, b]).readComplete = true ∧
    (twice [b, unread]).readComplete = false ∧ (twice [b, b]).readComplete = true ∧
    (ledger [a, { b with loc := ⟨{ s with id := "test-2" }, "2", some 1⟩ }]).readComplete = false ∧
    (ledger [a, { b with loc := ⟨{ s with lineNo := 2 }, "2", some 1⟩ }]).readComplete = false ∧
    (ledger [a, { b with loc := invalid }]).readComplete = false ∧
    (ledger [a, b, { unread with rules := [badRef] }]).readComplete = false ∧
    (Coverage.mk s [] []).readComplete = true ∧
    (Coverage.mk s [{ unread with loc := invalid }] []).readComplete = false ∧
    (Coverage.mk s [⟨⟨s, "", none⟩, [], true⟩] [none]).readComplete = true := by
  decide

end CnLaw
