import CnLaw.Kernel.Basic

/-!
# CnLaw.Kernel.Index — 全法典结构一致性与开放纹理统计函数

提供可判定（`Decidable`）的法典级核验函数，供自动生成的 `SkeletonProofs.lean`
通过 `by decide` 在 Lean 4 内核中直接证明。
-/

namespace CnLaw

/-- 检查条文序号是否严格单调递增（无重复、无乱序，且非空）。 -/
def articlesStrictlyIncreasing (secs : List Sec) : Bool :=
  !secs.isEmpty && go secs
where
  go : List Sec → Bool
    | [] => true
    | [_] => true
    | a :: b :: rest => a.articleId.before b.articleId && go (b :: rest)

/-- 检查条文序号是否从 `expectedStart` 起逐条连续（无跳号）。 -/
def articlesContiguousFrom (expected : Nat) : List Sec → Bool
  | [] => true
  | s :: rest => s.articleId == ⟨expected, 0⟩ && go s.articleId rest
where
  go (previous : ArticleId) : List Sec → Bool
    | [] => true
    | s :: rest => previous.followedBy s.articleId && go s.articleId rest

/-- 校验一部法律非空且条文编号既连续又严格递增。 -/
def statuteNumberingOk (st : Statute) : Bool :=
  !st.sections.isEmpty && articlesContiguousFrom st.expectedStartArticle st.sections

/-- 辅助引理：从 `prev` 出发连续且末条为 `last` 的非空条文分段 `xs`，拼接上从 `last` 出发连续的 `ys`，整体仍从 `prev` 连续（支持含增设条号的大部法律分块核验）。 -/
theorem articlesContiguousFrom_go_append {prev last : ArticleId} {xs ys : List Sec}
    (hlast : xs.getLast?.map Sec.articleId = some last)
    (hx : articlesContiguousFrom.go prev xs = true)
    (hy : articlesContiguousFrom.go last ys = true) :
    articlesContiguousFrom.go prev (xs ++ ys) = true := by
  induction xs generalizing prev with
  | nil => simp at hlast
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
      subst hlast
      simp only [List.singleton_append, articlesContiguousFrom.go, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, hy⟩
    | cons x2 tail =>
      rw [List.cons_append, articlesContiguousFrom.go, Bool.and_eq_true]
      rw [articlesContiguousFrom.go, Bool.and_eq_true] at hx
      have hlast' : (x2 :: tail).getLast?.map Sec.articleId = some last := by
        simpa [List.getLast?_cons_cons] using hlast
      exact ⟨hx.1, ih hlast' hx.2⟩

/-- 两个相邻且条号连续的分段列表拼接后仍保持从 `start` 起的连续性（用于大部法律分块核验，兼容增设条号）。 -/
theorem articlesContiguousFrom_append {start : Nat} {last : ArticleId} {xs ys : List Sec}
    (hlast : xs.getLast?.map Sec.articleId = some last)
    (hx : articlesContiguousFrom start xs = true)
    (hy : articlesContiguousFrom.go last ys = true) :
    articlesContiguousFrom start (xs ++ ys) = true := by
  cases xs with
  | nil => simp at hlast
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at hlast
      subst hlast
      simp only [List.singleton_append, articlesContiguousFrom, Bool.and_eq_true] at hx ⊢
      exact ⟨hx.1, hy⟩
    | cons x2 tail =>
      simp only [List.cons_append, articlesContiguousFrom, Bool.and_eq_true] at hx ⊢
      have hlast' : (x2 :: tail).getLast?.map Sec.articleId = some last := by
        simpa [List.getLast?_cons_cons] using hlast
      exact ⟨hx.1, articlesContiguousFrom_go_append hlast' hx.2 hy⟩

private theorem articlesStrictlyIncreasing_go_of_go (prev : ArticleId) (secs : List Sec)
    (h : articlesContiguousFrom.go prev secs = true) :
    articlesStrictlyIncreasing.go secs = true := by
  induction secs generalizing prev with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [articlesContiguousFrom.go, Bool.and_eq_true] at h
      simp only [articlesStrictlyIncreasing.go, Bool.and_eq_true]
      refine ⟨ArticleId.followedBy_before h.2.1, ?_⟩
      exact ih a.articleId (by simp [articlesContiguousFrom.go, h.2.1, h.2.2])

private theorem articlesStrictlyIncreasing_go_of_contiguous (expected : Nat) (secs : List Sec)
    (h : articlesContiguousFrom expected secs = true) :
    articlesStrictlyIncreasing.go secs = true := by
  cases secs with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      simp only [articlesContiguousFrom, articlesContiguousFrom.go, Bool.and_eq_true] at h
      simp only [articlesStrictlyIncreasing.go, Bool.and_eq_true]
      refine ⟨ArticleId.followedBy_before h.2.1, ?_⟩
      exact articlesStrictlyIncreasing_go_of_go a.articleId (b :: tail)
        (by simp [articlesContiguousFrom.go, h.2.1, h.2.2])

/-- 只要一部法律通过编号连续性校验（`statuteNumberingOk`），其条文序号必然严格递增。 -/
theorem articlesStrictlyIncreasing_of_numbering_ok (st : Statute) (secs : List Sec)
    (hsecs : st.sections = secs) (h : statuteNumberingOk st = true) :
    articlesStrictlyIncreasing secs = true := by
  subst hsecs
  unfold statuteNumberingOk at h
  unfold articlesStrictlyIncreasing
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨h.1, articlesStrictlyIncreasing_go_of_contiguous st.expectedStartArticle st.sections h.2⟩

/-- 批量校验交叉引用列表中每一条引用均指向真实且现行有效的条/款。 -/
def allRefsOk (refs : List Ref) : Bool :=
  refs.all Ref.ok

theorem allRefsOk_sound {refs : List Ref} (h : allRefsOk refs = true) :
    ∀ r ∈ refs, r.site.sec.live r.site.path = true ∧ r.target.sec.live r.target.path = true := by
  intro r hr
  unfold allRefsOk at h
  rw [List.all_eq_true] at h
  exact Ref.ok_sound (h r hr)

/-- 两个已通过引用校验的列表拼接后仍整体通过（用于分块核验，避免单块递归深度膨胀）。 -/
theorem allRefsOk_append {xs ys : List Ref}
    (hx : allRefsOk xs = true) (hy : allRefsOk ys = true) :
    allRefsOk (xs ++ ys) = true := by
  unfold allRefsOk at hx hy ⊢
  simp [List.all_append, hx, hy]

/-- 核对配套文本和主法在语料目录中的层序，供已有骨架审计使用。 -/
def hierarchyConsistent (upper lower : Statute) : Bool :=
  upper.level.outranks lower.level

/-- 统计一部法律中带有“开放纹理”（需要人类价值判断/裁量）标记的条文数。 -/
def countOpenTextureSections (secs : List Sec) : Nat :=
  (secs.filter (fun s => !s.openTexture.isEmpty)).length

/-- 统一查询键。既有 Sec 沿用基本号与增设号，点后数字串保留前导零。 -/
inductive ArticleKey where
  | numbered (id : ArticleId)
  | dotted (part : Nat) (digits : String)
  deriving DecidableEq, Repr

def Sec.articleKey (s : Sec) : ArticleKey := .numbered s.articleId

/-- 一个版本、一个区段。核对清单独立于解析结果，缺证或顺序不符时不推断前驱。 -/
structure ArticleSpan where
  corpus : String
  scope : String
  rows : List (ArticleKey × Status)

namespace ArticleSpan

def status? (span : ArticleSpan) (key : ArticleKey) : Option Status :=
  span.rows.lookup key

/-- 默认查询结构前驱。仅正文检索可显式跳过非有效位置。 -/
def previous? (span : ArticleSpan) (evidence : Option (String × String × List ArticleKey))
    (key : ArticleKey) (liveOnly : Bool := false) : Option ArticleKey :=
  let keys := span.rows.map Prod.fst
  if span.corpus.isEmpty || span.scope.isEmpty || !decide keys.Nodup ||
      evidence != some (span.corpus, span.scope, keys) then none
  else go none span.rows
where
  go (prev : Option ArticleKey) : List (ArticleKey × Status) → Option ArticleKey
    | [] => none
    | (k, status) :: rest =>
      if k == key then prev
      else go (if liveOnly && status != .inForce then prev else some k) rest

-- 即使条号恰好连续，也不能从无证据推出任何前驱。
example (span : ArticleSpan) (key : ArticleKey) (liveOnly : Bool) :
    span.previous? none key liveOnly = none := by
  simp [previous?]

end ArticleSpan

end CnLaw
