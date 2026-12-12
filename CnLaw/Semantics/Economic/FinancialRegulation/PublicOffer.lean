import Init

/-!
《证券法》（2019 年修订，2020-03-01 施行）第 9 条。
累计范围与去重由外部核定。待核员工可能全部、部分或均不适用法定排除。
发行方式检查不反过来替代公开发行的法定分类。
-/
namespace CnLaw.Semantics.PublicOffer

inductive Status where
  | publicIssue | nonPublic | review | inconsistent
  deriving DecidableEq

/-- 第 2 款第 2 项。excluded 为确定适用依法实施员工持股计划排除的人数。
pending 为另行待核的人数。两组不重叠，均已计入 total。 -/
def byCount (total excluded pending : Nat) : Status :=
  if total = 0 ∨ total < excluded + pending then .inconsistent
  else if total - excluded - pending > 200 then .publicIssue
  else if total - excluded ≤ 200 then .nonPublic
  else .review

theorem inconsistent_iff (t e u : Nat) :
    byCount t e u = .inconsistent ↔ t = 0 ∨ t < e + u := by
  unfold byCount
  (repeat' split) <;> simp <;> omega

/-- 对待核人员中任何最终排除人数，都超过二百人才可直接据人数认定公开。 -/
theorem all_above_iff (t e u : Nat) :
    byCount t e u = .publicIssue ↔
      0 < t ∧ e + u ≤ t ∧ ∀ k, k ≤ u → 200 < t - e - k := by
  constructor
  · intro h
    unfold byCount at h
    split at h
    · contradiction
    split at h
    · exact ⟨by omega, by omega, fun k hk => by omega⟩
    split at h <;> contradiction
  · rintro ⟨ht, hu, all⟩
    have lo := all u (Nat.le_refl _)
    simp [byCount, lo, Nat.ne_of_gt ht, Nat.not_lt.mpr hu]

theorem all_at_most_iff (t e u : Nat) :
    byCount t e u = .nonPublic ↔
      0 < t ∧ e + u ≤ t ∧ ∀ k, k ≤ u → t - e - k ≤ 200 := by
  constructor
  · intro h
    unfold byCount at h
    split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · exact ⟨by omega, by omega, fun k hk => by omega⟩
    contradiction
  · rintro ⟨ht, hu, all⟩
    have hi := all 0 (Nat.zero_le _)
    unfold byCount
    (repeat' split) <;> first | rfl | omega

theorem review_iff (t e u : Nat) :
    byCount t e u = .review ↔
      e + u ≤ t ∧ t - e - u ≤ 200 ∧ 200 < t - e := by
  unfold byCount
  (repeat' split) <;> simp <;> omega

/-- 待核时至少存在两种会改变结论的补证结果。 -/
theorem review_witnesses (t e u : Nat) (h : byCount t e u = .review) :
    byCount t e 0 = .publicIssue ∧ byCount t (e + u) 0 = .nonPublic := by
  rw [review_iff] at h
  unfold byCount
  constructor <;> (repeat' split) <;> first | rfl | omega

theorem employee_boundary (e : Nat) :
    byCount (e + 201) e 0 = .publicIssue ∧
    byCount (e + 201) e 1 = .review ∧
    byCount (e + 201) (e + 1) 0 = .nonPublic := by
  unfold byCount
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> first | rfl | omega

inductive Audience where
  | unspecified
  | specific (total excluded pending : Nat)
  | unverified

/-- 第 2 款第 1、3 项。other 指法律、行政法规规定的其他公开发行情形。
人数矛盾先退回核对，其余情况中任一独立依据确立即可认定公开。 -/
def classify (a : Audience) (other : Option Bool) : Status :=
  let base := match a with
    | .unspecified => Status.publicIssue
    | .specific t e u => byCount t e u
    | .unverified => Status.review
  match base, other with
  | .inconsistent, _ => .inconsistent
  | .publicIssue, _ | _, some true => .publicIssue
  | .nonPublic, some false => .nonPublic
  | _, _ => .review

theorem unspecified_public (o : Option Bool) :
    classify .unspecified o = .publicIssue := by
  cases o <;> rfl

theorem specific_without_other (t e u : Nat) :
    classify (.specific t e u) (some false) = byCount t e u := by
  simp only [classify]
  cases byCount t e u <;> rfl

theorem invalid_count (t e u : Nat) (o : Option Bool) (h : t = 0 ∨ t < e + u) :
    classify (.specific t e u) o = .inconsistent := by
  simp only [classify, (inconsistent_iff t e u).mpr h]

theorem audience_unknown (o : Option Bool) :
    classify .unverified o = if o = some true then .publicIssue else .review := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

theorem other_public (t e u : Nat) (ht : 0 < t) (hu : e + u ≤ t) :
    classify (.specific t e u) (some true) = .publicIssue := by
  have h : byCount t e u ≠ .inconsistent := by rw [Ne, inconsistent_iff]; omega
  simp only [classify]
  cases hs : byCount t e u <;> simp_all

theorem nonpublic_iff (a : Audience) (o : Option Bool) :
    classify a o = .nonPublic ↔ o = some false ∧
      ∃ t e u, a = .specific t e u ∧ byCount t e u = .nonPublic := by
  cases a with
  | unspecified => simp [unspecified_public]
  | unverified => cases o with
    | none => simp [classify]
    | some b => cases b <;> simp [classify]
  | specific t e u =>
    simp only [classify]
    cases hs : byCount t e u <;> cases o with
    | none => simp
    | some b => cases b <;> simp <;> grind

/-- 限已核实注册制度适用范围和实施阶段。分别列示第 1 款条件、注册与第 3 款
发行方式的风险。无提示仅表示没有命中这些检查项。 -/
structure Checks where
  conditionsMissing : Bool
  registrationMissing : Bool
  methodBarred : Bool
  deriving DecidableEq

def check (s : Status) (conditionsMet registered ads solicitation disguised : Bool) :
    Option Checks :=
  match s with
  | .publicIssue => some ⟨!conditionsMet, !registered, false⟩
  | .nonPublic => some ⟨false, false, ads || solicitation || disguised⟩
  | _ => none

theorem no_result_iff (s : Status) (c r a p d : Bool) :
    check s c r a p d = none ↔ s = .review ∨ s = .inconsistent := by
  cases s <;> simp [check]

theorem registration_required (c r a p d : Bool) :
    (check .publicIssue c r a p d).map Checks.registrationMissing = some true ↔
      r = false := by
  simp [check]

theorem public_conditions (c r a p d : Bool) :
    check .publicIssue c r a p d = some ⟨false, false, false⟩ ↔
      c = true ∧ r = true := by
  simp [check]

theorem nonpublic_ban (c r a p d : Bool) :
    check .nonPublic c r a p d = some ⟨false, false, true⟩ ↔
      a = true ∨ p = true ∨ d = true := by
  simp [check, or_assoc]

def demoOutput : IO Unit := do
  let showCount := fun e u =>
    match classify (.specific 201 e u) (some false) with
    | .publicIssue => "公开"
    | .nonPublic => "非公开"
    | .review => "待核"
    | .inconsistent => "人数矛盾"
  let withAds := check (classify (.specific 201 1 0) (some false)) true false true false false
  IO.println s!"特定对象累计 201 人，员工排除 0 人、待核 1 人、排除 1 人：{showCount 0 0} / {showCount 0 1} / {showCount 1 0}"
  IO.println s!"最后一种情况下广告是否被禁止？{withAds.map Checks.methodBarred}"

end CnLaw.Semantics.PublicOffer
