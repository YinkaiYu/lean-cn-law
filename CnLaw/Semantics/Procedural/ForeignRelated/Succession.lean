import Init

/-!
《中华人民共和国涉外民事关系法律适用法》（2011-04-01 施行）第 19、20、31–35 条。
以每一项已定性的涉外民事关系、每一项财产分别选取连接点。
Law 表示已核定的法域，连接点尚待取证与法律规定的“不明”分开处理。
-/

namespace CnLaw.Semantics.ForeignSuccession

variable {Law : Type}

inductive Residence (Law : Type) where
  | established (habitual : Law)
  | unclear (current : Option Law)
  | pending
  deriving Repr

inductive Citizenship (Law : Type) where
  | single (country : Law)
  | multipleWithHabitual
  | multipleWithoutHabitual (closest : Option Law)
  | statelessOrUnclear
  | pending
  deriving Repr

/-- 同一人、同一时点的事实。多重国籍中有经常居所的国籍国已由外部核实。 -/
structure Personal (Law : Type) where
  home : Residence Law
  citizenship : Citizenship Law
  deriving Repr

def residenceLaw : Residence Law → Option Law
  | .established l => some l
  | .unclear current => current
  | .pending => none

def nationalLaw (p : Personal Law) : Option Law :=
  match p.citizenship with
  | .single country => some country
  | .multipleWithHabitual =>
    match p.home with
    | .established habitual => some habitual
    | _ => none
  | .multipleWithoutHabitual closest => closest
  | .statelessOrUnclear => residenceLaw p.home
  | .pending => none

theorem residence_missing (home : Residence Law) :
    residenceLaw home = none ↔ home = .pending ∨ home = .unclear none := by
  cases home <;> simp [residenceLaw]

/-- 不能以现在居所代替在某国籍国确有经常居所这一事实。 -/
theorem multiple_iff (home : Residence Law) (l : Law) :
    nationalLaw ⟨home, .multipleWithHabitual⟩ = some l ↔ home = .established l := by
  cases home <;> simp [nationalLaw]

theorem fallbacks (current closest : Option Law) :
    nationalLaw ⟨.unclear current, .statelessOrUnclear⟩ = current ∧
    nationalLaw ⟨.unclear current, .multipleWithHabitual⟩ = none ∧
    nationalLaw ⟨.unclear current, .multipleWithoutHabitual closest⟩ = closest ∧
    nationalLaw ⟨.pending, .statelessOrUnclear⟩ = (none : Option Law) := by
  exact ⟨rfl, rfl, rfl, rfl⟩

inductive Kind where
  | movable | immovable
  deriving Repr

structure Asset (Law : Type) where
  kind : Option Kind
  situs : Option Law
  situsAtDeath : Option Law
  deriving Repr

inductive Issue where
  | intestacy | administration | heirlessAttribution
  deriving Repr

/-- 第 31、34、35 条。无人继承已核定才可查询最后一项。 -/
def selectLaw (homeAtDeath : Residence Law) (a : Asset Law) : Issue → Option Law
  | .intestacy => match a.kind with
    | some .movable => residenceLaw homeAtDeath
    | some .immovable => a.situs
    | none => none
  | .administration => a.situs
  | .heirlessAttribution => a.situsAtDeath

theorem intestacy_iff (h : Residence Law) (a : Asset Law) (l : Law) :
    selectLaw h a .intestacy = some l ↔
      (a.kind = some .movable ∧ residenceLaw h = some l) ∨
      (a.kind = some .immovable ∧ a.situs = some l) := by
  rcases a with ⟨_ | (_ | _), _, _⟩ <;> simp [selectLaw]

theorem intestacy_missing (h : Residence Law) (a : Asset Law) :
    selectLaw h a .intestacy = none ↔ a.kind = none ∨
      (a.kind = some .movable ∧ residenceLaw h = none) ∨
      (a.kind = some .immovable ∧ a.situs = none) := by
  rcases a with ⟨_ | (_ | _), _, _⟩ <;> simp [selectLaw]

theorem situs_rules (h : Residence Law) (a : Asset Law) :
    selectLaw h a .administration = a.situs ∧
    selectLaw h a .heirlessAttribution = a.situsAtDeath := ⟨rfl, rfl⟩

/-- 一项动产的三个问题不能合并为同一个所在地查询。 -/
theorem distinct_situs (home here there : Law) (hh : home ≠ here)
    (ht : home ≠ there) (hd : here ≠ there) :
    let a : Asset Law := ⟨some .movable, some here, some there⟩
    let f := selectLaw (.established home) a
    f .intestacy ≠ f .administration ∧ f .intestacy ≠ f .heirlessAttribution ∧
      f .administration ≠ f .heirlessAttribution := by
  simp [selectLaw, residenceLaw, hh, ht, hd]

/-- 一批已分别定性的争点，保留未决项的位置。 -/
def batch (h : Residence Law) (qs : List (Asset Law × Issue)) : List (Option Law) :=
  qs.map fun (a, i) => selectLaw h a i

theorem batch_split (h : Residence Law) (left right : List (Asset Law × Issue)) :
    batch h (left ++ right) = batch h left ++ batch h right ∧
    (batch h left).length = left.length := by simp [batch]

theorem batch_missing_iff (h : Residence Law) (qs : List (Asset Law × Issue)) :
    none ∈ batch h qs ↔ ∃ a i, (a, i) ∈ qs ∧ selectLaw h a i = none := by
  simp [batch]

structure Will (Law : Type) where
  atMaking : Personal Law
  atDeath : Personal Law
  placeOfAct : Option Law
  deriving Repr

/-- 第 33 条。顺序仅供追溯，不设优先顺序，不把多个候选解释为须同时满足。 -/
def effectLinks (w : Will Law) : List (Option Law) :=
  [residenceLaw w.atMaking.home, nationalLaw w.atMaking,
   residenceLaw w.atDeath.home, nationalLaw w.atDeath]

/-- 第 32 条另有遗嘱行为地法。 -/
def formLinks (w : Will Law) : List (Option Law) := w.placeOfAct :: effectLinks w

theorem effect_iff (w : Will Law) (l : Law) :
    some l ∈ effectLinks w ↔
      residenceLaw w.atMaking.home = some l ∨ nationalLaw w.atMaking = some l ∨
      residenceLaw w.atDeath.home = some l ∨ nationalLaw w.atDeath = some l := by
  simp [effectLinks, eq_comm]

theorem form_extra_iff (w : Will Law) (l : Law) :
    some l ∈ formLinks w ∧ some l ∉ effectLinks w ↔
      w.placeOfAct = some l ∧ some l ∉ effectLinks w := by
  simp [formLinks]
  grind

theorem act_irrelevant_to_effect (w : Will Law) (other : Option Law) :
    effectLinks { w with placeOfAct := other } = effectLinks w := rfl

/-- 第 33 条四项均已核定且指向同一法域时才合并，其他情形保留原始连接点。 -/
def uniqueEffect [DecidableEq Law] (w : Will Law) : Option Law :=
  match residenceLaw w.atMaking.home with
  | none => none
  | some l => if (effectLinks w).all (· == some l) then some l else none

theorem unique_iff [DecidableEq Law] (w : Will Law) (l : Law) :
    uniqueEffect w = some l ↔
      residenceLaw w.atMaking.home = some l ∧ nationalLaw w.atMaking = some l ∧
      residenceLaw w.atDeath.home = some l ∧ nationalLaw w.atDeath = some l := by
  unfold uniqueEffect
  cases h : residenceLaw w.atMaking.home with
  | none => simp
  | some k =>
    simp [effectLinks, h]
    grind

theorem unique_missing_iff [DecidableEq Law] (w : Will Law) :
    uniqueEffect w = none ↔
      ∀ l, residenceLaw w.atMaking.home ≠ some l ∨ nationalLaw w.atMaking ≠ some l ∨
        residenceLaw w.atDeath.home ≠ some l ∨ nationalLaw w.atDeath ≠ some l := by
  constructor
  · intro h l
    have bad : uniqueEffect w ≠ some l := by simp [h]
    rw [ne_eq, unique_iff] at bad
    grind
  · intro h
    cases e : uniqueEffect w with
    | none => rfl
    | some l =>
      have good := (unique_iff w l).mp e
      specialize h l
      grind

inductive FormResult where
  | established | needsReview | noMatch
  deriving Repr, DecidableEq

/-- fits 由外部按各法域核定遗嘱方式。未查明的内容不作为否定证据。 -/
def assessForm (w : Will Law) (fits : Law → Option Bool) : FormResult :=
  let checks := (formLinks w).map (fun link => link.bind fits)
  if some true ∈ checks then .established
  else if none ∈ checks then .needsReview
  else .noMatch

theorem established_iff (w : Will Law) (fits : Law → Option Bool) :
    assessForm w fits = .established ↔
      ∃ l, some l ∈ formLinks w ∧ fits l = some true := by
  have witness : some true ∈ (formLinks w).map (fun link => link.bind fits) ↔
      ∃ l, some l ∈ formLinks w ∧ fits l = some true := by
    rw [List.mem_map]
    constructor
    · rintro ⟨_ | l, h, ok⟩
      · contradiction
      · exact ⟨l, h, ok⟩
    · rintro ⟨l, h, ok⟩
      exact ⟨some l, h, ok⟩
  rw [← witness]
  simp only [assessForm]
  split
  · exact iff_of_true rfl (by assumption)
  · split <;> simp_all

theorem review_iff (w : Will Law) (fits : Law → Option Bool) :
    assessForm w fits = .needsReview ↔
      (∀ link ∈ formLinks w, link.bind fits ≠ some true) ∧
      ∃ link ∈ formLinks w, link.bind fits = none := by
  simp only [assessForm, List.mem_map]
  split
  · grind
  · split <;> grind

theorem noMatch_iff (w : Will Law) (fits : Law → Option Bool) :
    assessForm w fits = .noMatch ↔ ∀ link ∈ formLinks w, link.bind fits = some false := by
  simp only [assessForm, List.mem_map]
  split
  · grind
  · split
    · grind
    · refine iff_of_true rfl ?_
      intro link hl
      rcases h : link.bind fits with _ | (_ | _) <;> grind

theorem positive_persists (w : Will Law) (fits more : Law → Option Bool)
    (refines : ∀ l, fits l = some true → more l = some true)
    (h : assessForm w fits = .established) : assessForm w more = .established := by
  obtain ⟨l, hl, ok⟩ := (established_iff w fits).mp h
  exact (established_iff w more).mpr ⟨l, hl, refines l ok⟩

/-- 行为地法认可遗嘱方式而该地不在效力候选内，不能据此把该法加进第 33 条。 -/
theorem place_alone (w : Will Law) (l : Law) (fits : Law → Option Bool)
    (place : w.placeOfAct = some l) (outside : some l ∉ effectLinks w)
    (ok : fits l = some true) :
    assessForm w fits = .established ∧ some l ∉ effectLinks w := by
  exact ⟨(established_iff w fits).mpr ⟨l, (form_extra_iff w l).mpr ⟨place, outside⟩ |>.1, ok⟩,
    outside⟩

/-- 例中 A、B、C 只是三个已核定法域的代号。 -/
private def sample : Will String :=
  ⟨⟨.established "A", .single "A"⟩, ⟨.established "B", .single "A"⟩, some "C"⟩

example : assessForm sample (fun l => some (l == "C")) = .established ∧
    some "C" ∉ effectLinks sample ∧ uniqueEffect sample = none := by decide

example : assessForm sample (fun _ => some false) = .noMatch ∧
    assessForm { sample with placeOfAct := none } (fun _ => some false) =
      .needsReview := by decide

example : uniqueEffect { sample with atDeath := sample.atMaking } = some "A" := by decide

example : batch (.established "A")
    [(⟨some .movable, some "B", some "C"⟩, .intestacy),
     (⟨some .immovable, some "B", some "B"⟩, .intestacy),
     (⟨some .movable, some "B", some "C"⟩, .administration),
     (⟨some .movable, some "B", some "C"⟩, .heirlessAttribution),
     (⟨none, some "B", some "B"⟩, .intestacy)] =
    [some "A", some "B", some "B", some "C", none] := by decide

end CnLaw.Semantics.ForeignSuccession
