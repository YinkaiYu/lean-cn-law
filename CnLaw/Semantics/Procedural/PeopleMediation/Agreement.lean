import Init.Omega

/-!
《人民调解法》（2011 年 1 月 1 日起施行）第 28–32 条。
限经人民调解委员会调解的普通民间纠纷。协议达成的事实、协议书形式完成日、
记录或分存义务与履行或内容争议分别核验。司法确认另见 MediationConfirmation。
-/

namespace CnLaw.Semantics.PeopleMediationAgreement

inductive Mark where
  | signature | seal | fingerprint
  deriving DecidableEq, Repr

/-- One row per actual party. Record the first qualifying act on the agreed
    text as an offset in days from consensus. Zero denotes that same day. -/
structure Party where
  act : Option (Mark × Nat)
  hasCopy : Bool
  deriving DecidableEq, Repr

def Party.delay (p : Party) : Option Nat := p.act.map Prod.snd

/-- Accumulate the latest delay only if every required act is established. -/
def latest : List (Option Nat) → Option Nat
  | [] => some 0
  | none :: _ => none
  | some n :: ns => (latest ns).map (max n)

theorem latest_missing_iff (ds : List (Option Nat)) :
    latest ds = none ↔ none ∈ ds := by
  induction ds with
  | nil => simp [latest]
  | cons x xs ih => cases x <;> simp [latest, ih]

/-- The maximum is characterized by the first cutoff covering every act. -/
theorem latest_by_iff (ds : List (Option Nat)) (cutoff : Nat) :
    (∃ n, latest ds = some n ∧ n ≤ cutoff) ↔
    ∀ d ∈ ds, ∃ k, d = some k ∧ k ≤ cutoff := by
  induction ds with
  | nil => simp [latest]
  | cons x xs ih =>
    cases x with
    | none => simp [latest]
    | some n =>
      simp only [List.forall_mem_cons, ← ih]
      cases h : latest xs <;> simp [latest, h] <;> omega

theorem latest_permutation (ds es : List (Option Nat)) (h : ds.Perm es) :
    latest ds = latest es := by
  have bound (n : Nat) :
      (∃ k, latest ds = some k ∧ k ≤ n) ↔ (∃ k, latest es = some k ∧ k ≤ n) := by
    simp only [latest_by_iff, h.mem_iff]
  cases hd : latest ds with
  | none => exact ((latest_missing_iff es).mpr (h.mem_iff.mp ((latest_missing_iff ds).mp hd))).symm
  | some d =>
    obtain ⟨e, he, le⟩ := (bound d).mp ⟨d, hd, Nat.le_refl d⟩
    obtain ⟨k, hk, lk⟩ := (bound e).mpr ⟨e, he, Nat.le_refl e⟩
    rw [hd] at hk
    cases hk
    rw [he, Nat.le_antisymm lk le]

/-- Consensus is an independent fact. Missing evidence of a formality
    cannot disprove it. A written roster must represent at least two parties. -/
inductive File where
  | unverified
  | oral (agreed : Nat) (writingDispensed recorded : Bool)
  | written (agreed : Nat) (parties : List Party) (mediator committee : Option Nat)
      (committeeKeptCopy : Bool)
  deriving DecidableEq, Repr

/-- For a written agreement, the mediator's signature and committee seal
    are both required. Their dates use the same offset convention as party acts. -/
def effectiveDay : File → Option Nat
  | .unverified => none
  | .oral day dispensed _ => if dispensed then some day else none
  | .written day ps med stamp _ =>
    if 2 ≤ ps.length then (latest (med :: stamp :: ps.map Party.delay)).map (day + ·)
    else none

/-- Article 28 recording / Article 29 distribution and retention. -/
def recordsComplete : File → Option Bool
  | .unverified => none
  | .oral _ dispensed recorded => if dispensed then some recorded else none
  | .written _ ps _ _ kept =>
    if 2 ≤ ps.length then some (ps.all Party.hasCopy && kept) else none

/-- Article 31 duties of performance and supervision as of a cutoff,
    limited to effective dates established in this model. -/
def dutiesBy (f : File) (cutoff : Nat) : Bool :=
  (effectiveDay f).any (fun d => decide (d ≤ cutoff))

/-- Article 32 text only, given a dispute after consensus. This does not
    decide admissibility, jurisdiction, enforceability or the merits. -/
def suitGround (f : File) (performance content : Bool) : Bool :=
  match f with
  | .unverified => false
  | _ => performance || content

theorem unverified_file (cutoff : Nat) (a b : Bool) :
    effectiveDay .unverified = none ∧ recordsComplete .unverified = none ∧
    dutiesBy .unverified cutoff = false ∧ suitGround .unverified a b = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem oral_iff (day cutoff : Nat) (waived recorded : Bool) :
    dutiesBy (.oral day waived recorded) cutoff = true ↔ waived = true ∧ day ≤ cutoff := by
  cases waived <;> simp [dutiesBy, effectiveDay]

theorem oral_record_independent (day : Nat) (recorded : Bool) :
    effectiveDay (.oral day true recorded) = some day ∧
    recordsComplete (.oral day true recorded) = some recorded := by
  exact ⟨rfl, rfl⟩

theorem oral_not_established (day : Nat) (recorded : Bool) :
    effectiveDay (.oral day false recorded) = none ∧
    recordsComplete (.oral day false recorded) = none := by
  exact ⟨rfl, rfl⟩

theorem roster_guard (day : Nat) (ps : List Party) (med stamp : Option Nat) (kept : Bool)
    (h : ps.length < 2) :
    effectiveDay (.written day ps med stamp kept) = none ∧
    recordsComplete (.written day ps med stamp kept) = none := by
  simp [effectiveDay, recordsComplete, Nat.not_le.mpr h]

theorem written_missing_iff (day : Nat) (ps : List Party) (med stamp : Option Nat) (kept : Bool) :
    effectiveDay (.written day ps med stamp kept) = none ↔
    ps.length < 2 ∨ med = none ∨ stamp = none ∨ ∃ p ∈ ps, p.act = none := by
  by_cases h : 2 ≤ ps.length
  · simp [effectiveDay, h, Nat.not_lt.mpr h, latest_missing_iff, List.mem_map, Party.delay]
    rw [eq_comm (a := none) (b := med), eq_comm (a := none) (b := stamp)]
  · simp [effectiveDay, h, Nat.lt_of_not_ge h]

theorem written_by_iff (day cutoff : Nat) (ps : List Party) (med stamp : Option Nat) (kept : Bool) :
    dutiesBy (.written day ps med stamp kept) cutoff = true ↔
    2 ≤ ps.length ∧ day ≤ cutoff ∧
    (∀ d ∈ med :: stamp :: ps.map Party.delay, ∃ k, d = some k ∧ k ≤ cutoff - day) := by
  rw [← latest_by_iff]
  by_cases h : 2 ≤ ps.length
  · cases ht : latest (med :: stamp :: ps.map Party.delay) <;>
      simp [dutiesBy, effectiveDay, h, ht] <;> omega
  · simp [dutiesBy, effectiveDay, h]

theorem party_order_independent (day : Nat) (ps qs : List Party) (med stamp : Option Nat)
    (kept : Bool) (h : ps.Perm qs) :
    effectiveDay (.written day ps med stamp kept) =
    effectiveDay (.written day qs med stamp kept) := by
  simp only [effectiveDay, h.length_eq,
    latest_permutation _ _ (((h.map Party.delay).cons stamp).cons med)]

theorem copy_check_iff (day : Nat) (ps : List Party) (med stamp : Option Nat) (kept : Bool) :
    recordsComplete (.written day ps med stamp kept) = some true ↔
    2 ≤ ps.length ∧ (∀ p ∈ ps, p.hasCopy = true) ∧ kept = true := by
  by_cases h : 2 ≤ ps.length <;> simp [recordsComplete, h]

theorem copy_independent (day : Nat) (ps : List Party) (med stamp : Option Nat) (kept : Bool)
    (update : Party → Bool) :
    effectiveDay (.written day (ps.map fun p => { p with hasCopy := update p }) med stamp kept) =
      effectiveDay (.written day ps med stamp true) := by
  simp [effectiveDay, List.map_map, Function.comp_def]
  rfl

/-- Switching qualifying methods independently preserves the date, provided
    the delays are unchanged. A missing act stays missing. -/
theorem equivalent_marks (day : Nat) (ps : List Party) (med stamp : Option Nat) (kept : Bool)
    (update : Party → Mark) :
    effectiveDay (.written day (ps.map fun p =>
      { p with act := p.act.map (fun a => (update p, a.2)) }) med stamp kept) =
    effectiveDay (.written day ps med stamp kept) := by
  simp [effectiveDay, List.map_map, Function.comp_def, Party.delay]
  rfl

theorem dispute_iff (f : File) (performance content : Bool) :
    suitGround f performance content = true ↔
    f ≠ .unverified ∧ (performance = true ∨ content = true) := by
  cases f <;> simp [suitGround]

private def sample : List Party :=
  [⟨some (.signature, 0), true⟩, ⟨some (.seal, 1), true⟩, ⟨some (.fingerprint, 3), false⟩]

example : effectiveDay (.oral 7 true false) = some 7 := by decide
example : recordsComplete (.oral 7 true false) = some false := by decide
example : effectiveDay (.oral 7 false true) = none := by decide
example : effectiveDay (.written 7 sample (some 2) (some 0) true) = some 10 := by decide
example : dutiesBy (.written 7 sample (some 2) (some 0) true) 9 = false := by decide
example : dutiesBy (.written 7 sample (some 2) (some 0) true) 10 = true := by decide
example : recordsComplete (.written 7 sample (some 2) (some 0) true) = some false := by decide
example : effectiveDay (.written 7 sample none (some 0) true) = none := by decide
example : effectiveDay (.written 7 sample (some 0) none true) = none := by decide
example : effectiveDay (.written 7 [] (some 0) (some 0) true) = none := by decide
example : effectiveDay (.written 7 (⟨none, true⟩ :: sample) (some 1) (some 1) true) = none := by decide
example : effectiveDay (.written 7 sample (some 0) (some 6) false) = some 13 := by decide
example : suitGround (.oral 7 true false) false true = true := by decide
example : suitGround (.written 7 sample (some 1) (some 1) true) true false = true := by decide

end CnLaw.Semantics.PeopleMediationAgreement
