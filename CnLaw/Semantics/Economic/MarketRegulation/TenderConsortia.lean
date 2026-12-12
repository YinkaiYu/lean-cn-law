import Init

/-! Art. 37(2)–(3) of the Regulation on the Implementation of the Tendering
and Bidding Law, 2019 revision. Use the complete docket, with one record per
bid, stable identifiers and projects (not lots) identified by the caller.
The caller verifies which filings are consortium bids and links each bid to
its prequalification application where applicable. Formation timing under the first sentence of
Art. 37(2) is outside the member-change check. -/

namespace CnLaw.Semantics.TenderConsortia

/-- A confirmed nonempty membership roster, which may contain repeated records. -/
structure Members where
  first : Nat
  others : List Nat
  deriving Repr, DecidableEq

def Members.ids (members : Members) : List Nat := members.first :: members.others

def sameMembers (left right : List Nat) : Bool :=
  left.all (· ∈ right) && right.all (· ∈ left)

theorem same_members_iff (left right : List Nat) :
    sameMembers left right = true ↔ ∀ person, person ∈ left ↔ person ∈ right := by
  simp only [sameMembers, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨hl, hr⟩ x => ⟨hl x, hr x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

inductive Parties where
  | unverified
  | solo (identity : Option Nat)
  | consortium (identity : Option Nat) (roster : Option Members)
  deriving Repr, DecidableEq

inductive History where
  | notApplicable
  | pending
  /-- The tender accepted consortia and used prequalification, and the bid
  was linked to this consortium's prequalification application. -/
  | screened (roster : Members)
  deriving Repr, DecidableEq

structure Bid where
  project : Nat
  bidId : Nat
  parties : Parties
  history : History
  deriving Repr, DecidableEq

/-- Some true means the linked consortium added, removed or replaced members. -/
def memberChange (bid : Bid) : Option Bool :=
  match bid.history, bid.parties with
  | .notApplicable, _ => some false
  | .screened before, .consortium _ (some after) =>
    some (!sameMembers before.ids after.ids)
  | _, _ => none

theorem member_change_iff (project bidId : Nat) (id : Option Nat) (before after : Members) :
    memberChange ⟨project, bidId, .consortium id (some after), .screened before⟩ = some false ↔
      ∀ member, member ∈ before.ids ↔ member ∈ after.ids := by
  simp [memberChange, same_members_iff]

theorem member_change_reordering (project bidId : Nat) (id : Option Nat)
    (before before' after after' : Members)
    (hb : before.ids.Perm before'.ids) (ha : after.ids.Perm after'.ids) :
    memberChange ⟨project, bidId, .consortium id (some after), .screened before⟩ =
      memberChange ⟨project, bidId, .consortium id (some after'), .screened before'⟩ := by
  have same : sameMembers before.ids after.ids = sameMembers before'.ids after'.ids := by
    apply Bool.eq_iff_iff.mpr
    simp only [same_members_iff, hb.mem_iff, ha.mem_iff]
  simp [memberChange, same]

theorem member_change_pending (project bidId : Nat) (p : Parties) (id : Option Nat)
    (before : Members) :
    memberChange ⟨project, bidId, p, .pending⟩ = none ∧
    memberChange ⟨project, bidId, .consortium id none, .screened before⟩ = none ∧
    memberChange ⟨project, bidId, p, .notApplicable⟩ = some false := by
  cases p <;> exact ⟨rfl, rfl, rfl⟩

def overlap (left right : List Nat) : Bool :=
  left.any (· ∈ right)

theorem overlap_iff (left right : List Nat) :
    overlap left right = true ↔ ∃ member, member ∈ left ∧ member ∈ right := by
  simp [overlap, List.any_eq_true]

theorem membership_order_invariant {xs xs' ys ys' : List Nat}
    (hx : xs.Perm xs') (hy : ys.Perm ys') :
    sameMembers xs ys = sameMembers xs' ys' ∧ overlap xs ys = overlap xs' ys' := by
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [same_members_iff, overlap_iff, hx.mem_iff, hy.mem_iff]

/-- Art. 37(3) requires either solo participation by a member or participation
in another consortium. Two solo bids alone do not come under this rule. -/
def sharedParticipant : Parties → Parties → Option Bool
  | .solo _, .solo _ => some false
  | .solo (some x), .consortium _ (some team)
  | .consortium _ (some team), .solo (some x) => some (decide (x ∈ team.ids))
  | .consortium i (some a), .consortium j (some b) =>
    if overlap a.ids b.ids then
      match i, j with
      | some x, some y => some (x != y)
      | _, _ => none
    else some false
  | _, _ => none

def duplicate (left right : Bid) : Option Bool :=
  if left.project ≠ right.project ∨ left.bidId = right.bidId then some false
  else sharedParticipant left.parties right.parties

theorem distinct_projects_or_self (a b : Bid)
    (excluded : a.project ≠ b.project ∨ a.bidId = b.bidId) :
    duplicate a b = some false := by simp [duplicate, excluded]

theorem two_consortia_iff (i j : Nat) (a b : Members) :
    sharedParticipant (.consortium (some i) (some a)) (.consortium (some j) (some b)) =
      some true ↔ i ≠ j ∧ ∃ x, x ∈ a.ids ∧ x ∈ b.ids := by
  rw [← overlap_iff]
  cases h : overlap a.ids b.ids <;> simp [sharedParticipant, h, bne_iff_ne]

theorem solo_in_both_directions (id : Option Nat) (a : Members) (x : Nat) :
    sharedParticipant (.solo (some x)) (.consortium id (some a)) = some (decide (x ∈ a.ids)) ∧
    sharedParticipant (.consortium id (some a)) (.solo (some x)) = some (decide (x ∈ a.ids)) :=
  ⟨rfl, rfl⟩

theorem no_overlap (i j : Option Nat) (a b : Members)
    (disjoint : ∀ x ∈ a.ids, x ∉ b.ids) :
    sharedParticipant (.consortium i (some a)) (.consortium j (some b)) = some false := by
  have h : ¬ overlap a.ids b.ids = true := by
    rw [overlap_iff]
    exact fun ⟨x, hx, hy⟩ => disjoint x hx hy
  simp [sharedParticipant, h]

theorem missing_identity (id : Option Nat) (a b : Members) (common : overlap a.ids b.ids = true) :
    sharedParticipant (.solo none) (.consortium id (some a)) = none ∧
    sharedParticipant (.consortium none (some a)) (.consortium id (some b)) = none := by
  simp [sharedParticipant, common]

theorem duplicate_symmetric (a b : Bid) : duplicate a b = duplicate b a := by
  have symmetry (p q : Parties) : sharedParticipant p q = sharedParticipant q p := by
    have swap (xs ys : List Nat) : overlap xs ys = overlap ys xs := by
      apply Bool.eq_iff_iff.mpr
      simp only [overlap_iff, and_comm]
    cases p <;> cases q <;> simp only [sharedParticipant] <;>
      repeat' first | split | rfl | contradiction
    all_goals grind
  unfold duplicate
  simp only [ne_comm, eq_comm, symmetry]

/-- A confirmed ground suffices. Without a hit, unresolved evidence stays pending. -/
def assessment (docket : List Bid) (bid : Bid) : Option Bool :=
  let checks := memberChange bid :: docket.map (duplicate bid)
  if some true ∈ checks then some true
  else if none ∈ checks then none else some false

def affected (docket : List Bid) : List Bid :=
  docket.filter (fun b => decide (assessment docket b = some true))

theorem assessment_iff (docket : List Bid) (b : Bid) :
    assessment docket b = some true ↔
    memberChange b = some true ∨ ∃ other ∈ docket, duplicate b other = some true := by
  simp [assessment]
  grind

theorem pending_iff (docket : List Bid) (b : Bid) :
    assessment docket b = none ↔
    (memberChange b ≠ some true ∧ ∀ other ∈ docket, duplicate b other ≠ some true) ∧
    (memberChange b = none ∨ ∃ other ∈ docket, duplicate b other = none) := by
  simp [assessment]
  grind

theorem affected_iff (docket : List Bid) (b : Bid) :
    b ∈ affected docket ↔ b ∈ docket ∧
      (memberChange b = some true ∨ ∃ other ∈ docket, duplicate b other = some true) := by
  simp [affected, assessment_iff]

theorem affected_order_invariant {xs ys : List Bid} (h : xs.Perm ys) (b : Bid) :
    b ∈ affected xs ↔ b ∈ affected ys := by
  simp only [affected_iff, h.mem_iff]

theorem both_affected (docket : List Bid) (a b : Bid) (ha : a ∈ docket) (hb : b ∈ docket)
    (hit : duplicate a b = some true) : a ∈ affected docket ∧ b ∈ affected docket := by
  rw [affected_iff, affected_iff]
  exact ⟨⟨ha, .inr ⟨b, hb, hit⟩⟩, ⟨hb, .inr ⟨a, ha, (duplicate_symmetric b a).trans hit⟩⟩⟩

theorem unrelated_unaffected (docket : List Bid) (b : Bid) (stable : memberChange b = some false)
    (unrelated : ∀ other ∈ docket, duplicate b other = some false) :
    assessment docket b = some false ∧ b ∉ affected docket := by
  simp [assessment, affected, stable]
  grind

private def ab : Bid := ⟨1, 1, .consortium (some 11) (some ⟨2, [1]⟩), .screened ⟨1, [2]⟩⟩
private def bc : Bid := ⟨1, 2, .consortium (some 12) (some ⟨2, [3]⟩), .notApplicable⟩
private def solo (id : Option Nat) : Bid := ⟨1, 3, .solo id, .notApplicable⟩

theorem consortium_examples :
    memberChange ab = some false ∧
    memberChange {ab with parties := .consortium (some 11) (some ⟨1, [3]⟩)} = some true ∧
    affected [ab, bc, solo (some 4)] = [ab, bc] ∧
    affected [ab, solo (some 2)] = [ab, solo (some 2)] ∧
    affected [ab, {bc with project := 2}] = [] ∧
    assessment [ab, solo none] ab = none := by decide

def demoOutput : IO Unit := do
  let docket := [ab, bc, solo (some 4)]
  IO.println s!"实施条例第37条 甲乙、乙丙和单独的丁，受影响的投标编号：{repr ((affected docket).map Bid.bidId)}"

end CnLaw.Semantics.TenderConsortia
