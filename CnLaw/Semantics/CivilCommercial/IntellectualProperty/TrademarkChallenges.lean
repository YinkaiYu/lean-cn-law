import CnLaw.Semantics.CivilCommercial.IntellectualProperty.TrademarkCalendar

/-! Domestic preliminary publications and domestic registrations only.
One asserted ground at a time. No inference of infringement, admissibility,
registration or invalidity. The article numbers below are edition-specific. -/
namespace CnLaw.Semantics.TrademarkChallenges

open CnLaw.Semantics.TrademarkCalendar

inductive Edition where | old | revised
  deriving DecidableEq, Repr

/-- Comparison is hypothetical. A case requires independently verified governing law
(including commencement and any transition), never just a date of operation. -/
inductive Basis where
  | comparison (edition : Edition)
  | applicable (edition : Edition) (asOf : Nat)
  | unresolved
  | madrid
  deriving DecidableEq, Repr

inductive Ground where
  | article (number : Nat)
  | paragraph (number part : Nat)
  | improperAcquisition -- separate limb of old Art. 44(1)
  | unknown
  deriving DecidableEq, Repr

inductive Group where | relative | publicGround | separate | unchecked
  deriving DecidableEq, Repr

/-- Use whole-article tokens only for whole-article citations.
Unlisted or underspecified references require checking. -/
def classify : Edition → Ground → Group
  | .old, .paragraph 13 2 | .old, .paragraph 13 3 | .old, .article 15
  | .old, .paragraph 16 1 | .old, .article 30 | .old, .article 31
  | .old, .article 32 => .relative
  | .old, .article 4 | .old, .article 10 | .old, .article 11
  | .old, .article 12 | .old, .paragraph 19 4 => .publicGround
  | .old, .improperAcquisition => .separate
  | .revised, .article 20 | .revised, .article 21 | .revised, .article 22
  | .revised, .paragraph 23 1 | .revised, .article 24 => .relative
  | .revised, .article 15 | .revised, .paragraph 16 1 | .revised, .article 17
  | .revised, .article 18 | .revised, .article 19 | .revised, .article 25 => .publicGround
  | _, _ => .unchecked

inductive Person where | priorRight | interested | outsider | unchecked
  deriving DecidableEq, Repr

inductive Result where
  | within | exempt | late | lacksStanding | otherRoute | pending
  deriving DecidableEq, Repr

inductive Span where | twoMonths | threeMonths | fiveYears
  deriving DecidableEq, Repr

/-- Positive Gregorian ordinals. Calendar returns the verified inclusive
last filing day, with month ends, holidays and applicable adjustments resolved.
Filing on the trigger date presupposes the triggering act has already occurred. -/
abbrev Calendar := Nat → Span → Option Nat

/-- Construct the calendar for a specific verified trigger. The adjustment
function must supply the first applicable working day from the nominal end. -/
def calendarFor (anchor : Date) (adjust : Date → Option Nat) : Calendar :=
  fun start span => do
    if !anchor.valid || start != anchor.dayNumber then none else
      let months := match span with
        | .twoMonths => 2
        | .threeMonths => 3
        | .fiveYears => 60
      let nominal := anchor.addMonths months
      let last ← adjust nominal
      if last < nominal.dayNumber then none else some last

theorem wrong_anchor (anchor : Date) (adjust : Date → Option Nat) (start : Nat)
    (s : Span) (h : start ≠ anchor.dayNumber) :
    calendarFor anchor adjust start s = none := by simp [calendarFor, h]

structure Filing where
  trigger : Nat
  filed : Nat
  deriving Repr

def window (cal : Calendar) (f : Filing) (s : Span) : Result :=
  match cal f.trigger s with
  | none => .pending
  | some last =>
    if f.trigger = 0 ∨ f.filed < f.trigger ∨ last ≤ f.trigger then .pending
    else if f.filed ≤ last then .within else .late

def period : Edition → Span
  | .old => .threeMonths
  | .revised => .twoMonths

def standing (p : Person) (otherwise : Result) : Result :=
  match p with
  | .priorRight | .interested => otherwise
  | .outsider => .lacksStanding
  | .unchecked => .pending

def commencement : Edition → Nat
  | .old => 737364 -- 2019-11-01
  | .revised => 739982 -- 2027-01-01

/-- Commencement is necessary, never sufficient for choosing the governing law.
Ordinals use 0001-01-01 = 1. Old law may still govern a verified transition. -/
def applyBasis (b : Basis) (f : Filing) (test : Edition → Result) : Result :=
  match b with
  | .unresolved => .pending
  | .madrid => .otherRoute
  | .comparison e => test e
  | .applicable e asOf =>
    if asOf < commencement e ∨ asOf < f.filed then .pending else test e

theorem before_commencement (f : Filing) (test : Edition → Result) (day : Nat)
    (h : day < 739982) : applyBasis (.applicable .revised day) f test = .pending := by
  simp [applyBasis, commencement, h]

/-- Trigger = preliminary publication. Old Art. 33 / revised Art. 36. -/
def opposition (b : Basis) (g : Ground) (p : Person) (cal : Calendar) (f : Filing) : Result :=
  applyBasis b f fun e =>
    match classify e g with
    | .relative => standing p (window cal f (period e))
    | .publicGround => window cal f (period e)
    | .separate => .otherRoute
    | .unchecked => .pending

/-- Status must concern this mark and the selected edition's statutory term:
2019 所有人 or 2026 持有人. No status is inferred from standing alone. -/
structure ExceptionFacts where
  badFaith : Option Bool
  wellKnownOwnerOrHolder : Option Bool
  deriving Repr

def beyondFive (x : ExceptionFacts) : Result :=
  match x.badFaith, x.wellKnownOwnerOrHolder with
  | some true, some true => .exempt
  | some false, _ | _, some false => .late
  | _, _ => .pending

/-- Trigger = registration. Absolute grounds (old 44 / revised 50) are separate.
Only the temporal limit of old 45(1) / revised 51(1) is displaced. -/
def request (b : Basis) (g : Ground) (p : Person) (cal : Calendar) (f : Filing)
    (x : ExceptionFacts) : Result :=
  applyBasis b f fun e =>
    match classify e g with
    | .relative => standing p (match window cal f .fiveYears with
      | .late => beyondFive x
      | r => r)
    | .publicGround | .separate => .otherRoute
    | .unchecked => .pending

theorem pending_transition (g p c f x) :
    opposition .unresolved g p c f = .pending ∧ request .unresolved g p c f x = .pending :=
  ⟨rfl, rfl⟩

theorem bad_calendar (c : Calendar) (f : Filing) (s : Span)
    (h : c f.trigger s = none ∨ f.trigger = 0 ∨ f.filed < f.trigger ∨
      ∃ last, c f.trigger s = some last ∧ last ≤ f.trigger) : window c f s = .pending := by
  unfold window
  cases hc : c f.trigger s with
  | none => rfl
  | some last => simp [hc] at h; simp [h]

theorem boundary (c : Calendar) (s : Span) (start last : Nat)
    (h : c start s = some last) (a : 0 < start) (b : start < last) :
    window c ⟨start, last⟩ s = .within ∧ window c ⟨start, last + 1⟩ s = .late := by
  simp [window, h, Nat.ne_of_gt a, Nat.not_le.mpr b, Nat.not_lt.mpr (Nat.le_of_lt b),
    show ¬last + 1 < start by omega]

theorem shorter_opposition (c : Calendar) (f : Filing) (two three : Nat)
    (h₂ : c f.trigger .twoMonths = some two) (h₃ : c f.trigger .threeMonths = some three)
    (a : 0 < f.trigger) (b : f.trigger < two) (d : two < f.filed) (e : f.filed ≤ three) :
    opposition (.comparison .old) (.article 15) .interested c f = .within ∧
    opposition (.comparison .revised) (.article 22) .interested c f = .late := by
  simp [applyBasis, opposition, classify, standing, period, window, h₂, h₃, e, Nat.ne_of_gt a,
    Nat.not_le.mpr b, Nat.not_le.mpr d, show ¬three ≤ f.trigger by omega,
    show ¬f.filed < f.trigger by omega]

theorem restricted (e g c f x) (h : classify e g = .relative) :
    opposition (.comparison e) g .outsider c f = .lacksStanding ∧
    opposition (.comparison e) g .unchecked c f = .pending ∧
    request (.comparison e) g .outsider c f x = .lacksStanding ∧
    request (.comparison e) g .unchecked c f x = .pending := by
  simp [applyBasis, opposition, request, h, standing]

theorem public_separation (e g p c f x) (h : classify e g = .publicGround) :
    opposition (.comparison e) g p c f = window c f (period e) ∧
    request (.comparison e) g p c f x = .otherRoute := by
  simp [applyBasis, opposition, request, h]

theorem exception_iff (x : ExceptionFacts) :
    beyondFive x = .exempt ↔ x.badFaith = some true ∧ x.wellKnownOwnerOrHolder = some true := by
  rcases x with ⟨_ | (_ | _), _ | (_ | _)⟩ <;> decide

theorem late_request (e g p c f x) (h : classify e g = .relative)
    (hp : p = .priorRight ∨ p = .interested) (ht : window c f .fiveYears = .late) :
    request (.comparison e) g p c f x = .exempt ↔
      x.badFaith = some true ∧ x.wellKnownOwnerOrHolder = some true := by
  rcases hp with rfl | rfl <;> simpa [applyBasis, request, h, ht, standing] using exception_iff x

theorem exception_pending_iff (x : ExceptionFacts) :
    beyondFive x = .pending ↔
      x.badFaith ≠ some false ∧ x.wellKnownOwnerOrHolder ≠ some false ∧
        (x.badFaith = none ∨ x.wellKnownOwnerOrHolder = none) := by
  rcases x with ⟨_ | (_ | _), _ | (_ | _)⟩ <;> decide

theorem applicable_request_iff (e g p c f x day) :
    request (.applicable e day) g p c f x = .exempt ↔
      commencement e ≤ day ∧
      f.filed ≤ day ∧ classify e g = .relative ∧
      (p = .priorRight ∨ p = .interested) ∧ window c f .fiveYears = .late ∧
      x.badFaith = some true ∧ x.wellKnownOwnerOrHolder = some true := by
  have possible : window c f .fiveYears ≠ .exempt := by
    unfold window
    split
    · decide
    · split
      · decide
      · split <;> decide
  by_cases start : commencement e ≤ day
  · by_cases dt : f.filed ≤ day
    · cases hg : classify e g <;>
        simp [request, applyBasis, Nat.not_lt.mpr start, Nat.not_lt.mpr dt, hg, start, dt]
      cases p <;> simp [standing] <;> cases hw : window c f .fiveYears <;>
        simp_all [exception_iff]
    · simp [request, applyBasis, Nat.lt_of_not_ge dt, dt]
  · simp [request, applyBasis, Nat.lt_of_not_ge start, start]

theorem timely_request (e g c f x) (h : classify e g = .relative)
    (ht : window c f .fiveYears = .within) :
    request (.comparison e) g .priorRight c f x = .within := by
  simp [applyBasis, request, h, ht, standing]

-- A hypothetical verified calendar starting on 10 January 2023 (ordinal 738530).
private def sample : Calendar :=
  calendarFor ⟨2023,1,10⟩ (fun d => some d.dayNumber)

example : calendarFor ⟨2023,1,10⟩ (fun _ => some 738531) 738530 .twoMonths = none := by decide
example : opposition (.comparison .old) (.article 15) .interested sample ⟨738530,738620⟩ =
    .within := by decide
example : opposition (.comparison .old) (.article 15) .interested sample ⟨738530,738621⟩ =
    .late := by decide
example : opposition (.comparison .old) (.article 15) .outsider sample ⟨738530,738590⟩ =
    .lacksStanding := by decide
example : opposition (.comparison .revised) (.article 15) .outsider sample ⟨738530,738589⟩ =
    .within := by decide
example : opposition (.comparison .old) (.article 15) .interested sample ⟨738530,738590⟩ =
    .within := by decide
example : opposition (.comparison .revised) (.article 22) .interested sample ⟨738530,738590⟩ =
    .late := by decide
example : opposition (.comparison .old) (.article 13) .priorRight sample ⟨738530,738590⟩ =
    .pending := by decide
example : opposition (.comparison .old) (.paragraph 13 3) .unchecked sample ⟨738530,738590⟩ =
    .pending := by decide

private def testRequest (day : Nat) (bad holder : Option Bool) :=
  request (.comparison .revised) (.paragraph 23 1) .priorRight sample
    ⟨738530,day⟩ ⟨bad,holder⟩

example : testRequest 740356 none none = .within := by decide
example : testRequest 740357 (some true) (some false) = .late := by decide
example : testRequest 740357 (some false) (some true) = .late := by decide
example : testRequest 740357 (some true) none = .pending := by decide
example : testRequest 740357 (some true) (some true) = .exempt := by decide
example : request (.comparison .old) .improperAcquisition .priorRight sample
    ⟨738530,740357⟩ ⟨some true,some true⟩ = .otherRoute := by decide

example : opposition (.applicable .revised 739981) (.article 15) .outsider sample
    ⟨738530,738589⟩ = .pending := by decide
example : opposition .unresolved (.article 15) .interested sample
    ⟨739980,739995⟩ = .pending := by decide

end CnLaw.Semantics.TrademarkChallenges
