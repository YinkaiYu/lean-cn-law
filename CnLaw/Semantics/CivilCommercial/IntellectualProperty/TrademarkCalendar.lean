import Init

/-! Gregorian arithmetic shared by domestic trademark procedures. Date keys
are used only for ordering. Use dayNumber for elapsed days. Validity periods
have their own inclusive rule in TrademarkRenewal. -/
namespace CnLaw.Semantics.TrademarkCalendar

structure Date where
  year : Nat
  month : Nat
  day : Nat
  deriving DecidableEq, Repr

private def leapYear (year : Nat) : Bool :=
  year % 400 == 0 || (year % 4 == 0 && year % 100 != 0)

def daysInMonth (year month : Nat) : Nat :=
  match month with
  | 2 => if leapYear year then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

def Date.valid (d : Date) : Bool :=
  decide (0 < d.year ∧ 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧
    d.day ≤ daysInMonth d.year d.month)

def Date.key (d : Date) : Nat :=
  (d.year * 12 + (d.month - 1)) * 32 + d.day

/-- 以起算日对应日求届满日，目标月没有对应日时取该月末日。
起算日不计入期间。该算法处理期限届满日，事实先后另行核对。 -/
def Date.addMonths (d : Date) (months : Nat) : Date :=
  let index := d.year * 12 + (d.month - 1) + months
  let year := index / 12
  let month := index % 12 + 1
  ⟨year, month, min d.day (daysInMonth year month)⟩

def Date.next (d : Date) : Date :=
  if d.day < daysInMonth d.year d.month then { d with day := d.day + 1 }
  else if d.month < 12 then ⟨d.year, d.month + 1, 1⟩
  else ⟨d.year + 1, 1, 1⟩

def Date.previous (d : Date) : Date :=
  if 1 < d.day then { d with day := d.day - 1 }
  else if 1 < d.month then
    ⟨d.year, d.month - 1, daysInMonth d.year (d.month - 1)⟩
  else ⟨d.year - 1, 12, 31⟩

/-- Consecutive Gregorian day numbers for valid dates. Raw evidence dates use
    this numbering convention. -/
def Date.dayNumber (date : Date) : Nat :=
  let years := date.year - 1
  let monthDays := (List.range (date.month - 1)).foldl
    (fun total index => total + daysInMonth date.year (index + 1)) 0
  years * 365 + years / 4 - years / 100 + years / 400 + monthDays + date.day

def Date.monthAnniversary (date : Date) (months : Nat) : Option Date :=
  if date.valid then some (date.addMonths months) else none

theorem anniversary_invalid (d : Date) (n : Nat) (h : d.valid = false) :
    d.monthAnniversary n = none := by simp [Date.monthAnniversary, h]

theorem anniversary_clamp (d : Date) (n : Nat) (h : d.valid = true) :
    d.monthAnniversary n = some (d.addMonths n) ∧
    (d.addMonths n).day = min d.day (daysInMonth (d.addMonths n).year (d.addMonths n).month) :=
  ⟨by simp [Date.monthAnniversary, h], rfl⟩

end CnLaw.Semantics.TrademarkCalendar
