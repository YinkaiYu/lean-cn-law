import Init

/-!
《拍卖法》（2015 年第二次修正）第 9、56、57、66 条。官方文本见
https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_b0cc21115c3545a58f3c27cdea7912b3.html
Amounts in fen. Classification, agreement validity, the inverse-rate principle
and lawful commission amounts are independently established. The five percent
test alone can only establish a lower bound. No fines or re-auction damages.
-/
namespace CnLaw.Semantics.AuctionCommission

inductive Category where
  | ordinary | articleNine | unknown
  deriving Repr, DecidableEq

inductive Terms where
  | agreed | absent | unknown
  deriving Repr, DecidableEq

inductive Basis where
  | statutoryCap | agreement | mixedReview | outsideSpecialCharge | review
  deriving Repr, DecidableEq

structure Pair where
  seller : Basis
  buyer : Basis
  deriving Repr, DecidableEq

/-- Only both confirmed absences select the ordinary bilateral default.
In a mixed case, do not export the agreed rate to the opposite party. -/
def basis (k : Category) (seller buyer : Terms) : Pair :=
  match k with
  | .unknown => ⟨.review, .review⟩
  | .articleNine => ⟨.outsideSpecialCharge, .statutoryCap⟩
  | .ordinary =>
    match seller, buyer with
    | .absent, .absent => ⟨.statutoryCap, .statutoryCap⟩
    | .agreed, .agreed => ⟨.agreement, .agreement⟩
    | .agreed, .absent => ⟨.agreement, .mixedReview⟩
    | .absent, .agreed => ⟨.mixedReview, .agreement⟩
    | .agreed, .unknown => ⟨.agreement, .review⟩
    | .unknown, .agreed => ⟨.review, .agreement⟩
    | _, _ => ⟨.review, .review⟩

/-- A lower bound in twentieths of a fen, without rounding either side. -/
def minimum20 (price paid : Nat) := paid * 20 - price

inductive Refund where
  | review
  | lowerBound20 (units : Nat)
  | determined (retained returned : Nat)
  deriving Repr, DecidableEq

def settle (paid due : Nat) : Refund := .determined (min paid due) (paid - due)

structure Account where
  terms : Terms
  received : Option Nat
  verifiedDue : Option Nat
  deriving Repr, DecidableEq

def checkSide (price : Nat) (b : Basis) (a : Account) : Refund :=
  if price = 0 then .review else
  match b, a.received, a.verifiedDue with
  | .statutoryCap, some paid, none => .lowerBound20 (minimum20 price paid)
  | .statutoryCap, some paid, some due =>
    if due * 20 ≤ price then settle paid due else .review
  | .agreement, some paid, some due => settle paid due
  | _, _, _ => .review

def sold (k : Category) (price : Nat) (s b : Account) : Refund × Refund :=
  let pair := basis k s.terms b.terms
  (checkSide price pair.seller s, checkSide price pair.buyer b)

inductive Fee where
  | agreedExpense (fen : Nat)
  | reasonableExpense (fen : Nat)
  | review
  deriving Repr, DecidableEq

/-- Art. 57(2) refers back to Art. 56(3). Only the principal is assessed. -/
def unsold (terms : Terms) (agreed reasonable : Option Nat) : Fee :=
  match terms, agreed, reasonable with
  | .agreed, some n, _ => .agreedExpense n
  | .absent, _, some n => .reasonableExpense n
  | _, _, _ => .review

theorem ordinary_default (s b) :
    basis .ordinary s b = ⟨.statutoryCap,.statutoryCap⟩ ↔
      s = .absent ∧ b = .absent := by
  cases s <;> cases b <;> decide

theorem special_buyer_only (s b) :
    basis .articleNine s b = ⟨.outsideSpecialCharge,.statutoryCap⟩ := rfl

theorem unknown_category (p s b) : sold .unknown p s b = (.review,.review) := by
  simp [sold,basis,checkSide]

theorem invalid_zero_price (k s b) : sold k 0 s b = (.review,.review) := by
  simp [sold,checkSide]

theorem separate_accounts (k p s b x y) :
    (sold k p s {b with received := x}).1 = (sold k p s b).1 ∧
    (sold k p {s with received := y} b).2 = (sold k p s b).2 := ⟨rfl,rfl⟩

theorem positive_iff (price paid) :
    0 < minimum20 price paid ↔ price < paid * 20 := by
  unfold minimum20
  omega

theorem exact_at_cap (paid) : minimum20 (paid * 20) paid = 0 ∧
    minimum20 (paid * 20) (paid + 1) = 20 := by
  unfold minimum20
  omega

theorem minimum_sound (price paid due : Nat) (h : due * 20 ≤ price) :
    minimum20 price paid ≤ (paid - due) * 20 := by
  unfold minimum20
  omega

theorem known_due_conservation (paid due : Nat) :
    ∃ kept back, settle paid due = .determined kept back ∧
      kept + back = paid ∧ back = paid - due := by
  exact ⟨min paid due, paid - due, rfl, by omega, rfl⟩

theorem reject_excess_due (price paid due terms) (h : price < due * 20) :
    checkSide price .statutoryCap ⟨terms,some paid,some due⟩ = .review := by
  simp [checkSide, Nat.not_le.mpr h]

theorem cap_only (price paid terms) (h : 0 < price) :
    checkSide price .statutoryCap ⟨terms,some paid,none⟩ =
      .lowerBound20 (minimum20 price paid) := by
  simp [checkSide, Nat.ne_of_gt h]

theorem unsold_priority (n r) :
    unsold .agreed (some n) r = .agreedExpense n ∧
    unsold .absent r (some n) = .reasonableExpense n ∧
    unsold .unknown (some n) r = .review := ⟨rfl,rfl,rfl⟩

theorem examples :
    sold .ordinary 10000000 ⟨.absent,some 600000,none⟩ ⟨.absent,some 400000,none⟩ =
      (.lowerBound20 2000000,.lowerBound20 0) ∧
    sold .articleNine 101 ⟨.absent,some 8,none⟩ ⟨.absent,some 6,none⟩ =
      (.review,.lowerBound20 19) ∧
    sold .ordinary 100 ⟨.agreed,some 9,some 7⟩ ⟨.absent,some 4,none⟩ =
      (.determined 7 2,.review) ∧
    unsold .absent none none = .review := by decide

def demoOutput : IO Unit := do
  let a := sold .ordinary 10000000 ⟨.absent,some 600000,none⟩ ⟨.absent,some 400000,none⟩
  IO.println s!"拍卖法第56、66条 委托人、买受人分别核算（下界单位为1/20分）：{repr a}"

end CnLaw.Semantics.AuctionCommission
