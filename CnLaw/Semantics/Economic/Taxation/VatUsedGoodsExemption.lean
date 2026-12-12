import Std

namespace CnLaw.Semantics.VatUsedGoodsExemption

/- VAT Act art. 24(1)(3); Implementing Regulation arts. 3 and 28, from 2026-01-01.
   https://fgk.chinatax.gov.cn/zcfgk/c100009/c5237365/content.html
   https://fgk.chinatax.gov.cn/zcfgk/c100010/c5246349/content.html
   Two independent item-level grounds, not two deductions. No ruling on
   separate accounting, waiver (arts. 26–27), other relief or final tax. -/

/-- Capacity for this sale, not a lifetime label for the human operator. -/
inductive Seller | unit | individualBusiness | naturalPerson
  deriving DecidableEq, Repr

/-- Externally classified; neither age nor a second-hand listing suffices. -/
inductive Item | antiqueBook | usedBook | other
  deriving DecidableEq, Repr

structure Facts where
  /-- Applicable version, single ordinary domestic sale of this tangible item,
      same identified seller throughout. No import, agency or mixed lot. -/
  scopeVerified : Option Bool
  seller : Option Seller
  item : Option Item
  /-- Verified acquisition of this book from the public (向社会收购).
      This is not inferred from its being donated, inherited or listed online. -/
  acquiredFromPublic : Option Bool
  /-- Actual prior personal use of this very item by the seller, not by a
      previous owner. Resale inventory alone supplies no such evidence. -/
  sellerPriorUse : Option Bool

private def both : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

private def either : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

/-- Evidence checks only. Scope is enforced by itemMatch. -/
def book (f : Facts) : Option Bool :=
  both (f.item.map (fun i => decide (i ≠ .other))) f.acquiredFromPublic

def personal (f : Facts) : Option Bool :=
  both (f.seller.map (fun s => decide (s = .naturalPerson))) f.sellerPriorUse

/-- True: a listed ground is established. False: both grounds are disproved.
    None: outside scope or unresolved. This does not grant or deny final relief. -/
def itemMatch (f : Facts) : Option Bool :=
  if f.scopeVerified = some true then either (book f) (personal f) else none

private theorem both_yes (a b : Option Bool) :
    both a b = some true ↔ a = some true ∧ b = some true := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

private theorem both_no (a b : Option Bool) :
    both a b = some false ↔ a = some false ∨ b = some false := by
  rcases a with _ | (_ | _) <;> rcases b with _ | (_ | _) <;> decide

theorem book_iff (f : Facts) :
    book f = some true ↔ (f.item = some .antiqueBook ∨ f.item = some .usedBook) ∧
      f.acquiredFromPublic = some true := by
  rw [book, both_yes]
  rcases h : f.item with _ | (_ | _ | _) <;> simp

theorem book_no_iff (f : Facts) :
    book f = some false ↔ f.item = some .other ∨ f.acquiredFromPublic = some false := by
  rw [book, both_no]
  rcases h : f.item with _ | (_ | _ | _) <;> simp

theorem personal_iff (f : Facts) :
    personal f = some true ↔ f.seller = some .naturalPerson ∧ f.sellerPriorUse = some true := by
  rw [personal, both_yes]
  rcases h : f.seller with _ | (_ | _ | _) <;> simp

theorem personal_no_iff (f : Facts) :
    personal f = some false ↔
      (f.seller = some .unit ∨ f.seller = some .individualBusiness) ∨
      f.sellerPriorUse = some false := by
  rw [personal, both_no]
  rcases h : f.seller with _ | (_ | _ | _) <;> simp

theorem match_iff (f : Facts) :
    itemMatch f = some true ↔ f.scopeVerified = some true ∧
      (book f = some true ∨ personal f = some true) := by
  unfold itemMatch
  split
  · simp only [*, true_and]
    rcases book f with _ | (_ | _) <;> rcases personal f with _ | (_ | _) <;> decide
  · simp_all

theorem no_match_iff (f : Facts) :
    itemMatch f = some false ↔ f.scopeVerified = some true ∧
      book f = some false ∧ personal f = some false := by
  unfold itemMatch
  split
  · simp only [*, true_and]
    rcases book f with _ | (_ | _) <;> rcases personal f with _ | (_ | _) <;> decide
  · simp_all

theorem unresolved_iff (f : Facts) :
    itemMatch f = none ↔ f.scopeVerified ≠ some true ∨
      (book f ≠ some true ∧ personal f ≠ some true ∧
       (book f = none ∨ personal f = none)) := by
  unfold itemMatch
  split
  · simp only [*, ne_eq, not_true_eq_false, false_or]
    rcases book f with _ | (_ | _) <;> rcases personal f with _ | (_ | _) <;> decide
  · simp_all

private def shop : Facts :=
  ⟨some true, some .unit, some .usedBook, some true, none⟩
private def phone : Facts :=
  ⟨some true, some .naturalPerson, some .other, none, some true⟩

example : itemMatch shop = some true := by decide
example : itemMatch {shop with item := some .antiqueBook} = some true := by decide
example : itemMatch {shop with seller := some .individualBusiness} = some true := by decide
example : itemMatch {shop with acquiredFromPublic := none} = none := by decide
example : itemMatch {shop with acquiredFromPublic := some false} = some false := by decide
example : itemMatch {shop with item := none} = none := by decide
example : itemMatch {shop with item := some .other} = some false := by decide
example : itemMatch phone = some true := by decide
example : itemMatch {phone with sellerPriorUse := none} = none := by decide
example : itemMatch {phone with sellerPriorUse := some false} = some false := by decide
example : itemMatch {phone with seller := some .individualBusiness} = some false := by decide
example : itemMatch {phone with seller := none} = none := by decide
example : itemMatch {phone with item := some .usedBook, acquiredFromPublic := some false} =
    some true := by decide
example : itemMatch {phone with item := some .usedBook, acquiredFromPublic := some true} =
    some true := by decide
example : itemMatch {shop with scopeVerified := none} = none := by decide
example : itemMatch {phone with scopeVerified := some false} = none := by decide

end CnLaw.Semantics.VatUsedGoodsExemption
