import Std

namespace CnLaw.Semantics.VatTaxpayerEntry

/- VAT Act art. 3 (effective 2026-01-01); Implementing Regulation arts. 2–3.
   One event and its own verified seller or goods importer, not a buyer or agent.
   Only use where these versions apply. Resolve attribution independently; special
   arrangements under Regulation art. 34 are outside this ordinary slice.
   A refusal is not a finding of non-taxability. No amount or method is inferred. -/

inductive Actor where
  | unit | individualBusiness | naturalPerson
  deriving DecidableEq, Repr

inductive Evidence where
  | confirmed | disproved | unresolved
  deriving DecidableEq, Repr

/-- Classified conduct, not merely the object named on an invoice. A mere right
    to use goods or real estate is not an ownership transfer; a possible service
    requires independent classification. -/
inductive SaleForm where
  | goodsOwnership | realEstateOwnership | serviceProvision
  | intangibleOwnership | intangibleUseRight
  deriving DecidableEq, Repr

structure Sale where
  form : Option SaleForm
  consideration : Evidence
  domestic : Evidence
  outsideArt6 : Evidence

/-- Domestic nexus (art. 4) and exclusion review (art. 6) are external.
    Do not route deemed transactions (art. 5) through an ordinary sale. -/
inductive Event where
  | ordinarySale (sale : Sale)
  | goodsImport (verified : Evidence)
  | outsideScope

inductive Basis where
  | domesticSale (form : SaleForm)
  | goodsImport
  deriving DecidableEq, Repr

/-- Supply the actor only if identity, role and linkage to this event are verified.
    Import confirmation concerns goods imported by this actor, not an imported
    service. It requires no domestic resale or consideration evidence. -/
def assess (actor : Option Actor) (event : Event) : Option (Actor × Basis) :=
  match actor, event with
  | some a, .ordinarySale ⟨some f, .confirmed, .confirmed, .confirmed⟩ =>
      some (a, .domesticSale f)
  | some a, .goodsImport .confirmed => some (a, .goodsImport)
  | _, _ => none

theorem sale_iff (actor : Option Actor) (s : Sale) (a : Actor) (f : SaleForm) :
    assess actor (.ordinarySale s) = some (a, .domesticSale f) ↔
      actor = some a ∧ s.form = some f ∧ s.consideration = .confirmed ∧
      s.domestic = .confirmed ∧ s.outsideArt6 = .confirmed := by
  cases s with
  | mk form c d x =>
    cases actor <;> cases form <;> simp [assess] <;>
      split <;> simp_all

theorem import_iff (actor : Option Actor) (v : Evidence) (a : Actor) :
    assess actor (.goodsImport v) = some (a, .goodsImport) ↔
      actor = some a ∧ v = .confirmed := by
  cases actor <;> cases v <;> simp [assess]

theorem no_actor (e : Event) : assess none e = none := by
  rfl

theorem outside_scope (actor : Option Actor) : assess actor .outsideScope = none := by
  cases actor <;> rfl

theorem sale_refused_iff (a : Actor) (s : Sale) :
    assess (some a) (.ordinarySale s) = none ↔
      s.form = none ∨ s.consideration ≠ .confirmed ∨
      s.domestic ≠ .confirmed ∨ s.outsideArt6 ≠ .confirmed := by
  cases s with
  | mk form c d x =>
    cases form <;> simp [assess] <;> split <;> simp_all <;> grind

theorem import_refused_iff (a : Actor) (v : Evidence) :
    assess (some a) (.goodsImport v) = none ↔ v ≠ .confirmed := by
  cases v <;> simp [assess]

private def sampleSale (f : SaleForm) : Sale :=
  ⟨some f, .confirmed, .confirmed, .confirmed⟩

example : assess (some .unit) (.ordinarySale (sampleSale .goodsOwnership)) =
    some (.unit, .domesticSale .goodsOwnership) := rfl
example : assess (some .naturalPerson) (.ordinarySale (sampleSale .realEstateOwnership)) =
    some (.naturalPerson, .domesticSale .realEstateOwnership) := rfl
example : assess (some .individualBusiness) (.ordinarySale (sampleSale .serviceProvision)) =
    some (.individualBusiness, .domesticSale .serviceProvision) := rfl
example : assess (some .unit) (.ordinarySale (sampleSale .intangibleOwnership)) =
    some (.unit, .domesticSale .intangibleOwnership) := rfl
example : assess (some .naturalPerson) (.ordinarySale (sampleSale .intangibleUseRight)) =
    some (.naturalPerson, .domesticSale .intangibleUseRight) := rfl
example : assess (some .unit) (.ordinarySale
    { sampleSale .goodsOwnership with consideration := .disproved }) = none := rfl
example : assess (some .unit) (.ordinarySale
    { sampleSale .intangibleUseRight with domestic := .unresolved }) = none := rfl
example : assess (some .unit) (.ordinarySale
    { sampleSale .serviceProvision with outsideArt6 := .disproved }) = none := rfl
example : assess (some .unit) (.ordinarySale
    { sampleSale .goodsOwnership with form := none }) = none := rfl
example : assess (some .individualBusiness) (.goodsImport .confirmed) =
    some (.individualBusiness, .goodsImport) := rfl
example : assess (some .unit) (.goodsImport .unresolved) = none := rfl
example : assess none (.goodsImport .confirmed) = none := rfl
example : assess (some .naturalPerson) .outsideScope = none := rfl

end CnLaw.Semantics.VatTaxpayerEntry
